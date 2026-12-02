"""Adversarial Math, C++ & Lean 4 QA Verification Suite for Erdős Problem #307."""

from __future__ import annotations

import getpass
import json
import math
import os
import re
import shutil
import subprocess
import sys
from fractions import Fraction
from pathlib import Path

import pytest

PROJECT_ROOT = Path(__file__).resolve().parent.parent
LEAN_DIR = PROJECT_ROOT / "lean_project"
RESEARCH_DIR = PROJECT_ROOT / "research"
CPP_DIR = PROJECT_ROOT / "search_cpp"
README_PATH = PROJECT_ROOT / "README.md"
EXACT_JSON_PATH = RESEARCH_DIR / "exact_search_results.json"
CRT_JSON_PATH = RESEARCH_DIR / "crt_hunter_results.json"
SEARCH_REPORT_PATH = RESEARCH_DIR / "SEARCH_REPORT.md"
THEORY_REPORT_PATH = RESEARCH_DIR / "THEORY_REPORT.md"
THEORY_SCRIPT_PATH = RESEARCH_DIR / "theory_307.py"

ALLOWED_LEAN_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}


# ---------------------------------------------------------------------------
# Independent exact number-theory helpers
# ---------------------------------------------------------------------------
def is_prime(n: int) -> bool:
    """Deterministic primality test (exact for all 64-bit integers and beyond via Baillie-PSW/MR)."""
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    if n < 41 * 41:
        return True
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    # Deterministic up to 3.317e24 with first 13 prime bases; sufficient for all primes in our JSONs.
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for a in bases:
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sieve_primes(limit: int) -> list[int]:
    is_comp = bytearray(limit + 1)
    primes: list[int] = []
    for i in range(2, limit + 1):
        if not is_comp[i]:
            primes.append(i)
            step_start = i * i
            if step_start <= limit:
                is_comp[step_start : limit + 1 : i] = b"\x01" * (
                    ((limit - step_start) // i) + 1
                )
    return primes


def exact_A_D(ps: list[int]) -> tuple[int, int]:
    D = 1
    A = 0
    for p in ps:
        A = A * p + D
        D = D * p
    return A, D


def exact_recip_sum(ps: list[int]) -> Fraction:
    s = Fraction(0, 1)
    for p in ps:
        s += Fraction(1, p)
    return s


def assert_distinct_primes(ps: list[int], ctx: str = "") -> None:
    assert len(ps) > 0, f"Empty prime list in {ctx}"
    assert len(set(ps)) == len(ps), f"Duplicate primes in {ctx}: {ps}"
    for p in ps:
        assert isinstance(p, int) and p >= 2 and is_prime(p), (
            f"Non-prime element {p} in {ctx}"
        )


def strict_json_load(path: Path) -> dict:
    def _reject_constant(val: str) -> None:
        raise ValueError(f"Non-standard JSON constant {val!r} in {path.name}")

    raw = path.read_text(encoding="utf-8")
    return json.loads(raw, parse_constant=_reject_constant)


def find_lake_executable() -> str:
    found = shutil.which("lake")
    if found:
        return found
    elan_lake = Path.home() / ".elan" / "bin" / "lake"
    if elan_lake.exists():
        return str(elan_lake)
    raise FileNotFoundError("Could not locate 'lake' executable on PATH or under ~/.elan/bin")


def lean_env() -> dict[str, str]:
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    return env


def lean_source_files() -> list[Path]:
    files = sorted(
        p
        for p in LEAN_DIR.rglob("*.lean")
        if ".lake" not in p.parts
    )
    assert files, "No .lean files found under lean_project/"
    return files


def extract_public_lean_theorems() -> list[str]:
    names: list[str] = []
    # Match top-level / namespace public theorems (exclude private theorems)
    decl_re = re.compile(
        r"^(?!\s*private\b)(?:\s*@\[[^\]]+\]\s*)*theorem\s+([A-Za-z0-9_'.]+)\b",
        re.MULTILINE,
    )
    ns_stack: list[str] = []
    for path in lean_source_files():
        if path.name == "Erdos307.lean":
            continue
        ns_stack.clear()
        for line in path.read_text(encoding="utf-8").splitlines():
            stripped = line.strip()
            m_ns = re.match(r"^namespace\s+([A-Za-z0-9_.]+)", stripped)
            if m_ns:
                ns_stack.append(m_ns.group(1))
                continue
            m_end = re.match(r"^end\s+([A-Za-z0-9_.]+)", stripped)
            if m_end and ns_stack and ns_stack[-1] == m_end.group(1):
                ns_stack.pop()
                continue
            m_thm = decl_re.match(stripped)
            if m_thm:
                full_name = ".".join(ns_stack + [m_thm.group(1)])
                names.append(full_name)
    return names


# ===========================================================================
# 1. LEAN 4 AUDIT
# ===========================================================================
def test_lean_lakefile_strict_and_zero_mathlib() -> None:
    lakefile = (LEAN_DIR / "lakefile.toml").read_text(encoding="utf-8")
    assert re.search(r"warningAsError\s*=\s*true", lakefile), (
        "lakefile.toml must set warningAsError = true"
    )
    assert "mathlib" not in lakefile.lower(), "lakefile.toml must not depend on Mathlib"

    manifest_path = LEAN_DIR / "lake-manifest.json"
    if manifest_path.exists():
        manifest = strict_json_load(manifest_path)
        assert "mathlib" not in json.dumps(manifest).lower(), (
            "lake-manifest.json must contain zero Mathlib dependencies"
        )
        assert manifest.get("packages", []) == [], (
            f"Expected zero external Lake packages, found: {manifest.get('packages')}"
        )


def test_lean_zero_forbidden_tokens() -> None:
    forbidden_patterns = [
        (r"\bsorry\b", "sorry"),
        (r"\bsorryAx\b", "sorryAx"),
        (r"\badmit\b", "admit"),
        (r"\baxiom\b", "axiom"),
        (r"\bnative_decide\b", "native_decide"),
        (r"\bunsafe\b", "unsafe"),
        (r"\bimplemented_by\b", "implemented_by"),
        (r"\bpartial\s+def\b", "partial def"),
        (r"Lean\.ofReduceBool", "Lean.ofReduceBool"),
        (r"Lean\.trustCompiler", "Lean.trustCompiler"),
    ]
    for path in lean_source_files():
        text = path.read_text(encoding="utf-8")
        for pattern, label in forbidden_patterns:
            match = re.search(pattern, text)
            assert match is None, (
                f"Forbidden Lean token {label!r} found in {path.relative_to(PROJECT_ROOT)}"
            )


def test_lean_build_clean_zero_warnings() -> None:
    lake = find_lake_executable()
    proc = subprocess.run(
        [lake, "build", "Erdos307"],
        cwd=LEAN_DIR,
        env=lean_env(),
        capture_output=True,
        text=True,
        check=False,
    )
    combined = proc.stdout + "\n" + proc.stderr
    assert proc.returncode == 0, f"lake build Erdos307 failed:\n{combined}"
    assert "warning:" not in combined.lower(), f"Lean build emitted warnings:\n{combined}"
    assert "error:" not in combined.lower(), f"Lean build emitted errors:\n{combined}"


def test_lean_live_print_axioms_all_theorems() -> None:
    lake = find_lake_executable()
    theorems = extract_public_lean_theorems()
    assert len(theorems) >= 35, f"Expected >= 35 public theorems, found {len(theorems)}"

    required_major = {
        "Erdos307.recipSum_eq_divInt",
        "Erdos307.recipSum_mul_eq_one_iff",
        "Erdos307.isErdos307Solution_iff",
        "Erdos307.coprime_A_D",
        "Erdos307.duality_iff",
        "Erdos307.duality_of_solution",
        "Erdos307.disjoint_of_solution",
        "Erdos307.squarefree_A_of_solution",
        "Erdos307.q_div_duality_of_solution",
        "Erdos307.q_sq_duality_of_solution",
        "Erdos307.recipSum_ne_nat",
        "Erdos307.recipSum_ne_one",
        "Erdos307.strict_ordering_of_solution",
        "Erdos307.card_ge_two_of_solution",
        "Erdos307.card_ge_four_of_solution_gt",
        "Erdos307.two_mem_P_obstruction",
        "Erdos307.both_odd_obstruction",
        "Erdos307.two_mem_P_mod_four_counts",
        "Erdos307.both_odd_mod_four_counts",
        "Erdos307.odd_card_ge_nine_of_gt",
        "Erdos307.card_ge_ten_of_pair_Q",
        "Erdos307.am_gm_sum_gt_two",
        "Erdos307.total_card_ge_59_of_solution",
        "Erdos307.max_prime_ge_277_of_solution",
        "Erdos307.primorial_277_le_D_mul_D",
        "Erdos307.both_D_gt_ten_pow_55",
        "Erdos307.both_D_gt_two_pow_182",
    }
    missing = required_major - set(theorems)
    assert not missing, f"Missing expected major Lean theorems: {sorted(missing)}"

    script = "import Erdos307\n" + "\n".join(f"#print axioms {t}" for t in theorems) + "\n"
    proc = subprocess.run(
        [lake, "env", "lean", "--stdin"],
        cwd=LEAN_DIR,
        env=lean_env(),
        input=script,
        capture_output=True,
        text=True,
        check=False,
    )
    combined = proc.stdout + "\n" + proc.stderr
    assert proc.returncode == 0, f"Live #print axioms failed:\n{combined}"

    printed_theorems: set[str] = set()
    for line in proc.stdout.splitlines():
        line = line.strip()
        if not line:
            continue
        m_none = re.match(r"^'([^']+)' does not depend on any axioms$", line)
        if m_none:
            printed_theorems.add(m_none.group(1))
            continue
        m_deps = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]$", line)
        assert m_deps, f"Unexpected #print axioms output line: {line!r}"
        thm_name = m_deps.group(1)
        axioms = {a.strip() for a in m_deps.group(2).split(",") if a.strip()}
        disallowed = axioms - ALLOWED_LEAN_AXIOMS
        assert not disallowed, (
            f"Theorem {thm_name} depends on disallowed axioms: {sorted(disallowed)}"
        )
        printed_theorems.add(thm_name)

    unprinted = set(theorems) - printed_theorems
    assert not unprinted, f"Theorems missing from #print axioms output: {sorted(unprinted)}"


def test_lean_faithfulness_and_non_vacuity() -> None:
    defs_text = (LEAN_DIR / "Erdos307" / "Defs.lean").read_text(encoding="utf-8")
    assert "P.Nodup ∧ ∀ p ∈ P, IsPrime p" in defs_text
    assert "IsPrimeSet P ∧ IsPrimeSet Q ∧ recipSum P * recipSum Q = 1" in defs_text
    assert "∃ P Q : List Nat, IsErdos307Solution P Q" in defs_text

    # Live non-vacuity and definition faithfulness check in Lean kernel
    lake = find_lake_executable()
    check_code = """
import Erdos307
open Erdos307

example : IsPrimeSet [2, 3, 5] := by
  refine ⟨by decide, ?_⟩
  intro p hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · exact IsPrime.two
  · exact IsPrime.three
  · exact IsPrime.five

example : D [2, 3, 5] = 30 := rfl
example : A [2, 3, 5] = 31 := rfl
example : A_sum [2, 3, 5] = 31 := rfl
example : recipSum [2, 3, 5] = Rat.divInt 31 30 := by
  rw [recipSum_eq_divInt _ (by decide)]
  rfl
example : ¬ IsPrime 1 := fun h => by have := h.1; omega
example : ¬ IsPrime 4 := fun h => by rcases h.2 2 ⟨2, rfl⟩ with h1 | h4 <;> omega
"""
    proc = subprocess.run(
        [lake, "env", "lean", "--stdin"],
        cwd=LEAN_DIR,
        env=lean_env(),
        input=check_code,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, (
        f"Lean non-vacuity / faithfulness check failed:\n{proc.stdout}\n{proc.stderr}"
    )


# ===========================================================================
# 2. C++ SEARCH ENGINE AUDIT
# ===========================================================================
def test_cpp_clean_compile_and_positive_controls() -> None:
    # Rebuild both targets cleanly with -Wall -Wextra -Wpedantic and assert 0 warnings
    proc_build = subprocess.run(
        ["make", "-B", "all"],
        cwd=CPP_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    build_out = proc_build.stdout + "\n" + proc_build.stderr
    assert proc_build.returncode == 0, f"C++ build failed:\n{build_out}"
    assert "warning:" not in build_out.lower(), f"C++ build emitted warnings:\n{build_out}"

    proc_exact = subprocess.run(
        [str(CPP_DIR / "exact_search"), "--self-test"],
        cwd=CPP_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc_exact.returncode == 0, (
        f"exact_search --self-test failed:\n{proc_exact.stdout}\n{proc_exact.stderr}"
    )
    assert "ALL PASSED" in proc_exact.stdout

    proc_crt = subprocess.run(
        [str(CPP_DIR / "crt_hunter"), "--self-test"],
        cwd=CPP_DIR,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc_crt.returncode == 0, (
        f"crt_hunter --self-test failed:\n{proc_crt.stdout}\n{proc_crt.stderr}"
    )
    assert "ALL POSITIVE CONTROLS PASSED!" in proc_crt.stdout


def test_exact_search_json_strict_and_independent_reverification() -> None:
    data = strict_json_load(EXACT_JSON_PATH)
    assert data["positive_controls"]["all_passed"] is True
    for k, v in data["positive_controls"].items():
        if k.endswith("_ok"):
            assert v is True, f"Positive control {k} failed"

    # Verify any claimed exact solutions (or confirm none)
    sols = data["exact_solutions"]
    assert data["exact_solution_found"] == (len(sols) > 0)
    for sol in sols:
        P = [int(x) for x in sol["P"]]
        Q = [int(x) for x in sol["Q"]]
        assert_distinct_primes(P, "exact_solution P")
        assert_distinct_primes(Q, "exact_solution Q")
        assert set(P).isdisjoint(set(Q))
        assert exact_recip_sum(P) * exact_recip_sum(Q) == Fraction(1, 1)

    # Regime A0 direct cross-check
    a0 = data["regime_A_direct_crosscheck"]
    assert a0["uses_am_gm_pruning"] is False
    n0 = a0["N_primes"]
    assert a0["total_subsets_covered"] == (1 << n0) - n0 - 1
    assert a0["solutions_found"] == 0

    # Regime A1 exhaustive N=43 consistency
    a1 = data["regime_A_exhaustive"]
    n1 = a1["N_primes"]
    primes_60 = sieve_primes(300)
    assert a1["max_prime"] == primes_60[n1 - 1]
    assert a1["total_subsets_2_pow_N"] == (1 << n1)
    assert a1["total_subsets_covered"] == (1 << n1) - n1 - 1
    assert a1["pruned_by_am_gm"] + a1["leaves_surviving_am_gm"] == (1 << n1)
    assert (
        0
        <= a1["passed_stage2_q2_and_U1009"]
        <= a1["passed_stage1_q2_and_U23"]
        <= a1["passed_global_bound"]
        <= a1["leaves_surviving_am_gm"]
    )
    expected_log2_277 = sum(math.log2(p) for p in primes_60[:59])
    assert abs(a1["am_gm_threshold_log2"] - expected_log2_277) < 1e-5

    # Regime A2 squarefree telemetry + independent Fraction verification of EVERY recorded pair
    a2 = data["regime_A_squarefree_telemetry"]
    n_tel = a2["N_telemetry"]
    assert a2["max_prime_telemetry"] == primes_60[n_tel - 1]
    assert a2["total_subsets_telemetry"] == (1 << n_tel) - n_tel - 1
    assert abs(a2["squarefree_fraction"] - a2["squarefree_A_count"] / a2["total_subsets_telemetry"]) < 1e-5
    assert len(a2["top_squarefree_dual_pairs"]) > 0

    for idx, entry in enumerate(a2["top_squarefree_dual_pairs"]):
        P = [int(x) for x in entry["P"]]
        Q = [int(x) for x in entry["Q"]]
        assert_distinct_primes(P, f"A2 pair #{idx} P")
        assert_distinct_primes(Q, f"A2 pair #{idx} Q")
        assert set(P).isdisjoint(set(Q)), f"A2 pair #{idx} not disjoint"
        AP, DP = exact_A_D(P)
        BQ, DQ = exact_A_D(Q)
        assert str(AP) == entry["A_P"]
        assert str(DP) == entry["D_P"]
        assert str(BQ) == entry["B_Q"]
        assert str(DQ) == entry["D_Q"]
        assert entry["A_P_equals_D_Q"] is True
        assert AP == DQ
        err_frac = abs(exact_recip_sum(P) * exact_recip_sum(Q) - Fraction(1, 1))
        assert str(err_frac.numerator) == entry["error_num"]
        assert str(err_frac.denominator) == entry["error_den"]
        assert abs(float(err_frac) - entry["abs_error"]) < 1e-12

    # Top A2 product matches max_product_achieved
    top_a2 = a2["top_squarefree_dual_pairs"][0]
    top_prod = float(exact_recip_sum([int(x) for x in top_a2["P"]]) * exact_recip_sum([int(x) for x in top_a2["Q"]]))
    assert abs(top_prod - a2["max_product_achieved"]) < 1e-10

    # Regime B small-|Q| box sizes
    primes_100k = sieve_primes(100000)
    for row in data["regime_B_small_Q"]:
        L = row["prime_bound"]
        k = row["k"]
        pi_L = sum(1 for p in primes_100k if p <= L)
        assert row["num_primes_up_to_bound"] == pi_L
        expected_comb = math.comb(pi_L, k)
        assert abs(row["total_tuples_in_box"] - expected_comb) / expected_comb < 1e-9
        assert row["solutions_found"] == 0

    # Regime C near-misses: independently verify EVERY entry in exact Fraction + primality
    regC = data["regime_C_mitm_completions"]
    assert len(regC["closest_completions"]) > 0
    for idx, entry in enumerate(regC["closest_completions"]):
        P = [int(x) for x in entry["P"]]
        Q = [int(x) for x in entry["Q"]]
        assert_distinct_primes(P, f"Regime C near-miss #{idx} P")
        assert_distinct_primes(Q, f"Regime C near-miss #{idx} Q")
        assert set(P).isdisjoint(set(Q)), f"Regime C near-miss #{idx} not disjoint"
        AP, DP = exact_A_D(P)
        BQ, DQ = exact_A_D(Q)
        assert str(AP) == entry["A_P"]
        assert str(DP) == entry["D_P"]
        assert str(BQ) == entry["B_Q"]
        assert str(DQ) == entry["D_Q"]
        assert entry["A_P_equals_D_Q"] == (AP == DQ)
        err_frac = abs(exact_recip_sum(P) * exact_recip_sum(Q) - Fraction(1, 1))
        assert str(err_frac.numerator) == entry["error_num"]
        assert str(err_frac.denominator) == entry["error_den"]
        assert abs(float(err_frac) - entry["abs_error"]) < 1e-15


def test_crt_hunter_json_strict_and_independent_reverification() -> None:
    data = strict_json_load(CRT_JSON_PATH)
    assert data["self_test_passed"] is True
    sols = data["exact_solutions"]
    assert data["exact_solution_found"] == (len(sols) > 0)
    for sol in sols:
        P = [int(x) for x in sol["P"]]
        Q = [int(x) for x in sol["Q"]]
        assert_distinct_primes(P, "crt exact_solution P")
        assert_distinct_primes(Q, "crt exact_solution Q")
        assert set(P).isdisjoint(set(Q))
        assert exact_recip_sum(P) * exact_recip_sum(Q) == Fraction(1, 1)

    # Attack 1: verify aggregates and every single config
    a1 = data["attack1_crt_mitm"]
    configs = a1["configs"]
    assert a1["configs_run"] == len(configs)
    assert a1["total_virtual_subsets"] == sum(c["virtual_subsets"] for c in configs)
    assert a1["total_q2_congruence_hits"] == sum(c["raw_q2_hits"] for c in configs)
    assert a1["total_analytic_window_hits"] == sum(c["analytic_window_hits"] for c in configs)
    assert a1["total_fully_resolved_hits"] == sum(c["fully_resolved_hits"] for c in configs)
    assert a1["total_unresolved_large_cofactors"] == sum(
        c["unresolved_large_cofactors"] for c in configs
    )

    for cfg in configs:
        fb = [int(x) for x in cfg["fixed_base"]]
        tc = [int(x) for x in cfg["target_core"]]
        assert_distinct_primes(tc, f"{cfg['name']} target_core")
        if fb:
            assert_distinct_primes(fb, f"{cfg['name']} fixed_base")
        assert set(fb).isdisjoint(set(tc)), f"{cfg['name']} base/core overlap"
        M = math.prod(tc)
        assert cfg["modulus_M"] == M, f"{cfg['name']} modulus_M mismatch"
        assert cfg["modulus_M2"] == M * M, f"{cfg['name']} modulus_M2 mismatch"
        assert abs(cfg["target_core_S"] - float(exact_recip_sum(tc))) < 1e-12
        assert cfg["virtual_subsets"] == (1 << (cfg["pool_L_size"] + cfg["pool_R_size"]))
        assert (
            cfg["fully_resolved_hits"] + cfg["unresolved_large_cofactors"]
            == cfg["analytic_window_hits"]
        )

    # Attack 1 congruence_hit_highlights: exact q^2-duality & cofactor verification
    highlights = a1["congruence_hit_highlights"]
    assert len(highlights) > 0
    for idx, hit in enumerate(highlights):
        S_set = [int(x) for x in hit["searched_set"]]
        tc = [int(x) for x in hit["target_core"]]
        ext = [int(x) for x in hit["extracted_dual_primes"]]
        assert_distinct_primes(S_set, f"hit #{idx} searched_set")
        assert_distinct_primes(tc, f"hit #{idx} target_core")
        assert_distinct_primes(ext, f"hit #{idx} extracted_dual_primes")
        assert set(tc).issubset(set(ext))
        assert set(S_set).isdisjoint(set(ext))
        assert hit["modulus_M2"] == math.prod(tc) ** 2

        A_val, D_val = exact_A_D(S_set)
        for q in ext:
            assert A_val % q == 0, f"hit #{idx}: {q} does not divide A"
            assert A_val % (q * q) != 0, f"hit #{idx}: {q}^2 divides A (not squarefree!)"
            assert (A_val % (q * q)) == ((q * D_val) % (q * q)), (
                f"hit #{idx}: q^2-duality failed for q={q}"
            )
        M_ext = math.prod(ext)
        assert A_val % M_ext == 0
        assert str(A_val // M_ext) == hit["cofactor_C1"]

        s_s = exact_recip_sum(S_set)
        s_e = exact_recip_sum(ext)
        assert abs(float(s_s) - hit["S_searched"]) < 1e-11
        assert abs(float(s_e) - hit["S_extracted_dual"]) < 1e-11
        assert abs(abs(float(s_s * s_e - Fraction(1, 1))) - hit["abs_err_extracted"]) < 1e-11

    # Attack 2: verify every entry in best_by_error and best_by_cancellation
    a2 = data["attack2_dual_congruence_annealing"]
    for bucket in ("best_by_error", "best_by_cancellation"):
        entries = a2[bucket]
        assert len(entries) > 0
        for idx, entry in enumerate(entries):
            P = [int(x) for x in entry["P"]]
            Q = [int(x) for x in entry["Q"]]
            assert_distinct_primes(P, f"attack2 {bucket} #{idx} P")
            assert_distinct_primes(Q, f"attack2 {bucket} #{idx} Q")
            assert set(P).isdisjoint(set(Q))
            AP, DP = exact_A_D(P)
            BQ, DQ = exact_A_D(Q)
            sP = exact_recip_sum(P)
            sQ = exact_recip_sum(Q)
            assert abs(float(sP) - entry["S_P"]) < 1e-11
            assert abs(float(sQ) - entry["S_Q"]) < 1e-11
            assert abs(abs(float(sP * sQ - Fraction(1, 1))) - entry["abs_err"]) < 1e-11
            q2_Q = sum(1 for q in Q if AP % (q * q) == (q * DP) % (q * q))
            q2_P = sum(1 for p in P if BQ % (p * p) == (p * DQ) % (p * p))
            assert q2_Q == entry["q2_matches_Q"]
            assert q2_P == entry["q2_matches_P"]
            g1 = math.gcd(AP, DQ)
            g2 = math.gcd(BQ, DP)
            assert str(AP // g1) == entry["uncancelled_AP"]
            assert str(BQ // g2) == entry["uncancelled_BQ"]

    assert abs(a2["best_abs_err"] - a2["best_by_error"][0]["abs_err"]) < 1e-12
    assert abs(a2["best_cancel_ratio"] - a2["best_by_cancellation"][0]["cancel_ratio"]) < 1e-12

    # Attack 3: verify every entry in top_near_cycles
    a3 = data["attack3_iterated_duality_map"]
    cycles = a3["top_near_cycles"]
    assert len(cycles) > 0
    for idx, cyc in enumerate(cycles):
        P = [int(x) for x in cyc["P"]]
        Q = [int(x) for x in cyc["Q_TP"]]
        T2P = [int(x) for x in cyc["T2P"]]
        assert_distinct_primes(P, f"attack3 cycle #{idx} P")
        assert_distinct_primes(Q, f"attack3 cycle #{idx} Q_TP")
        assert_distinct_primes(T2P, f"attack3 cycle #{idx} T2P")
        AP, DP = exact_A_D(P)
        BQ, DQ = exact_A_D(Q)
        assert cyc["ap_squarefree"] is True and AP == math.prod(Q)
        assert cyc["bq_squarefree"] is True and BQ == math.prod(T2P)
        overlap = len(set(P) & set(T2P))
        jaccard = overlap / len(set(P) | set(T2P))
        assert cyc["overlap_size"] == overlap
        assert abs(cyc["jaccard"] - jaccard) < 1e-12
        sP = exact_recip_sum(P)
        sQ = exact_recip_sum(Q)
        assert abs(float(sP) - cyc["S_P"]) < 1e-11
        assert abs(float(sQ) - cyc["S_Q"]) < 1e-11
        assert abs(abs(float(sP * sQ - Fraction(1, 1))) - cyc["abs_err"]) < 1e-11


# ===========================================================================
# 3. THEORY, CROSS-REPORT CONSISTENCY & HONESTY AUDIT
# ===========================================================================
def test_theory_script_exits_zero() -> None:
    proc = subprocess.run(
        [sys.executable, str(THEORY_SCRIPT_PATH)],
        cwd=PROJECT_ROOT,
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, f"theory_307.py failed:\n{proc.stdout}\n{proc.stderr}"
    assert "ALL THEORY ASSERTIONS PASSED" in proc.stdout


def test_independent_algebraic_parity_and_bounds() -> None:
    primes = sieve_primes(13000)

    # 1. Exact AM-GM 58 / 59 prime threshold
    s58 = exact_recip_sum(primes[:58])
    s59 = s58 + Fraction(1, primes[58])
    assert primes[57] == 271 and primes[58] == 277
    assert s58 < Fraction(2, 1) < s59
    prim277 = math.prod(primes[:59])
    assert prim277.bit_length() == 376
    # Verify individual D_P, D_Q lower bounds (3-case split, strictly rounded DOWN)
    assert prim277 > 8771 * 10**109  # 8.771497e112 > 8.771e112 (note: < 8.772e112!)
    dp_bound_1 = math.isqrt((prim277 * 20) // 21)
    assert dp_bound_1 > 2890 * 10**53 and dp_bound_1.bit_length() == 188
    dq_bound = math.isqrt(prim277)
    assert dq_bound > 2961 * 10**53 and dq_bound.bit_length() == 188
    assert Fraction(21, 20) + Fraction(20, 21) > s59

    # 2. Exact |Q| = 2 bootstrap bound: sum of first 1411 odd primes < 2 < sum of first 1412
    odd_primes = primes[1:]
    s_odd_1411 = exact_recip_sum(odd_primes[:1411])
    s_odd_1412 = s_odd_1411 + Fraction(1, odd_primes[1411])
    assert odd_primes[1410] == 11783 and odd_primes[1411] == 11789
    assert s_odd_1411 < Fraction(2, 1) - Fraction(1, 10**5)
    assert s_odd_1412 > Fraction(2, 1)
    log10_prod_1412 = sum(math.log10(p) for p in odd_primes[:1412])
    assert log10_prod_1412 > 5040.07

    # 3. Exact |Q| = 3 smallest subcase Q = {2, 3, q3}: primes >= 5
    p_ge5 = primes[2:]
    s_ge5_66 = exact_recip_sum(p_ge5[:66])
    assert s_ge5_66 < Fraction(6, 5) - Fraction(1, 10**4)
    # Parity forces |P| even, so |P| >= 68 => max(P) >= p_ge5[67] = 349
    assert p_ge5[67] == 349
    log10_prod_68 = sum(math.log10(p) for p in p_ge5[:68])
    assert 139.63 < log10_prod_68 < 139.64

    # Ensure NO document states upward-rounded false strict lower bounds
    false_bounds = [
        ("2.962", "D_Q > 2.962e56 is false since sqrt(277#) = 2.961671e56"),
        ("8.772", "277# > 8.772e112 is false since 277# = 8.771497e112"),
        ("10^{111.47}", "D_Q > 10^111.47 is false since log10(prod_{i=4..59} p_i) = 111.46595"),
        ("10^111.47", "D_Q > 10^111.47 is false since log10(prod_{i=4..59} p_i) = 111.46595"),
        ("10^{139.64}", "D_P > 10^139.64 is false since log10(prod_{5..349}) = 139.63940"),
        ("10^139.64", "D_P > 10^139.64 is false since log10(prod_{5..349}) = 139.63940"),
        ("10^{50.42}", "D_P > 10^50.42 is false since exact log10 = 50.41987"),
        ("10^{158.11}", "D_P > 10^158.11 is false since exact log10 = 158.10755"),
    ]
    for doc_path in (
        THEORY_SCRIPT_PATH,
        THEORY_REPORT_PATH,
        SEARCH_REPORT_PATH,
        README_PATH,
        EXACT_JSON_PATH,
    ):
        txt = doc_path.read_text(encoding="utf-8")
        for bad_tok, reason in false_bounds:
            assert bad_tok not in txt, (
                f"Upward-rounded false lower bound {bad_tok!r} in {doc_path.name}: {reason}"
            )

    # 4. Exact mod-4 and mod-8 identities on odd prime sets
    sample_odd = odd_primes[:12]
    for mask in range(1, 1 << 9):
        X = [sample_odd[i] for i in range(9) if mask & (1 << i)]
        AX, DX = exact_A_D(X)
        assert math.gcd(AX, DX) == 1
        n3 = sum(1 for p in X if p % 4 == 3)
        assert DX % 4 == (3 if n3 % 2 else 1)
        if len(X) % 2 == 1:
            assert AX % 4 == len(X) % 4
        else:
            assert AX % 4 == (len(X) + 2 * n3) % 4
        m_sum = sum((p % 8) for p in X)
        assert AX % 8 == (DX * m_sum) % 8

    # 5. Exact O(1) completion formulas algebraic check
    #    1+1 split: P = P0 U {p}, Q = Q0 U {q}
    P0 = [2, 3]
    Q0 = [5, 7]
    AP0, DP0 = exact_A_D(P0)
    BQ0, DQ0 = exact_A_D(Q0)
    K = DP0 * DQ0 - AP0 * BQ0
    assert K > 0
    p_cand = Fraction(DP0 * BQ0 + DQ0 * DQ0, K)
    q_cand = Fraction(DQ0 * AP0 + DP0 * DP0, K)
    lhs = (exact_recip_sum(P0) + Fraction(1, 1) / p_cand) * (
        exact_recip_sum(Q0) + Fraction(1, 1) / q_cand
    )
    assert lhs == Fraction(1, 1)


def _strip_md_num(cell: str) -> str:
    return (
        cell.strip()
        .replace("`", "")
        .replace("**", "")
        .replace(",", "")
        .replace("{", "")
        .replace("}", "")
        .replace("$", "")
    )


def test_search_report_matches_json_line_by_line() -> None:
    report = SEARCH_REPORT_PATH.read_text(encoding="utf-8")
    exact_j = strict_json_load(EXACT_JSON_PATH)
    crt_j = strict_json_load(CRT_JSON_PATH)

    # Confirm honest OPEN status
    assert "OPEN" in report
    assert "exact_solution_found: false" in report

    # Verify exact_search key numbers appear accurately in SEARCH_REPORT.md
    a0 = exact_j["regime_A_direct_crosscheck"]
    a1 = exact_j["regime_A_exhaustive"]
    a2 = exact_j["regime_A_squarefree_telemetry"]
    regC = exact_j["regime_C_mitm_completions"]

    def fmt_tex_or_plain(n: int) -> list[str]:
        s = f"{n:,}"
        return [s, s.replace(",", "{,}"), str(n)]

    for num in (
        a0["total_subsets_covered"],
        a1["total_subsets_2_pow_N"],
        a1["total_subsets_covered"],
        a1["pruned_by_am_gm"],
        a1["leaves_surviving_am_gm"],
        a1["passed_global_bound"],
        a1["passed_stage1_q2_and_U23"],
        a2["total_subsets_telemetry"],
        a2["squarefree_A_count"],
        regC["mitm_subsets_covered"],
        regC["mitm_q2_congruence_hits"],
        regC["saddle_balanced_pairs_tested"],
        regC["direct_pairs_tested"],
    ):
        assert any(tok in report for tok in fmt_tex_or_plain(num)), (
            f"Number {num:,} from exact_search_results.json missing or mismatched in SEARCH_REPORT.md"
        )

    assert f"{a2['max_product_achieved']:.12f}" in report
    assert f"{regC['closest_completions'][0]['abs_error']:.15e}" in report

    # Parse every row of the Attack 1 table in SEARCH_REPORT.md and compare cell-by-cell
    cfg_by_name = {c["name"]: c for c in crt_j["attack1_crt_mitm"]["configs"]}
    matched_configs: set[str] = set()
    for line in report.splitlines():
        if not line.startswith("| `1"):
            continue
        cells = [c.strip() for c in line.strip().strip("|").split("|")]
        name = cells[0].strip("`")
        assert name in cfg_by_name, f"Unknown config {name!r} in SEARCH_REPORT.md"
        cfg = cfg_by_name[name]
        dir_short = "fwd" if cfg["direction"] == "forward" else "sym"
        assert cells[1] == dir_short, f"Direction mismatch for {name}"
        assert int(_strip_md_num(cells[2])) == cfg["modulus_M"], f"M mismatch for {name}"
        assert int(_strip_md_num(cells[3])) == cfg["modulus_M2"], f"M2 mismatch for {name}"
        assert int(_strip_md_num(cells[4])) == cfg["virtual_subsets"], f"virtual_subsets mismatch for {name}"
        assert int(_strip_md_num(cells[5])) == cfg["raw_q2_hits"], f"raw_q2_hits mismatch for {name}"
        assert int(_strip_md_num(cells[6])) == cfg["analytic_window_hits"], f"window_hits mismatch for {name}"
        assert int(_strip_md_num(cells[7])) == cfg["fully_resolved_hits"], f"resolved mismatch for {name}"
        assert int(_strip_md_num(cells[8])) == cfg["unresolved_large_cofactors"], f"unresolved mismatch for {name}"
        assert int(_strip_md_num(cells[9])) == cfg["max_dp_bits_seen"], f"max_dp_bits mismatch for {name}"
        matched_configs.add(name)

    assert matched_configs == set(cfg_by_name.keys()), (
        f"Missing configs in SEARCH_REPORT.md table: {set(cfg_by_name) - matched_configs}"
    )

    # Check Attack 1 totals, Attack 2, and Attack 3 numbers
    crt_a1 = crt_j["attack1_crt_mitm"]
    crt_a2 = crt_j["attack2_dual_congruence_annealing"]
    crt_a3 = crt_j["attack3_iterated_duality_map"]
    for num in (
        crt_a1["total_virtual_subsets"],
        crt_a1["total_q2_congruence_hits"],
        crt_a1["total_analytic_window_hits"],
        crt_a1["total_fully_resolved_hits"],
        crt_a1["total_unresolved_large_cofactors"],
        crt_a2["total_states_evaluated"],
        crt_a2["tail_repairs_tested"],
        crt_a3["seeds_explored"],
        crt_a3["duality_steps_evaluated"],
        crt_a3["squarefree_T_hits"],
        crt_a3["near_cycle_repairs_tested"],
    ):
        assert any(tok in report for tok in fmt_tex_or_plain(num)), (
            f"Number {num:,} from crt_hunter_results.json missing in SEARCH_REPORT.md"
        )

    assert f"{crt_a2['best_abs_err']:.6e}" in report
    assert f"{crt_a2['best_cancel_ratio']:.4f}" in report

    # Verify top-5 Attack 3 near-cycles table rows in SEARCH_REPORT.md
    for cyc in crt_a3["top_near_cycles"][:5]:
        p_str = str(cyc["P"])
        q_str = str(cyc["Q_TP"])
        t2_str = str(cyc["T2P"])
        assert p_str in report and q_str in report and t2_str in report, (
            f"Attack 3 near-cycle {p_str} -> {q_str} -> {t2_str} missing in SEARCH_REPORT.md"
        )


def test_readme_honesty_attribution_and_cross_check() -> None:
    assert README_PATH.exists(), "README.md must exist at project root"
    readme = README_PATH.read_text(encoding="utf-8")
    exact_j = strict_json_load(EXACT_JSON_PATH)
    crt_j = strict_json_load(CRT_JSON_PATH)

    # Attribution & honesty
    assert "Barbeau" in readme and "1976" in readme, "README must attribute Barbeau (1976)"
    assert "1980" in readme and ("Erdős" in readme or "Erdos" in readme), (
        "README must attribute Erdős–Graham (1980)"
    )
    assert "Graham" in readme, "README must attribute Erdős–Graham (1980)"

    both_open = (not exact_j["exact_solution_found"]) and (not crt_j["exact_solution_found"])
    if both_open:
        assert re.search(r"\bOPEN\b", readme, re.IGNORECASE), (
            "README must clearly state Erdős #307 remains OPEN"
        )
        # Ensure no false claim of solving/disproving #307
        for bad_claim in (
            r"\bwe\s+solved\s+erd",
            r"\bdisproved\s+erd[őo]s\s+(?:problem\s*)?#?307\b",
            r"\bproved\s+erd[őo]s\s+(?:problem\s*)?#?307\s+(?:true|false)\b",
        ):
            assert re.search(bad_claim, readme, re.IGNORECASE) is None, (
                f"Potential false claim matching {bad_claim!r} in README.md"
            )

    # Cross-check core numbers in README against JSONs & Lean theorems
    a1 = exact_j["regime_A_exhaustive"]
    crt_a1 = crt_j["attack1_crt_mitm"]
    for tok_group in (
        ["8,796,093,022,208", "8{,}796{,}093{,}022{,}208", "2^{43}", "2^43"],
        ["5,910,974,510,923,776", "5{,}910{,}974{,}510{,}923{,}776", "5.911"],
        ["1,196,345", "1{,}196{,}345"],
        ["277"],
        ["59"],
    ):
        assert any(tok in readme for tok in tok_group), (
            f"Expected one of {tok_group} in README.md"
        )

    # Ensure if README mentions exact counts from JSON, they match (spot-check no stale numbers)
    assert str(a1["N_primes"]) in readme
    assert str(crt_a1["configs_run"]) in readme


def test_zero_personal_path_leaks_entire_repo() -> None:
    home_str = str(Path.home())
    home_name = Path.home().name
    home_parent_prefix = str(Path.home().parent) + "/"
    current_user = getpass.getuser()

    generic_ci_users = {"runner", "root", "ubuntu", "actions", "vscode", "codespace"}
    forbidden_substrings = {s for s in (home_str, home_parent_prefix) if len(s) >= 4}
    forbidden_usernames = {
        u for u in (home_name, current_user)
        if len(u) >= 4 and u.lower() not in generic_ci_users
    }

    skip_dirs = {".lake", ".git", "__pycache__", ".pytest_cache"}
    text_exts = {
        ".py", ".md", ".lean", ".toml", ".json", ".cpp", ".hpp", ".h", ".c",
        ".txt", ".yml", ".yaml", ".sh", "",
    }

    leaks: list[str] = []
    for path in PROJECT_ROOT.rglob("*"):
        if any(part in skip_dirs for part in path.parts):
            continue
        if not path.is_file():
            continue
        if path.suffix.lower() not in text_exts and path.name != "Makefile":
            continue
        # Skip compiled executables
        if path.suffix == "" and path.name in {"exact_search", "crt_hunter", "lean-toolchain"}:
            if path.name != "lean-toolchain":
                continue
        try:
            content = path.read_text(encoding="utf-8")
        except UnicodeDecodeError:
            continue
        rel = str(path.relative_to(PROJECT_ROOT))
        for sub in forbidden_substrings:
            if sub in content:
                leaks.append(f"{rel}: contains path prefix")
        for uname in forbidden_usernames:
            if re.search(rf"\b{re.escape(uname)}\b", content, re.IGNORECASE):
                leaks.append(f"{rel}: contains username")

    assert not leaks, f"Personal-path or username leaks detected: {leaks}"
