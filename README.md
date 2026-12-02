# Erdős Problem #307: Pure Lean 4 Formalization, Number-Theoretic Analysis & Exact C++20 Search

> **Problem (Barbeau 1976; Erdős–Graham 1980, Problem #307):**
> Do there exist two finite sets of primes $P$ and $Q$ such that
>
> $$\left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right) = 1?$$

**Status:** **OPEN.** No exact solution $(P, Q)$ was found (`exact_solution_found: false` in both search engines). This repository delivers:
1. A **zero-Mathlib, zero-warning Pure Lean 4 formalization** (`lean_project/`) proving Fundamental Duality, Universal $q^2$-Duality, exact 2-adic/mod-4 obstructions, small-cardinality exclusions, and the global AM-GM primorial lower bounds ($|P| + |Q| \ge 59$, $\max(P \cup Q) \ge 277$, $D_P D_Q \ge \prod_{p \le 277} p$, and $D_P, D_Q > 10^{55} > 2^{182}$).
2. A **rigorous algebraic and analytic number theory study** (`research/THEORY_REPORT.md`, `research/theory_307.py`) establishing 188-bit denominator floors, small-cardinality bootstrap cutoffs, a proof of **universal local satisfiability modulo every integer $M$**, and a local-corrected saddle-point density heuristic ($E(x) \sim C_{307}\ln x \to \infty$ with $C_{307} \approx 10^{-87.97}$).
3. Two **zero-dependency native C++20 multi-threaded search engines** (`search_cpp/exact_search.cpp`, `search_cpp/crt_hunter.cpp`) exhausting all $2^{43} = 8{,}796{,}093{,}022{,}208$ prime subsets of $\{p_1,\dots,p_{43}\}$ ($p_{43}=191$) unconditionally on the dual set, and scanning $5{,}910{,}974{,}510{,}923{,}776$ ($5.911 \times 10^{15}$) virtual prime subsets via $q^2$-duality CRT meet-in-the-middle.

---

## 1. Pure Lean 4 Formalization (`lean_project/`)

Built against `leanprover/lean4-nightly:nightly-2026-11-17` with **zero Mathlib dependency**, `warningAsError = true`, zero forbidden axioms or shortcuts, and every theorem verified by `#print axioms` to depend strictly on Lean 4 core axioms (`propext`, `Classical.choice`, `Quot.sound`, or none).

| Module | Key Definitions & Kernel-Verified Theorems | Mathematical Statement |
| :--- | :--- | :--- |
| `Erdos307/Defs.lean` | `IsPrime`, `IsPrimeSet`, `D`, `A`, `A_sum`, `recipSum`, `IsErdos307Solution`, `Erdos307Exists`, `A_eq_A_sum`, `recipSum_eq_divInt`, `recipSum_mul_eq_one_iff`, `isErdos307Solution_iff` | Exact rational formulation `recipSum P * recipSum Q = 1` over duplicate-free prime lists, proved equivalent to `A P * A Q = D P * D Q` with $D(P) = \prod_{p\in P} p$ and $A(P) = \sum_{p\in P} D(P)/p$. |
| `Erdos307/Duality.lean` | `A_mod_eq_div_mod`, `not_dvd_A_of_mem`, `coprime_A_D`, `duality_iff`, `duality_of_solution`, `disjoint_of_solution`, `squarefree_A_of_solution`, `q_div_duality_of_solution`, `q_sq_duality_of_solution`, `p_sq_duality_of_solution`, `recipSum_ne_nat`, `recipSum_ne_one`, `strict_ordering_of_solution` | $\gcd(A(P), D_P) = 1$; **Fundamental Duality** $S(P)S(Q)=1 \iff (A(P) = D_Q \land A(Q) = D_P)$; automatic disjointness ($P \cap Q = \emptyset$) and squarefreeness of $A(P), A(Q)$; **Universal $q^2$-Duality** $A(P) \equiv q D_P \pmod{q^2}$ for all $q \in Q$; impossibility of $S(P) \in \mathbb{Z}_{\ge 1}$; strict ordering (WLOG $S(P) > 1 > S(Q)$). |
| `Erdos307/Obstructions.lean` | `nonempty_of_solution`, `card_ge_two_of_solution`, `card_ge_three_of_gt`, `card_ge_four_of_solution_gt`, `two_mem_P_obstruction`, `pair_Q_mod_four_of_two_mem_P`, `A_mod_four_of_odd_prime_set`, `two_mem_P_mod_four_counts`, `both_odd_obstruction`, `both_odd_mod_four_counts`, `odd_card_ge_nine_of_gt`, `odd_only_total_card_ge_twelve`, `card_ge_ten_of_two_mem_Q_gt`, `min_bound_Q_of_solution`, `card_ge_ten_of_pair_Q` | No solution with $|P| \le 1$ or $|Q| \le 1$; WLOG $S(P) > 1 \implies |P| \ge 4$ (uniqueness of $\{2,3,5\}$ at $|P|=3$ with $A=31$ prime); $2 \notin P$ and $S(P) > 1 \implies |P| \ge 9$; unconditional $|Q| = 2 \implies |P| \ge 10$; exact 2-adic/mod-4 laws ($2 \in P \implies 2 \notin Q$, $A(Q) \equiv 2 \pmod 4$, $|Q|$ even, $\sum_{q\in Q} q \equiv 2 \pmod 4$, $n_3(Q) \equiv |Q|/2 + 1 \pmod 2$, $n_1(P\setminus\{2\}) \equiv n_3(Q) \pmod 2$; and $2 \notin P \cup Q \implies |P|,|Q|$ both odd with $n_3(Q) \equiv (|P|-1)/2 \pmod 2$). |
| `Erdos307/Bounds.lean` | `union_isPrimeSet_of_solution`, `am_gm_sum_gt_two`, `not_prime_of_isCompositeWitness`, `primeSet_A_lt_two_D_of_card_le_58`, `total_card_ge_59_of_solution`, `max_prime_ge_277_of_solution`, `primorial_277_le_D_mul_D`, `both_D_gt_ten_pow_55`, `both_D_gt_two_pow_182` | **AM-GM Sum Bound** $2 D(P \cup Q) < A(P \cup Q)$ ($S(P)+S(Q)>2$); **Global 59-Prime Cutoff** $|P| + |Q| \ge 59$; $\max(P \cup Q) \ge 277$; primorial lower bound $D_P D_Q \ge \prod_{p \le 277} p > 8.77 \times 10^{112}$; and **182-bit individual denominator lower bound** $D_P > 10^{55} > 2^{182}$ and $D_Q > 10^{55} > 2^{182}$ (proving 128-bit arithmetic cannot represent any solution). |

---

## 2. Algebraic & Analytic Number Theory (`research/THEORY_REPORT.md`)

All bounds and identities are proved in `research/THEORY_REPORT.md` and independently verified with exact `fractions.Fraction` and arbitrary-precision arithmetic in `research/theory_307.py`:

- **Sharp 188-Bit Individual Floors:** Refining the AM-GM bound $S(P \cup Q) > 2$ ($D_P D_Q \ge \prod_{p \le 277} p > 8.771 \times 10^{112}$, 376 bits) via a 3-case split on $t = S(P) > 1$ yields $D_P > 2.890 \times 10^{56}$ ($\ge 188$ bits) and $D_Q > 2.961 \times 10^{56}$ ($\ge 188$ bits).
- **Small-Cardinality Bootstrap Cutoffs (WLOG $S(P) > 1 > S(Q)$):**
  - $|P| = 4$: forces the single family $P = \{2, 3, 5, p\}$ with $|Q| \ge 56$ (even), $\max(Q) \ge 277$, $D_Q > 10^{111.46}$, $p > 10^{109.97}$, and $30 D_Q - 31 B(Q) = 900$.
  - $|Q| = 2$: bootstraps unconditionally to $|P| \ge 1412$ (even), $\max(P) \ge 11789$, and $D_P, q_2 > 10^{5040.07}$.
  - $|Q| = 3$: parity forces $2 \notin P$; bootstrapping all subcases proves $|P| \ge 68$ (even), $\max(P) \ge 349$, and $D_P > 10^{139.63}$.
  - Odd-only case ($2 \notin P \cup Q$): forces $|P|, |Q|$ both odd, $|P| + |Q| \ge 1412$, $\max(P \cup Q) \ge 11789$, and $D_P D_Q > 10^{5040.07}$.
- **Zero Local / Congruence Obstructions:** Proved via Dirichlet's theorem on primes in arithmetic progressions that for **every** modulus $M \ge 1$ and every disjoint 3-way split of $\operatorname{supp}(M)$, there exist finite disjoint prime sets $(P, Q)$ satisfying $A(P) \equiv D_Q \pmod M$ and $B(Q) \equiv D_P \pmod M$ with exact squarefree prime-power valuations (constructively witnessed for all 27/27 splits mod $1800 = 2^3 \cdot 3^2 \cdot 5^2$, all 27/27 splits mod $1176 = 2^3 \cdot 3 \cdot 7^2$, and all 81/81 splits mod $1260 = 2^2 \cdot 3^2 \cdot 5 \cdot 7$). Thus no purely modular or $p$-adic argument can disprove #307.
- **Local-Corrected Saddle-Point Heuristic:** The exact local singular series $\delta_r = (r+1)/(r+2)$ cancels $(1 + 2/r)\delta_r = 1 + 1/r$, predicting infinitely many solutions asymptotically:
  $$E(x) \sim C_{307}\ln x \longrightarrow \infty \quad (x \to \infty), \qquad C_{307} \approx 10^{-87.97},$$
  with peak density at balanced splits $t = S(P) \to 1^+$, $\mathbb{E}|P| \approx \mathbb{E}|Q| \approx 31.4$, and $\mathbb{E}\log_{10} D_P \approx 63.2$.

---

## 3. Computational Search Results (`research/SEARCH_REPORT.md`)

Two independent C++20 engines (12 threads, zero warnings under `-std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic -pthread`) were validated via positive controls (`--self-test`) and independently cross-checked with exact Python `fractions.Fraction` arithmetic.

| Engine & Regime | Scope & Key Verified Metrics | Exact Solutions |
| :--- | :--- | :---: |
| **`exact_search` — Positive Controls** | **7 / 7 PASS** (`u256`/`u512`, Carmichael rejection, primorial `277#` verification, Regime A/B/C rediscoveries, 57-term Barbeau semiprime identity, $q^2$-duality pipeline) | — |
| **`exact_search` — Regime A1 (Exhaustive $N=43$, $p_{43}=191$)** | Exhausted all $2^{43} = 8{,}796{,}093{,}022{,}208$ subsets ($8{,}796{,}093{,}022{,}164$ with $|X|\ge 2$; $8{,}790{,}870{,}106{,}353$ pruned by exact AM-GM $D_X^2 S(X) < \prod_{p \le 277} p$, $5{,}222{,}915{,}855$ leaves surviving, $97{,}540{,}552$ Stage-1 hits, `0` Stage-2 hits, `39.554034s`). **Proves no solution has $P \subseteq \{p_1,\dots,p_{43}\}$ or $Q \subseteq \{p_1,\dots,p_{43}\}$** (unconditional on the dual set). Cross-checked without AM-GM on $N=26$ ($67{,}108{,}837$ subsets, `0.083974s`). | **0** |
| **`exact_search` — Regime A2 ($N=17$, $p_{17}=59$)** | All `131,054` subsets factored (`0.147438s`): `103,334` (`78.8484%`) squarefree $A(X)$, `0` exact 2-cycles, max product `0.682836761537`. | **0** |
| **`exact_search` — Regime B (Small-$|Q|$ Boxes)** | Exhaustive $U_{\mathrm{excl}}(Q, B(Q))$ sweeps for $|Q| \in \{2,3,4\}$ ($\le 100{,}000$; up to $3.52\times 10^{14}$ tuples), $|Q|=5$ ($\le 10{,}000$), $|Q|=6$ ($\le 5{,}000$), $|Q|=7$ ($\le 2{,}000$), $|Q|=8$ ($\le 1{,}000$): `0` surviving candidates. | **0** |
| **`exact_search` — Regime C (MITM & Saddle Completions)** | `28` cores, `30,064,771,072` MITM subsets (`521` $q^2$-hits), `50,000` saddle-point balanced pairs, `207,977` direct pairs (`0.109966s`); closest disjoint analytic near-miss $|S(P)S(Q)-1| = 1.058266 \times 10^{-10}$. | **0** |
| **`crt_hunter` — Positive Controls** | **4 / 4 PASS** (`BigUInt` 128/200-bit checks, deterministic 64-bit Miller-Rabin & Pollard-Rho, $q^2$-duality CRT forcing mod $1{,}334{,}025$, relaxed-target 1p/2p/(1+1) rediscovery & $T(P)$). | — |
| **`crt_hunter` — Attack 1 ($q^2$-Duality CRT MITM)** | **22 cores**, **`5,910,974,510,923,776`** ($5.911 \times 10^{15}$) virtual subsets (`8.49s`, $D_P$ up to 909 bits), **`1,196,345`** exact $q^2$-duality hits, **`1,065,432`** window hits, **`1,065,050`** (`99.964%`) resolved non-solutions (`0` unresolved across all 8 saddle-point `1S` configs; `382` >140-digit cofactors in `1A`/`1C`). | **0** |
| **`crt_hunter` — Attack 2 (Dual Congruence Annealing)** | `1,326,464` exact `BigUInt` states, `5,649` $O(1)$ tail repairs (`3.71s`), `max_q2_matches_total = 7`, `best_abs_err = 3.386997e-07`, `best_cancel_ratio = 0.0951`. | **0** |
| **`crt_hunter` — Attack 3 (Iterated Duality Map $T(P)$)** | `67,128` seeds, `234,057` duality steps (`147,539` squarefree), `640,032` near-cycle repairs (`0.86s`), best double-squarefree near-2-cycle $P=\{2,3,5,61,71\} \mapsto Q=\{67,2063\} \mapsto T^2(P)=\{2,3,5,71\}$ (Jaccard `0.8000`, overlap `4`; max overlap `5`). | **0** |

---

## 4. Repository Layout & Reproducibility

```text
.
├── README.md
├── lean_project/
│   ├── lean-toolchain          # leanprover/lean4-nightly:nightly-2026-11-17
│   ├── lakefile.toml           # warningAsError = true, zero Mathlib
│   ├── Erdos307.lean
│   └── Erdos307/
│       ├── Defs.lean           # Exact prime sets, Rat reciprocal sums, integer equivalence
│       ├── Duality.lean        # Fundamental Duality, disjointness, squarefreeness, q^2-duality
│       ├── Obstructions.lean   # Cardinality bounds (|P|>=4, odd>=9, |Q|=2 -> |P|>=10) & mod-4 laws
│       └── Bounds.lean         # AM-GM S(P)+S(Q)>2, |P|+|Q|>=59, max>=277, D_P*D_Q>=277#, D_P,D_Q>2^182
├── research/
│   ├── THEORY_REPORT.md        # Complete algebraic & analytic number theory report
│   ├── SEARCH_REPORT.md        # Integrated computational search report
│   ├── theory_307.py           # Exact Fraction & arbitrary-precision verification script
│   ├── exact_search_results.json
│   └── crt_hunter_results.json
├── search_cpp/
│   ├── Makefile
│   ├── exact_search.cpp        # Exhaustive u256/u512 engine (Regimes A1, A2, B, C)
│   └── crt_hunter.cpp          # Arbitrary-precision BigUInt q^2-duality CRT & heuristic hunter
└── tests/
    └── test_erdos307.py        # Adversarial QA & cross-verification suite
```

### Build & Verification Commands

```bash
# 1. Build and verify the pure Lean 4 library (0 warnings, core axioms only)
cd lean_project && lake build Erdos307

# 2. Run the exact Python theory verification suite
python3 research/theory_307.py

# 3. Build and self-test both C++20 engines
cd search_cpp && make all && ./exact_search --self-test && ./crt_hunter --self-test

# 4. Run the full adversarial QA suite
pytest tests/test_erdos307.py
```

---

## References

- E. J. Barbeau, *Computer challenge corner: Problem 477*, Journal of Recreational Mathematics **8** (1976), 196–198.
- P. Erdős and R. L. Graham, *Old and New Problems and Results in Combinatorial Number Theory*, Monographies de L'Enseignement Mathématique **28**, Université de Genève (1980), p. 41 (Erdős Problem #307).
