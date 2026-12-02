# Computational Search Report — Erdős Problem #307

**Problem (Barbeau 1976; Erdős–Graham 1980, Problem #307):**
Do there exist two finite sets of primes $P$ and $Q$ such that
$$\left(\sum_{p \in P} \frac{1}{p}\right)\left(\sum_{q \in Q} \frac{1}{q}\right) = 1?$$

**Overall Computational Status:** **OPEN** — **No exact solution $(P, Q)$ was found** (`exact_solution_found: false` in both `research/exact_search_results.json` and `research/crt_hunter_results.json`).

---

## 1. Executive Summary

Two independent, zero-external-dependency native C++20 multi-threaded search engines (12 threads, compiled with `-std=c++20 -O3 -march=native -Wall -Wextra -Wpedantic -pthread`) attacked Erdős Problem #307 from complementary angles, exploiting the **Fundamental Duality Theorem** ($A(P)=D_Q \land B(Q)=D_P$), the **Exact $q^2$-Duality Theorem** ($\sum_{p\in P} p^{-1} \equiv q \pmod{q^2}$ for every $q \in Q$), the **AM-GM Global Primorial Bound** ($|P|+|Q| \ge 59$, $\max(P\cup Q) \ge 277$, $D_P D_Q \ge \prod_{p \le 277} p > 8.77 \times 10^{112}$, both $D_P, D_Q > 2.89 \times 10^{56}$, i.e. $\ge 188$ bits), and **exact $O(1)$ 1-prime, 2-prime, and $(1+1)$-split tail-completion formulas**.

| Engine & File | Machine Precision | Self-Test Positive Controls | Primary Coverage | Exact Solutions |
| :--- | :--- | :--- | :--- | :---: |
| **`exact_search`** (`search_cpp/exact_search.cpp`) | Exact `u256` / `u512` | **7 / 7 PASS** | Exhaustive $N = 43$ ($2^{43} = 8{,}796{,}093{,}022{,}208$ subsets, $p_{43}=191$); small-$|Q|$ boxes $|Q| \in [2,8]$ up to $3.52\times 10^{14}$; 28 MITM cores ($30{,}064{,}771{,}072$ subsets) & 50,000 saddle-point completions | **0** |
| **`crt_hunter`** (`search_cpp/crt_hunter.cpp`) | Arbitrary-precision `BigUInt` (base $2^{64}$) | **4 / 4 PASS** | $5{,}910{,}974{,}510{,}923{,}776$ ($5.911 \times 10^{15}$) virtual prime subsets across 22 $q^2$-duality CRT cores (`1,196,345` exact $q^2$-duality hits, `99.964%` resolved); `1,326,464` dual-congruence annealing states; `234,057` duality-map $T(P)$ steps (`640,032` near-cycle repairs) | **0** |

All JSON outputs (`research/exact_search_results.json` and `research/crt_hunter_results.json`) pass strict JSON parsing (rejecting `NaN`/`Infinity`) and independent exact Python `fractions.Fraction` + deterministic primality verification on every recorded near-miss, congruence hit, and near-2-cycle.

---

## 2. Shared Algebraic Reductions Exploited by Both Engines

Writing $D_P = \prod_{p\in P} p$, $A(P) = \sum_{p\in P} (D_P/p)$ and $D_Q = \prod_{q\in Q} q$, $B(Q) = \sum_{q\in Q} (D_Q/q)$:

1. **Fundamental Duality:** Because $\gcd(A(P), D_P) = \gcd(B(Q), D_Q) = 1$,
   $$S(P) S(Q) = 1 \iff A(P) = D_Q  \quad \land \quad  B(Q) = D_P,$$
   forcing $P \cap Q = \emptyset$ and squarefreeness of $A(P)$ and $B(Q)$.
2. **Exact $q^2$-Duality Theorem:** For every $q \in Q$, $B(Q) \equiv D_Q/q \pmod q$, so substituting $B(Q)=D_P$ and $D_Q=A(P)$ yields
   $$D_P \equiv \frac{A(P)}{q} \pmod q \iff A(P) \equiv q D_P \pmod{q^2} \iff \sum_{p\in P} p^{-1} \equiv q \pmod{q^2},$$
   and symmetrically $\sum_{q\in Q} q^{-1} \equiv p \pmod{p^2}$ for every $p \in P$.
   - *Exhaustive pruning win:* During trial division of $A(P)$, each small prime factor $q \mid A(P)$ must satisfy $(A(P)/q) \equiv D_P \pmod q$ — automatically rejecting $q^2 \mid A(P)$ and eliminating a fraction $1 - 1/q$ of non-solutions in $O(1)$ without factoring.
   - *CRT Meet-in-the-Middle win:* For any target core $Q_0$ with $M = \prod_{q\in Q_0} q$, Chinese Remainder Theorem produces a **unique target $T(Q_0) \pmod{M^2}$**, boosting congruence-hit probability by **$M^2$** (up to $3.36 \times 10^{15}\times$) while automatically enforcing $M \mid A(P)$, $q^2 \nmid A(P)$, and $B(Q) \equiv D_P \pmod M$.
3. **Exact AM-GM Primorial Lower Bound:** Since $S(P)S(Q)=1$ and $S(P)\neq 1$, $S(P\cup Q) = S(P)+S(Q) > 2$. Because $\sum_{i=1}^{58} 1/p_i < 2 < \sum_{i=1}^{59} 1/p_i$ ($p_{59} = 277$), every solution satisfies $D_P D_Q = D_P A(P) = D_P^2 S(P) \ge \prod_{p \le 277} p > 8.77 \times 10^{112}$ ($\log_2(\prod_{p \le 277} p) \approx 375.188770$), $|P|+|Q| \ge 59$, and $\min(D_P, D_Q) > 2.89 \times 10^{56}$ ($\ge 188$ bits). Consequently, 128-bit arithmetic cannot hold any actual solution; both engines use exact `u256`/`u512` or arbitrary-precision `BigUInt`.
4. **Exact $O(1)$ Tail Completion Formulas:** Given disjoint $(P_0, Q_0)$ with $K = D_{P_0} D_{Q_0} - A(P_0) B(Q_0) > 0$:
   - *1-prime completion ($P_0 \cup \{p\}$):* reduced gap $u/v = K / (D_{P_0} B(Q_0))$ has $u = 1$ and $v$ prime $\notin P_0 \cup Q_0$.
   - *2-prime completion ($P_0 \cup \{p_1, p_2\}$):* reduced gap $u/v$ has discriminant $u^2 - 4v = d^2 > 0$ with $(u \pm d)/2$ distinct primes $\notin P_0 \cup Q_0$.
   - *$(1+1)$-split completion ($P_0 \cup \{p\}, Q_0 \cup \{q\}$):* Cramer's rule gives unique candidates $p = (D_{Q_0}^2 + B(Q_0) D_{P_0})/K$ and $q = (D_{P_0}^2 + A(P_0) D_{Q_0})/K$, which must be exact integers and distinct primes $\notin P_0 \cup Q_0$.

---

## 3. Engine 1: Exact Exhaustive & Meet-in-the-Middle Engine (`search_cpp/exact_search.cpp`)

Telemetry source: `research/exact_search_results.json` (12 threads, `exact_solution_found: false`).

### 3.1 Positive Controls (`--self-test`)

All **7 / 7** positive controls passed (`all_passed: true`):
- `arithmetic_and_factoring_ok: true` — exact `u256`/`u512` arithmetic, deterministic Miller-Rabin Carmichael rejection, Pollard-Rho factorization, and squarefree verification.
- `am_gm_primorial_bound_ok: true` — exact `u512` verification of $\sum_{i=1}^{58} 1/p_i < 2 < \sum_{i=1}^{59} 1/p_i$ (primorial `277#`).
- `relaxed_target_regimeA_ok: true` and `relaxed_target_regimeB_ok: true` — exact rediscovery of planted relaxed-target solutions in Regimes A and B.
- `relaxed_target_regimeC_ok: true` — exact 1-prime, 2-prime, and $(1+1)$-split completion positive controls.
- `barbeau_semiprime_identity_ok: true` — verification of an exact 57-term Barbeau-style squarefree semiprime Egyptian fraction identity ($\sum 1/n_i = 1$).
- `q2_duality_pipeline_ok: true` — live Stage-1/2/3 $q^2$-duality pipeline verification.

### 3.2 Regime A1 — Exact Exhaustive Prime-Subset Exclusion ($N = 43$, $p_{43} = 191$)

**Theorem Proven Computationally (Unconditional on Dual Set):**
*No solution $(P, Q)$ to Erdős Problem #307 has $P \subseteq \{p_1, \dots, p_{43}\}$ OR $Q \subseteq \{p_1, \dots, p_{43}\}$ (where $p_{43} = 191$), with **no upper bound** on the dual prime set.*

| Metric | Direct Cross-Check ($N = 26$, $p_{26}=101$) | Full Exhaustive Run ($N = 43$, $p_{43}=191$) |
| :--- | ---: | ---: |
| Uses AM-GM Primorial Pruning | `false` | `true` ($\log_2(\prod_{p \le 277} p) = 375.188770$) |
| Total Subsets $2^N$ | $67{,}108{,}864$ | $8{,}796{,}093{,}022{,}208$ |
| Subsets Covered ($|X| \ge 2$) | $67{,}108{,}837$ | $8{,}796{,}093{,}022{,}164$ |
| Pruned by Exact AM-GM ($D_X^2 S(X) < \prod_{p \le 277} p$) | — | $8{,}790{,}870{,}106{,}353$ |
| Leaves Surviving AM-GM | — | $5{,}222{,}915{,}855$ |
| Passed Global Bound | — | $1{,}503{,}367{,}206$ |
| Passed Stage-1 ($q^2$-Duality + $U(23, R)$) | $0$ | $97{,}540{,}552$ |
| Passed Stage-2 ($q^2$-Duality + $U(1009, R)$) | $0$ | $0$ |
| Exact Solutions Found | **0** | **0** |
| Elapsed Time (12 threads) | `0.083974s` | `39.554034s` |

### 3.3 Regime A2 — Complete Squarefree & 2-Cycle Telemetry ($N = 17$, $p_{17} = 59$)

All `131,054` subsets $X \subseteq \{p_1, \dots, p_{17}\}$ with $|X| \ge 2$ were completely factored in `0.147438s`:
- **Squarefree $A(X)$ count:** `103,334` / `131,054` (`78.8484%`, consistent with the prime-set Euler product heuristic).
- **Exact 2-cycles found:** `0`.
- **Maximum reciprocal product $S(X) \cdot S(\mathrm{primeFactors}(A(X)))$:** `0.682836761537` (i.e., `abs_error = 3.171632384630551e-01`), achieved by:
  - $P = \{3, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 47, 53, 59\}$
  - $Q = T(P) = \{2, 5, 1093, 398554882540363\}$ ($A(P) = D_Q = 4356204866166167590$).

### 3.4 Regime B — Exhaustive Small-$|Q|$ Sweeps ($|Q| \in \{2, 3, 4, 5, 6, 7, 8\}$)

Using the exact upper-bound reciprocal pruning inequality $U_{\mathrm{excl}}(Q, B(Q))$ across prime tuples:

| $|Q| = k$ | Prime Bound | Primes $\le$ Bound | Total Tuples in Box | Surviving $U$-Bound | Passed $q^2$-Duality | Solutions | Elapsed |
| :---: | ---: | ---: | ---: | ---: | ---: | :---: | ---: |
| 2 | $100{,}000$ | $9{,}592$ | $4.5998436000 \times 10^{7}$ | 0 | 0 | **0** | `0.000071s` |
| 3 | $100{,}000$ | $9{,}592$ | $1.4704166708 \times 10^{11}$ | 0 | 0 | **0** | `0.000029s` |
| 4 | $100{,}000$ | $9{,}592$ | $3.5249563641 \times 10^{14}$ | 0 | 0 | **0** | `0.000028s` |
| 5 | $10{,}000$ | $1{,}229$ | $2.3176087681 \times 10^{13}$ | 0 | 0 | **0** | `0.000009s` |
| 6 | $5{,}000$ | $669$ | $1.2174744941 \times 10^{14}$ | 0 | 0 | **0** | `0.000003s` |
| 7 | $2{,}000$ | $303$ | $4.3386107405 \times 10^{13}$ | 0 | 0 | **0** | `0.000002s` |
| 8 | $1{,}000$ | $168$ | $1.3288305520 \times 10^{13}$ | 0 | 0 | **0** | `0.000002s` |

*(Note: Analytic bootstrap bounds in `research/THEORY_REPORT.md` independently prove $|Q|=2 \implies |P| \ge 1412, D_P > 10^{5040.07}$ and $|Q|=3 \implies |P| \ge 68, D_P > 10^{139.63}$.)*

### 3.5 Regime C — MITM mod $M^2$ & Saddle-Point Exact Completions

Executed in `0.109966s`:
- **MITM cores tested:** `28` (including the top-3 balanced splits of $\{2, \dots, 29\}$ across pools up to $p_{100} = 541$), covering `30,064,771,072` MITM subsets and yielding `521` exact $q^2$-congruence hits.
- **Saddle-point balanced pairs tested:** `50,000` (58–64 prime balanced pairs checked with exact `u256`/`u512` 1-prime and $(1+1)$-split completions) + `207,977` direct $(P, Q_0)$ pairs.
- **Exact completions found:** `0` (`one_prime_completions_found: 0`, `two_prime_completions_found: 0`, `one_plus_one_completions_found: 0`).
- **Closest disjoint prime-set analytic near-miss:** `abs_error = 1.058266332286816e-10`, achieved by:
  - $|P| = 23$: `[2, 5, 13, 17, 29, 41, 43, 47, 61, 67, 89, 97, 107, 131, 139, 199, 227, 241, 257, 263, 269, 271, 293]`
  - $|Q| = 37$: `[3, 7, 11, 19, 23, 31, 37, 53, 59, 71, 73, 79, 83, 101, 103, 109, 113, 127, 137, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 211, 223, 229, 233, 239, 251, 14107]`
  - Note: $A(P) \neq D_Q$ (pure analytic proximity, not a duality hit).

---

## 4. Engine 2: Congruence-Directed CRT & Heuristic Hunter (`search_cpp/crt_hunter.cpp`)

Telemetry source: `research/crt_hunter_results.json` (12 threads, `self_test_passed: true`, `exact_solution_found: false`).

### 4.1 Positive Controls (`--self-test`)

All **4 / 4** positive controls passed:
1. **Arbitrary-precision `BigUInt` arithmetic:** 2,000 randomized 128-bit `divmod` cross-checks plus 200-bit `divmod` and `isqrt` exact identities.
2. **Deterministic 64-bit Miller-Rabin & Pollard-Rho:** Carmichael numbers (`561, 1105, 1729, 2465, 2821, 6601, 341550071728321`) rejected; 64-bit primes accepted; semiprime $1000000007 \times 1000000009$ factored cleanly.
3. **$q^2$-Duality CRT Congruence Forcing:** Forced $Q_0 = \{3, 5, 7, 11\}$ ($M^2 = 1{,}334{,}025$) via MITM, verifying all `5` exact hits satisfy $q \mid A(P)$, $q^2 \nmid A(P)$, and $A(P) \equiv q D_P \pmod{q^2}$ in exact `BigUInt`.
4. **Relaxed-Target Exact Rediscovery & Duality Map $T(P)$:** Exact recovery of 1 dropped prime (`11`) and 2 dropped primes (`7, 11`) from $P = \{2, 3, 5, 7, 11\}$, $Q = \{13, 17, 19, 23\}$ at their exact product target; exact Cramer-rule verification of $(1+1)$-split completion; exact squarefree check $T(\{2, 3, 7, 11\}) = \{17, 29\}$ and non-squarefree detection on $\{3, 5\}$ ($2^3 \mid 8$).

### 4.2 Attack 1 — Multi-Core $q^2$-Duality CRT Meet-in-the-Middle Engine

Using an iterative-doubling Left table indexed in $2^{20}$ hash buckets and parallel streaming Right probes, Attack 1 explored **22 diverse cores** across true-scale saddle-point balanced splits (`1S`, with $D_P$ reaching 291–350 bits, well above the 188-bit AM-GM floor!), dense odd cores (`1A`, `1B`), compact $2 \in Q_0$ cores (`1C`), alternating splits (`1D`), and symmetric-direction $D_{P_0}^2$ cores (`1E`):

- **Total virtual prime subsets searched:** **`5,910,974,510,923,776`** ($5.911 \times 10^{15}$) in **`8.49s`** (~$6.96 \times 10^{14}$ virtual subsets/sec on 12 cores).
- **Exact $q^2$-duality congruence hits:** **`1,196,345`** (every hit satisfies $A(P) \equiv q D_P \pmod{q^2}$ for all $q \in Q_0$).
- **Hits inside exact analytic window:** **`1,065,432`** (`89.06%`).
- **Fully resolved non-solutions:** **`1,065,050`** (`99.964%`), resolved by exact `BigUInt` $q^2$-duality trial division up to $L = 100{,}000$, exact 1-prime and 2-prime cofactor resolution, exact AM-GM cofactor lower bound ($U^2 \ge 4 C_1$), exact upper bound ($100{,}000 U \le k_{\max} C_1$), and bounded Pollard-Rho.
- **Unresolved large cofactors:** **`382`** (`0.036%`, concentrated in 578–909 bit `1A`/`1C` hits where $C_1$ has 140–250 digits, zero prime factors $\le 100{,}000$, is neither prime nor semiprime, and sits within $k_{\max}/100{,}000 \lesssim 4\times 10^{-4}$ of $1/S(P)$). All 8 true-scale saddle-point `1S` configs had **`0` unresolved cofactors** (`172,056 / 172,056` resolved!).

| Config | Dir | $M$ | $M^2$ Boost | Virtual Subsets | $q^2$ Hits | Window Hits | Resolved | Unres | Max $D_P$ Bits | Time |
| :--- | :---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| `1S_SADDLE_split1_Q3_5_11_17_23_29` | fwd | 1,870,935 | 3,500,397,774,225 | 281,474,976,710,656 | 77 | 77 | 77 | 0 | 291 | 0.22s |
| `1S_SADDLE_split2_Q3_5_7_19_29` | fwd | 57,855 | 3,347,201,025 | 140,737,488,355,328 | 41,960 | 41,821 | 41,821 | 0 | 332 | 0.16s |
| `1S_SADDLE_split3_Q3_5_11_13_17` | fwd | 36,465 | 1,329,696,225 | 140,737,488,355,328 | 105,995 | 105,714 | 105,714 | 0 | 336 | 0.20s |
| `1S_SADDLE_split1_31_M2_3e15` | fwd | 57,998,985 | 3,363,882,261,030,225 | 562,949,953,421,312 | 0 | 0 | 0 | 0 | 0 | 0.35s |
| `1S_SADDLE_split2_31_M2_3e12` | fwd | 1,793,505 | 3,216,660,185,025 | 281,474,976,710,656 | 78 | 78 | 78 | 0 | 305 | 0.20s |
| `1S_SADDLE_split3_31_M2_1e12` | fwd | 1,130,415 | 1,277,838,072,225 | 281,474,976,710,656 | 221 | 220 | 220 | 0 | 302 | 0.20s |
| `1S_SADDLE_Q2_bal_Q2_7_13_19_31` | fwd | 107,198 | 11,491,411,204 | 140,737,488,355,328 | 12,066 | 11,926 | 11,926 | 0 | 350 | 0.14s |
| `1S_SADDLE_SYM_P2_7_13_19_31` | sym | 107,198 | 11,491,411,204 | 140,737,488,355,328 | 12,220 | 12,220 | 12,220 | 0 | 306 | 0.13s |
| `1A_P2_Q3_5_7_11_13` | fwd | 15,015 | 225,450,225 | 140,737,488,355,328 | 623,692 | 584,221 | 584,213 | 8 | 588 | 1.12s |
| `1A_P2_Q3_5_7_11_13_17` | fwd | 255,255 | 65,155,115,025 | 281,474,976,710,656 | 4,378 | 3,712 | 3,708 | 4 | 715 | 0.23s |
| `1A_P2_Q3_5_7_11_13_17_19` | fwd | 4,849,845 | 23,520,996,524,025 | 562,949,953,421,312 | 21 | 11 | 11 | 0 | 696 | 0.36s |
| `1A_P2_Q3_5_7_11_13_17_shift1` | fwd | 255,255 | 65,155,115,025 | 281,474,976,710,656 | 4,323 | 3,310 | 3,308 | 2 | 909 | 0.25s |
| `1B_P23_Q5_7_11_13_17` | fwd | 85,085 | 7,239,457,225 | 140,737,488,355,328 | 19,885 | 19,615 | 19,615 | 0 | 249 | 0.14s |
| `1B_P23_Q5_7_11_13_17_19` | fwd | 1,616,615 | 2,613,444,058,225 | 281,474,976,710,656 | 112 | 110 | 110 | 0 | 218 | 0.21s |
| `1B_P23_Q5_7_11_13_17_19_23` | fwd | 37,182,145 | 1,382,511,906,801,025 | 562,949,953,421,312 | 0 | 0 | 0 | 0 | 0 | 0.36s |
| `1C_P35_Q2_7_11_13_17` | fwd | 34,034 | 1,158,313,156 | 140,737,488,355,328 | 121,368 | 109,961 | 109,956 | 5 | 578 | 0.35s |
| `1C_P35_Q2_7_11_13_17_19` | fwd | 646,646 | 418,151,049,316 | 281,474,976,710,656 | 661 | 525 | 525 | 0 | 673 | 0.20s |
| `1C_P37_Q2_5_11_13_17` | fwd | 24,310 | 590,976,100 | 140,737,488,355,328 | 237,553 | 160,206 | 159,843 | 363 | 890 | 2.80s |
| `1D_P25_Q3_7_11_13_17_19` | fwd | 969,969 | 940,839,860,961 | 281,474,976,710,656 | 310 | 306 | 306 | 0 | 305 | 0.23s |
| `1D_P27_Q3_5_11_13_17_19` | fwd | 692,835 | 480,020,337,225 | 281,474,976,710,656 | 601 | 575 | 575 | 0 | 357 | 0.22s |
| `1E_SYM_P2_3_5_7_11_13_17` | sym | 510,510 | 260,620,460,100 | 281,474,976,710,656 | 1,054 | 1,054 | 1,054 | 0 | 241 | 0.21s |
| `1E_SYM_Q3_P2_5_7_11_13_17` | sym | 170,170 | 28,957,828,900 | 281,474,976,710,656 | 9,770 | 9,770 | 9,770 | 0 | 241 | 0.22s |
| **Total (22 configs)** | — | — | — | **5,910,974,510,923,776** | **1,196,345** | **1,065,432** | **1,065,050** | **382** | **909** | **8.49s** |

**Notable Verified Congruence Hit Highlights:**
- `1C_P37_Q2_5_11_13_17`: $|P|=96$, $Q_{\mathrm{ext}}=\{2, 5, 11, 13, 17\}$ (all 5 primes satisfy $A(P) \equiv q D_P \pmod{q^2}$, $M^2 = 590{,}976{,}100$), $|S(P) S(Q_{\mathrm{ext}}) - 1| = 4.743050 \times 10^{-7}$, 227-digit cofactor $C_1$.
- `1C_P35_Q2_7_11_13_17`: $|P|=68$, $Q_{\mathrm{ext}}=\{2, 7, 11, 13, 17\}$ ($M^2 = 1{,}158{,}313{,}156$), $|S(P) S(Q_{\mathrm{ext}}) - 1| = 7.969120 \times 10^{-7}$, 142-digit cofactor $C_1$.

### 4.3 Attack 2 — Dual-Side Congruence + Cancellation Annealing with Exact Tail Repair

Executed in **`3.71s`** across 48 parallel restarts seeded from both true-scale saddle-point splits ($|P|+|Q| \ge 59$) and Attack 1 congruence hits:
- **Exact `BigUInt` states evaluated:** **`1,326,464`**.
- **Exact $O(1)$ tail repairs tested (1-prime, 2-prime, and $(1+1)$-split):** **`5,649`**.
- **Maximum simultaneous $q^2$-duality congruences satisfied:** **`7`** (`max_q2_matches_total: 7`).
- **Best analytic error:** **`3.386997e-07`** ($|P|=92, |Q|=13$, `q2=(0,1)`), plus true-scale balanced $|P|=33, |Q|=30$ with `abs_err = 7.128063e-07` and `restart_12` ($|P|=96, |Q|=5$, `q2=(0,5)`) with `abs_err = 4.743050e-07`.
- **Best dual prime-cancellation ratio $\log(\gcd(A(P), D_Q)\gcd(B(Q), D_P))/\log(D_P D_Q)$:** **`0.0951`** ($|P|=37, |Q|=38$, `abs_err = 6.104306e-02`, `q2=(1,1)`).
- **Exact solutions found:** **0**.

### 4.4 Attack 3 — Iterated Duality Map $T(P) = \mathrm{primeFactors}(A(P))$ & Repairable Near-Cycles

Executed in **`0.86s`**:
- **Seeds explored:** **`67,128`**.
- **Duality steps evaluated:** **`234,057`**, of which **`147,539`** (`63.04%`) produced squarefree $A(P)$.
- **Exact near-cycle tail repairs tested (1-prime, 2-prime, 1-drop, and $(1+1)$-split):** **`640,032`**.
- **Best double-squarefree near-2-cycles discovered** (both $A(P)$ and $B(T(P))$ squarefree):

| $P$ | $Q = T(P)$ | $T^2(P) = T(Q)$ | Overlap $|P \cap T^2(P)|$ | Jaccard | $|S(P)S(Q)-1|$ |
| :--- | :--- | :--- | :---: | :---: | :---: |
| `[2, 3, 5, 61, 71]` | `[67, 2063]` | `[2, 3, 5, 71]` | **4** | **0.8000** | `0.9836` |
| `[2, 3, 5, 7, 29, 31, 43]` | `[197, 52177]` | `[2, 3, 7, 29, 43]` | **5** | **0.7143** | `0.9935` |
| `[2, 7, 13, 43, 113]` | `[17, 39113]` | `[2, 5, 7, 13, 43]` | **4** | **0.6667** | `0.9558` |
| `[3, 5, 7, 31]` | `[2, 1153]` | `[3, 5, 7, 11]` | **3** | **0.6000** | `0.6452` |
| `[2, 5, 67, 127]` | `[3, 13, 19, 83]` | `[2, 5, 23, 127]` | **3** | **0.6000** | `0.6567` |

- **Exact 2-cycles / solutions found:** **0**.

---

## 5. Reconciliation with Analytic Heuristic Density

The negative computational outcome is **fully consistent** with the local-corrected saddle-point analysis in `research/THEORY_REPORT.md`:
- There are **zero local congruence obstructions modulo any integer $M$**, and the heuristic expected count of solutions diverges logarithmically, $E(x) \sim C_{307} \ln x \to \infty$.
- However, the leading constant is tiny: $C_{307} \approx 10^{-87.97}$, concentrated at balanced prime sets near the saddle point $t = S(P) \to 1^+$ with $\mathbb{E}|P| \approx \mathbb{E}|Q| \approx 31.4$ and $\mathbb{E}\log_{10} D_P \approx 63.2$.
- Even boosting hit probability by $M^2 \sim 10^{12}\text{--}10^{15}$ and scanning $5.911 \times 10^{15}$ virtual prime subsets covers an effective search volume of order $\sim 10^{16}\text{--}10^{20}$ — still many orders of magnitude below the heuristic threshold $C_{307}^{-1} \sim 10^{88}$ required for an expected first solution. Thus Erdős Problem #307 remains genuinely **OPEN**.

---

## 6. Reproducibility

Both C++20 engines have zero external dependencies and build cleanly under `search_cpp/Makefile`:

```bash
cd search_cpp
make all
./exact_search --self-test
./crt_hunter --self-test

# Reproduce full JSON telemetry:
./exact_search --output ../research/exact_search_results.json
./crt_hunter --scale-delta 3 --attack2-iters 50000 --attack3-seeds 250000 \
  --output ../research/crt_hunter_results.json
```
