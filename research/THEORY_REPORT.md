# Algebraic & Analytic Number Theory Report: Erdős Problem #307

**Problem (Barbeau 1976; Erdős–Graham 1980):** Do there exist two finite sets of primes $P$ and $Q$ such that
$$S(P)\cdot S(Q)  \quad = \quad  \left(\sum_{p\in P}\frac{1}{p}\right)\left(\sum_{q\in Q}\frac{1}{q}\right)  \quad = \quad  1?$$

**Status:** Open. All theorems and quantitative bounds below are proved rigorously and computationally verified via exact `fractions.Fraction` and arbitrary-precision integer assertions in `research/theory_307.py` (exit code `0`).

---

## Executive Summary of Key Theoretical Findings

1. **Fundamental Duality & Universal $q^2$-Duality:** Writing $D_P = \prod_{p\in P} p$, $A(P) = D_P S(P)$, $D_Q = \prod_{q\in Q} q$, $B(Q) = D_Q S(Q)$, we have $\gcd(A(P), D_P) = \gcd(B(Q), D_Q) = 1$ unconditionally, so
   $$S(P)S(Q) = 1  \quad \Longleftrightarrow \quad  A(P) = D_Q  \quad \text{ and } \quad  B(Q) = D_P.$$
   This automatically forces $P \cap Q = \emptyset$, $A(P)$ and $B(Q)$ squarefree, $S(P) \notin \mathbb{Z}_{>0}$, and (WLOG) $S(P) > 1 > S(Q) = 1/S(P)$. Moreover, for **every** $q \in Q$:
   $$A(P) \equiv q D_P \pmod{q^2}  \quad \Longleftrightarrow \quad  S(P) \equiv q \pmod{q^2} \text{ in } \mathbb{Z}_q,$$
   and symmetrically $B(Q) \equiv p D_Q \pmod{p^2}$ for every $p \in P$. This upgrades CRT divisibility searches from modulus $M = D_{Q_0}$ to $M^2 = D_{Q_0}^2$.

2. **Exact AM-GM Global Size Bounds (188-Bit Minimum):** Disjointness plus $S(P)S(Q)=1$ with $S(P)\neq 1$ forces $S(P\cup Q) = S(P) + S(Q) > 2$. Since $\sum_{i=1}^{58} 1/p_i = 1.998740\ldots < 2 < 2.002350\ldots = \sum_{i=1}^{59} 1/p_i$ ($p_{59}=277$), **every** solution $(P, Q)$ satisfies:
   - $|P| + |Q| \ge 59$ and $\max(P \cup Q) \ge 277$,
   - $D_P D_Q \ge \prod_{p \le 277} p > 8.771\times 10^{112}$ ($376$ bits),
   - **Both** $D_P > 2.890\times 10^{56}$ ($\ge 188$ bits) **and** $D_Q > 2.961\times 10^{56}$ ($\ge 188$ bits).
   In particular, **no solution can fit in 64-bit or 128-bit (`__int128`) integers**; any search capable of witnessing a true solution must use $\ge 256$-bit / BigInt arithmetic.

3. **Sharp Small-Cardinality Impossibility & Bootstrap Cutoffs:**
   - $|Q| = 1$ is impossible; with WLOG $S(P) > 1$, $|P| \ge 4$ (the unique 3-prime set with $S(P) > 1$ is $\{2,3,5\}$, giving $A = 31$ prime $\Rightarrow |Q| = 1$, impossible).
   - $|P| = 4$ forces the single infinite family $P = \{2, 3, 5, p\}$ with $|Q| \ge 56$ (even), $\max(Q) \ge 277$, $D_Q > 10^{111.46}$, $p > 10^{109.97}$, and $30 D_Q - 31 B(Q) = 900$.
   - $|Q| = 2$ bootstraps unconditionally to $|P| \ge 1412$ (even), $\max(P) \ge 11789$, $D_P > 10^{5040.07}$, and $q_2 > 10^{5040.07}$.
   - $|Q| = 3$ forces $2 \notin P$ by parity and bootstraps across all four subcases to $|P| \ge 68$ (even), $\max(P) \ge 349$, and $D_P > 10^{139.63}$.
   - $2 \notin P \cup Q$ forces $|P|, |Q|$ both odd, $|P| + |Q| \ge 1412$, $\max(P \cup Q) \ge 11789$, and $D_P D_Q > 10^{5040.07}$.

4. **Zero Local / Congruence Obstructions (Universal Local Satisfiability):** While exact 2-adic, mod-4, mod-8, mod-3, mod-9, and mod-$r^2$ identities strongly constrain $(P, Q)$, we **prove** via Dirichlet's theorem on primes in arithmetic progressions that for **every** modulus $M \ge 1$ and **every** disjoint 3-way split of $\operatorname{supp}(M)$, there exist finite disjoint prime sets $(P, Q)$ satisfying $A(P) \equiv D_Q \pmod M$ and $B(Q) \equiv D_P \pmod M$ with exact squarefree prime-power valuations. This is constructively witnessed in `research/theory_307.py` for all $27/27$ splits mod $1800 = 2^3\cdot 3^2\cdot 5^2$, all $27/27$ splits mod $1176 = 2^3\cdot 3\cdot 7^2$, and all $81/81$ splits mod $1260 = 2^2\cdot 3^2\cdot 5\cdot 7$. **No purely congruence or $p$-adic argument can disprove Erdős #307.**

5. **Exact Local-Corrected Saddle-Point Heuristic ($E(x) \sim C_{307}\ln x \to \infty$):** Computing the local singular series $\delta_r = (r+1)/(r+2)$ at every prime $r$ cancels the naive weight $(1 + 2/r)$ to exactly $(1 + 2/r)\cdot\frac{r+1}{r+2} = 1 + \frac{1}{r}$, reconciling the symmetric joint model with the single-sided $P$-enumeration model. Both predict:
   $$E(x) \sim C_{307} \ln x  \quad \longrightarrow \quad  \infty \quad (x \to \infty), \qquad C_{307} \approx 10^{-87.97}.$$
   The heuristic predicts **infinitely many solutions asymptotically**, yet explains why #307 remains open after 50 years: the first unstructured solution is predicted around $\ln x \sim 10^{88.0}$, while the densest finite search regime lies at balanced splits $t = S(P) \to 1^+$, $|P| \approx |Q| \approx 30\text{--}33$, $D_P, D_Q \approx 10^{58}\text{--}10^{65}$, where balanced partitions of $\{2,\dots,29\}$ outperform unbalanced partitions like $\{2,3,5\}$ vs $\{7,\dots,29\}$ by $> 10^{13}\times$.

---

## 1. Fundamental Duality & Universal $q^2$-Duality

Let $P, Q$ be finite nonempty sets of primes. Define:
$$D_P = \prod_{p\in P} p, \qquad A(P) = \sum_{p\in P} \frac{D_P}{p} = D_P S(P), \qquad D_Q = \prod_{q\in Q} q, \qquad B(Q) = \sum_{q\in Q} \frac{D_Q}{q} = D_Q S(Q).$$

### Theorem 1.1 (Coprimality & Non-Integrality)
For every finite nonempty set of primes $P$, $\gcd(A(P), D_P) = 1$. Consequently, $S(P) = A(P)/D_P$ is in lowest terms and $S(P) \notin \mathbb{Z}_{>0}$ (in particular $S(P) \neq 1$).

*Proof.* For any $p_0 \in P$, every summand $D_P/p$ with $p \neq p_0$ is divisible by $p_0$, while $D_P/p_0 = \prod_{p\in P\setminus\{p_0\}} p$ is a product of primes distinct from $p_0$, hence not divisible by $p_0$. Thus $A(P) \equiv D_P/p_0 \not\equiv 0 \pmod{p_0}$. Since $D_P$ is the product of primes in $P$, $\gcd(A(P), D_P) = 1$. If $S(P) = m \in \mathbb{Z}_{>0}$, then $D_P \mid A(P)$, forcing $D_P = 1$ ($P = \emptyset$), contradiction. $\square$

### Theorem 1.2 (Fundamental Duality)
$$S(P)\cdot S(Q) = 1  \quad \Longleftrightarrow \quad  A(P)B(Q) = D_P D_Q  \quad \Longleftrightarrow \quad  \big(A(P) = D_Q  \quad \wedge \quad  B(Q) = D_P\big).$$
Every solution $(P, Q)$ automatically satisfies:
1. $P \cap Q = \emptyset$ (any $p \in P \cap Q$ divides $D_P$ and $D_Q = A(P)$, contradicting $\gcd(A(P), D_P)=1$).
2. $A(P)$ and $B(Q)$ are squarefree (being equal to $D_Q$ and $D_P$).
3. $S(P) \neq 1$, so WLOG $S(P) > 1 > S(Q) = 1/S(P)$, equivalently $A(P) > D_P$, $B(Q) < D_Q$, and $D_Q > D_P$.

*Proof.* If $A(P)B(Q) = D_P D_Q$, then $\gcd(A(P), D_P)=1 \Rightarrow A(P) \mid D_Q$, and $\gcd(D_Q, B(Q))=1 \Rightarrow D_Q \mid A(P)$. Positivity forces $A(P) = D_Q$, and cancellation gives $B(Q) = D_P$. The converse is immediate. $\square$

### Theorem 1.3 (Universal $q^2$-Duality)
If $(P, Q)$ solves Erdős #307, then for **every** $q \in Q$:
$$A(P) - q D_P = -q^2 B(Q\setminus\{q\}) \equiv 0 \pmod{q^2},$$
equivalently $S(P) \equiv q \pmod{q^2}$ in $\mathbb{Z}_q$ (i.e., $\sum_{p\in P} p^{-1} \equiv q \pmod{q^2}$). Symmetrically, for every $p \in P$, $B(Q) \equiv p D_Q \pmod{p^2}$ and $S(Q) \equiv p \pmod{p^2}$.

*Proof.* Write $Q' = Q\setminus\{q\}$. Then $D_Q = q D_{Q'}$ and $B(Q) = D_{Q'} + q B(Q')$. By Fundamental Duality, $D_{Q'} = B(Q) - q B(Q') = D_P - q B(Q')$. Multiplying by $q$ yields $A(P) = D_Q = q D_{Q'} = q D_P - q^2 B(Q')$. Dividing by the $q$-adic unit $D_P$ gives $S(P) \equiv q \pmod{q^2}$. $\square$

*Algorithmic significance:* Any prime $q \mid A(P)$ immediately passes an $O(1)$ congruence filter $(A(P)/q) \equiv D_P \pmod q$ (which simultaneously rejects $q^2 \mid A(P)$ and prunes a $(1-1/q)$-fraction of trial-division hits). For CRT meet-in-the-middle targeting a small-prime core $Q_0 \subset Q$, the unique modular target modulo $M^2 = \prod_{q\in Q_0} q^2$ accelerates hit rates by $M^2$ rather than $M$.

---

## 2. Exact AM-GM Global Lower Bounds

### Theorem 2.1 (Universal Cardinality, Prime, and Bit-Width Lower Bounds)
Every solution $(P, Q)$ to Erdős #307 (WLOG $S(P) > 1 > S(Q)$) satisfies:
$$|P| + |Q| \ge 59, \qquad \max(P \cup Q) \ge 277, \qquad D_P D_Q \ge \prod_{p \le 277} p > 8.771 \times 10^{112} \quad \text{ ($376$ bits)},$$
and individually:
$$D_P > 2.890 \times 10^{56} \quad \text{ ($188$ bits, $\log_{10} D_P \ge 56.4609$)}, \qquad D_Q > 2.961 \times 10^{56} \quad \text{ ($188$ bits, $\log_{10} D_Q \ge 56.4715$)}.$$

*Proof.* Since $P \cap Q = \emptyset$, $S(P)S(Q) = 1$, and $t := S(P) > 1$:
$$S(P \cup Q) = S(P) + S(Q) = t + \frac{1}{t} = 2 + \frac{(t-1)^2}{t} > 2.$$
Exact `Fraction` summation over the prime sequence yields:
$$\sum_{i=1}^{58} \frac{1}{p_i} = 1.998740043147\ldots < 2 < 2.002350151450\ldots = \sum_{i=1}^{59} \frac{1}{p_i} \qquad (p_{58} = 271, \quad  p_{59} = 277).$$
Since $1/p$ is strictly decreasing, any set $U = P\cup Q$ with $S(U) > 2$ satisfies $|U| \ge 59$, $\max(U) \ge 277$, and $D_P D_Q = D_U \ge \prod_{p \le 277} p$.
For the individual bounds, $D_Q = \sqrt{t \cdot D_P D_Q} > \sqrt{\prod_{p \le 277} p} > 2.961\times 10^{56}$, while $D_P = \sqrt{D_P D_Q / t}$ is bounded by a 3-case split:
1. $1 < t \le \frac{21}{20} = 1.05$: $D_P \ge \sqrt{\prod_{p \le 277} p \cdot \frac{20}{21}} > 2.890\times 10^{56}$.
2. $\frac{21}{20} < t \le 2$: $t + \frac{1}{t} > \frac{21}{20} + \frac{20}{21} = 2.00238095\ldots > \sum_{i=1}^{59} 1/p_i$, so $D_P D_Q \ge \prod_{p \le 281} p > 2.464\times 10^{115}$ and $D_P > \sqrt{\prod_{p \le 281} p / 2} > 3.510\times 10^{57}$.
3. $t > 2$: $S(P) > 2$ already implies $D_P \ge \prod_{p \le 277} p > 8.771\times 10^{112}$. $\square$

---

## 3. Exact 2-adic, Mod-4, Mod-8, and $p$-adic Characterization

For any set $X$ of odd primes, let $n_k(X) = |\{p \in X : p \equiv k \pmod 4\}|$ ($k \in \{1, 3\}$) and $m_k(X) = |\{p \in X : p \equiv k \pmod 8\}|$ ($k \in \{1,3,5,7\}$). For any 3-free set $X$, let $c_k(X) = |\{p \in X : p \equiv k \pmod 3\}|$ ($k \in \{1, 2\}$).

### Theorem 3.1 (Exact Mod-4 and Mod-8 Identities)
1. For every odd prime $p$, $p^{-1} \equiv p \pmod 8$, hence for any set $X$ of odd primes:
   $$D_X \equiv (-1)^{n_3(X)} \pmod 4, \qquad A(X) \equiv D_X\cdot\big(m_1(X) + 3 m_3(X) + 5 m_5(X) + 7 m_7(X)\big) \pmod 8.$$
2. Modulo $4$, the parity of $|X|$ splits cleanly:
   - If $|X|$ is **odd**: $A(X) \equiv |X| \pmod 4$ (independent of $n_3(X)$!).
   - If $|X|$ is **even**: $A(X) \equiv |X| + 2 n_3(X) \pmod 4$.
3. For $P = \{2\} \cup P'$ with $P'$ consisting of odd primes:
   $$A(P) \equiv (-1)^{n_1(P')} \pmod 4, \qquad A(P) \equiv D_{P'}\big(1 + 2(n_1(P') - n_3(P'))\big) \pmod 8.$$

*Proof.* Modulo 4, $A(X) \equiv (-1)^{n_3}(n_1 - n_3) = (-1)^{n_3}(|X| - 2n_3) \pmod 4$. When $|X|$ is odd: if $n_3$ is even, $(-1)^{n_3}(|X| - 2n_3) \equiv |X|$; if $n_3$ is odd, $- (|X| + 2) \equiv |X| \pmod 4$. When $|X|$ is even: $(-1)^{n_3}(|X| - 2n_3) \equiv |X| + 2n_3 \pmod 4$. For $P = \{2\}\cup P'$, $A(P) = D_{P'} + 2 A(P') \equiv (-1)^{n_3(P')} + 2|P'| \equiv (-1)^{n_3(P') + |P'|} = (-1)^{n_1(P')} \pmod 4$, and $2 A(P') \equiv 2 D_{P'}(n_1(P') - n_3(P')) \pmod 8$. $\square$

### Corollary 3.2 (Three-Case 2-adic Classification of Solutions)
Every solution $(P, Q)$ falls into exactly one of three disjoint regimes:

| Regime | Parity of $(|P|, |Q|)$ | Exact Mod-4 Obstruction | Exact Global Lower Bound |
| :--- | :--- | :--- | :--- |
| **Case I:** $2 \in P, \quad  2 \notin Q$ | $|Q|$ **even** | $n_1(Q) - n_3(Q) \equiv 2 \pmod 4$ (i.e. $n_3(Q) \equiv |Q|/2 + 1 \pmod 2$), and $n_1(P\setminus\{2\}) \equiv n_3(Q) \pmod 2$ | $|P| \ge 4, \quad  |P|+|Q| \ge 59, \quad  D_P > 2.89\times 10^{56}$ |
| **Case II:** $2 \in Q, \quad  2 \notin P$ | $|P|$ **even** | $n_1(P) - n_3(P) \equiv 2 \pmod 4$ (i.e. $n_3(P) \equiv |P|/2 + 1 \pmod 2$), and $n_1(Q\setminus\{2\}) \equiv n_3(P) \pmod 2$ | $|P| \ge 10$ (even; first 8 odd primes sum to $0.998956 < 1$), $|P|+|Q| \ge 59$ |
| **Case III:** $2 \notin P \cup Q$ | $|P|, |Q|$ **both odd** | $n_3(Q) \equiv (|P|-1)/2 \pmod 2$ and $n_3(P) \equiv (|Q|-1)/2 \pmod 2$ | $|P|+|Q| \ge 1412, \quad  \max(P\cup Q) \ge 11789, \quad  D_P D_Q > 10^{5040.07}$ |

*Note on Case I/II mod 8:* In Case I ($2\in P$), writing $S_8(Q) = m_1(Q) + 3 m_3(Q) + 5 m_5(Q) + 7 m_7(Q)$, $B(Q) = 2 D_{P'} \pmod 8$ forces $S_8(Q) \equiv 2(-1)^{n_3(Q) + n_3(P')} \pmod 8$ and $D_Q \equiv D_{P'}(1 + 2(n_1(P') - n_3(P'))) \pmod 8$.

### Proposition 3.3 (Mod-3, Mod-9, Mod-5/25, Mod-7/49, and Mod-12 Constraints)
- If $3 \in P$ ($3 \notin Q$): $S(Q) \equiv 3 \pmod 9$, which forces $c_1(Q) \equiv c_2(Q) \pmod 3$ and $\sum_{q\in Q} q^{-1} \equiv 3 \pmod 9$.
- If $3 \notin P \cup Q$: $c_1(P) \not\equiv c_2(P) \pmod 3$, $c_1(Q) \not\equiv c_2(Q) \pmod 3$, and $c_1(P) - c_2(P) \equiv c_1(Q) - c_2(Q) \equiv (-1)^{c_2(P)+c_2(Q)} \pmod 3$.
- For $r = 5$ or $r = 7$ (and every prime $r$): $r \in Q \Rightarrow S(P) \equiv r \pmod{r^2}$ ($5 \pmod{25}$, $7 \pmod{49}$); $r \in P \Rightarrow S(Q) \equiv r \pmod{r^2}$.
- Modulo $12 = 4 \cdot 3$: the mod-4 and mod-3 conditions are completely independent by CRT and produce no combined contradiction (Section 5).

---

## 4. Exact Impossibility & Bootstrap Analysis for Small $|P|$ and $|Q|$

We fix WLOG $S(P) > 1 > S(Q)$.

### Theorem 4.1 (Small $|P|$: $|P| \ge 4$ and Complete $|P| = 4$ Classification)
1. **$|P| \ge 4$:** For $|P| \le 2$, $S(P) \le \frac{1}{2} + \frac{1}{3} = \frac{5}{6} < 1$. For $|P| = 3$, $\frac{1}{2} + \frac{1}{5} + \frac{1}{7} = \frac{59}{70} < 1$ and $\frac{1}{2} + \frac{1}{3} + \frac{1}{7} = \frac{41}{42} < 1$, so the **unique** 3-prime set with $S(P) > 1$ is $P = \{2, 3, 5\}$. Its numerator $A(P) = 31$ is prime, forcing $Q = \{31\}$ with $B(Q) = 1 \neq 30 = D_P$, contradiction.
2. **$|P| = 4$:** Since $\frac{1}{2} + \frac{1}{5} + \frac{1}{7} + \frac{1}{11} < 1$, any 4-prime set with $S(P) > 1$ contains $\{2, 3\}$. Excluding $\{2, 3, 7, p\}$ ($p \in \{11, 13, 17, 19, 23, 29, 31, 37, 41\}$) and $\{2, 3, 11, 13\}$ (all having $D_P \le 1722 < 2.89\times 10^{56}$), the **only** surviving family is $P = \{2, 3, 5, p\}$ ($p \ge 7$), where $D_P = 30p$, $A(P) = 31p + 30$, and:
   $$30 D_Q - 31 B(Q) = 900, \qquad |Q| \ge 56\text{ (even)}, \qquad \max(Q) \ge 277, \qquad D_Q > 10^{111.46}, \qquad p > 10^{109.97}.$$

### Theorem 4.2 (Small $|Q|$: Impossibility of $|Q| = 1$ and Bootstrap Bounds for $|Q| = 2, 3, 4$)
1. **$|Q| = 1$ is impossible:** $B(\{q\}) = 1 = D_P$ forces $P = \emptyset$, contradiction.
2. **$|Q| = 2$ ($Q = \{q_1 < q_2\}$):** Not known to be locally obstructed (for $Q = \{q_1, q_2\}$, $D_P = q_1 + q_2$ and $A(P) = q_1 q_2 \iff A(P) + q_1^2 = q_1 D_P$, forcing $D_P/p \equiv -q_1^2 \pmod p$ for all $p \in P$), **but** an exact 2-step reciprocal-sum bootstrap pushes any solution far beyond astronomical scales:
   - *Subcase $q_1 = 2$:* $q_2 = 3 \Rightarrow D_P = 5, S(\{5\}) = 1/5 \neq 6/5$. For $q_2 \ge 5$, $2 \notin P$ and $S(P) = \frac{2q_2}{q_2+2} \ge \frac{10}{7} \Rightarrow |P| \ge 42, \max(P) \ge 191, D_P > 10^{74.71}$. Hence $q_2 = D_P - 2 > 10^{74.7}$, so $S(P) = 2 - \frac{4}{D_P} > 2 - 10^{-74}$. Because the first $1411$ odd primes ($3$ through $11783$) sum to $1.999935866\ldots < 2 - 6.4\times 10^{-5}$, we unconditionally obtain:
     $$|P| \ge 1412\text{ (even)}, \qquad \max(P) \ge 11789, \qquad D_P = q_2 + 2 > 10^{5040.07}, \qquad q_2 > 10^{5040.07}.$$
   - *Subcase $q_1 \ge 3$:* $q_1 \equiv q_2 \pmod 4$, $2 \in P$, and $S(P) \ge \frac{15}{8}$ (with $q_1 \notin P$). Step 1 gives $|P| \ge 178, \max(P) \ge 1063, D_P > 10^{447.98}$, so $q_2 = D_P - q_1 > 10^{447}$ and $S(P) > q_1 - q_1^2 10^{-447} \ge 3 - 10^{-446}$ (forcing $\max(P) \gtrsim 2.3\times 10^9$ and $D_P > 10^{10^9}$).
3. **$|Q| = 3$:** Because $|Q| = 3$ is odd, Corollary 3.2 forces **$2 \notin P$ unconditionally**! Every subcase bootstraps past $D_P > 10^{139.63}$:
   - *$Q = \{2, 3, q_3\}$ ($q_3 \ge 7$):* $2, 3 \notin P$, $S(P) \ge \frac{42}{41} \Rightarrow |P| \ge 30, D_P = 6 + 5q_3 > 10^{49.94} \Rightarrow q_3 > 10^{49} \Rightarrow S(P) > \frac{6}{5} - 10^{-48}$. Exact `Fraction` summation of the first $66$ primes $\ge 5$ is $< \frac{6}{5} - 10^{-4}$, forcing $|P| \ge 67$, hence by parity ($2 \in Q \Rightarrow |P|$ even): **$|P| \ge 68$, $\max(P) \ge 349$, $D_P > 10^{139.63}$**.
   - *$Q = \{2, 5, q_3\}$ ($q_3 \ge 7$):* Step 1 gives $D_P > 10^{56.17}$; Step 2 ($S(P) \to \frac{10}{7}$ with $2,5\notin P$) gives $|P| \ge 111$ ($D_P > 10^{254.63}$), hence by parity $|P| \ge 112$ (even), $D_P > 10^{257.43}$.
   - *$Q = \{2, q_2, q_3\}$ ($7 \le q_2 < q_3$):* Step 1 ($S(P) \ge \frac{154}{113}$, $2 \notin P$) gives $D_P = 2(q_2+q_3) + q_2 q_3 > 10^{50.41} \Rightarrow q_3 > 10^{25} \Rightarrow S(Q) \le \frac{1}{2} + \frac{1}{7} + 10^{-25} \Rightarrow S(P) \ge \frac{14}{9} - 10^{-24}$, giving $|P| \ge 76$ (even), $\max(P) \ge 389$, $D_P > 10^{158.10}$.
   - *$2 \notin Q$:* Since $2 \notin P$, we are in Case III ($2 \notin P \cup Q$), forcing $|P| \ge 1409$, $\max(P \cup Q) \ge 11789$, and $D_P D_Q > 10^{5040.07}$.
4. **$|Q| = 4$ (Representative Lower Bounds):** Even when $2 \in P$ is allowed, the smallest-prime sets still require massive $P$: e.g. $Q = \{3, 5, 7, 11\}$ requires $|P| \ge 79, \max(P) \ge 431, D_P > 10^{171.04}$; $Q = \{2, 3, 7, 43\}$ requires $|P| \ge 55$ ($D_P > 10^{109.68}$), hence by parity $|P| \ge 56$ (even), $\max(P) \ge 281, D_P > 10^{112.13}$.

---

## 5. Complete Local Satisfiability (Absence of Congruence Obstructions)

### Theorem 5.1 (No Local or $p$-adic Obstruction to Erdős #307)
For **every** integer modulus $M = \prod_{r \in R} r^{e_r} \ge 1$ ($e_r \ge 1$) and **every** disjoint partition $R = R_P \sqcup R_Q \sqcup R_0$, there exist finite disjoint sets of primes $P, Q$ with $P \cap R = R_P$ and $Q \cap R = R_Q$ such that
$$A(P) \equiv D_Q \pmod M \qquad\text{and}\qquad B(Q) \equiv D_P \pmod M,$$
with exact prime-power valuations $v_r(D_P) = v_r(B(Q)) = 1$ ($r \in R_P$), $v_q(D_Q) = v_q(A(P)) = 1$ ($q \in R_Q$), and $0$ ($r \in R_0$).

*Proof.* Set $\tilde{M} = \prod_{q \in R_Q} q^{e_q} \prod_{\ell \in R_0} \ell^{e_\ell}$. Choose $k_P \ge 0$ distinct primes $\equiv 1 \pmod M$ (available in infinite supply by Dirichlet's theorem on primes in arithmetic progressions) so that $P = R_P \cup P'$ satisfies $S(P) \equiv q \pmod{q^{e_q}}$ for all $q \in R_Q$ and $S(P) \equiv 1 \pmod{\ell^{e_\ell}}$ for all $\ell \in R_0$ (each prime $\equiv 1 \pmod M$ shifts $S(P)$ by $+1$ while fixing $D_{P'} \equiv 1 \pmod M$). Then $v_q(A(P)) = 1$ for $q \in R_Q$ and $A(P)/q \equiv D_P \pmod{q^{e_q - 1}}$.

Next, determine the unique CRT unit $U \in (\mathbb{Z}/M\mathbb{Z})^\times$ so that $D_{R_Q} U \equiv A(P) \pmod M$ (and for $q \in R_Q$ with $e_q = 1$, $(D_{R_Q}/q) U \equiv D_P \pmod q$). Because $A(P)/q \equiv D_P \pmod q$ for $e_q \ge 2$, the congruence $B(Q) = U A(R_Q) + D_{R_Q} U S(Q') \equiv D_P \pmod M$ is compatible modulo every $r^{e_r}$ and reduces to a single linear CRT target $S(Q') \equiv W \pmod{M / D_{R_Q}}$. Finally, pick one prime $q_0 \equiv U \pmod M$ disjoint from $P \cup R$ and $k_Q \equiv W - U^{-1} \pmod{M / D_{R_Q}}$ fresh distinct primes $\equiv 1 \pmod M$, setting $Q = R_Q \cup \{q_0\} \cup Q'_1$. Then $D_Q \equiv D_{R_Q} U \equiv A(P) \pmod M$ and $B(Q) \equiv D_P \pmod M$. $\square$

*Computational verification (`research/theory_307.py`, Section 5):* Constructively verified on **all** $27/27$ splits of $\{2,3,5\}$ mod $M = 1800 = 2^3\cdot 3^2\cdot 5^2$ (simultaneously checking mod $8, 9, 25, 12, 72$), **all** $27/27$ splits of $\{2,3,7\}$ mod $M = 1176 = 2^3\cdot 3\cdot 7^2$, and **all** $81/81$ splits of $\{2,3,5,7\}$ mod $M = 1260 = 2^2\cdot 3^2\cdot 5\cdot 7$.

**Honest conclusion on disproving #307:** Any disproof of Erdős #307 (if it is false) **cannot** come from modular arithmetic or $p$-adic obstructions alone; it would require a genuinely global archimedean/factorization argument.

---

## 6. Exact Local-Corrected Saddle-Point Heuristic & Optimal Search Regimes

### 6.1 Exact Local Singular Series & Reconciliation of Models
Consider all disjoint pairs $(P, Q)$ of primes $\le x$. A naive uniform heuristic on $A(P)B(Q) - D_P D_Q = 0$ weights each pair by $1/(D_P D_Q)$, yielding the naive generating product $W_{\text{naive}}(x) = \prod_{p \le x} (1 + 2/p) \sim c (\ln x)^2$.

However, computing the **exact local $r$-adic density** $\delta_r$ at each prime $r$ (comparing $\Pr[A(P)B(Q) \equiv D_P D_Q \pmod{r^k}]$ against $1/r^k$ under weights $1, 1/r, 1/r$ for $r \notin P\cup Q$, $r\in P$, $r\in Q$):
- If $r \notin P\cup Q$ (prob $\frac{r}{r+2}$): $S(P)S(Q) \equiv 1 \pmod{r^k}$ requires $S(P) \not\equiv 0 \pmod r$ and a unique reciprocal mod $r^k$, probability $\frac{r-1}{r^{k+1}}$ (local factor $1 - 1/r$).
- If $r \in P$ or $r \in Q$ (prob $\frac{1}{r+2}$ each): $S(Q) \equiv r/(1 + r S(P')) \pmod{r^k}$ is a unique residue mod $r^k$, probability $1/r^k$ (local factor $1$).

Thus, for every prime $r$ and every $k \ge 1$:
$$\delta_r  \quad = \quad  \frac{\frac{r}{r+2}\cdot\frac{r-1}{r^{k+1}} + \frac{2}{r+2}\cdot\frac{1}{r^k}}{1/r^k}  \quad = \quad  \frac{r+1}{r+2}, \qquad \left(1 + \frac{2}{r}\right)\delta_r  \quad = \quad  \frac{r+2}{r}\cdot\frac{r+1}{r+2}  \quad = \quad  1 + \frac{1}{r}!$$
This exact cancellation eliminates the spurious $(\ln x)^2$ growth and reconciles the symmetric $(P, Q)$ model with the one-sided enumeration $\sum_{P \subseteq [2,x]} 1/D_P = \prod_{p\le x}(1 + 1/p) \sim \frac{6e^\gamma}{\pi^2}\ln x$:
$$E(x)  \quad \approx \quad  \int_1^\infty \rho_x\left(t, \frac{1}{t}\right)\frac{dt}{t}  \quad \sim \quad  C_{307} \ln x  \quad \longrightarrow \quad  \infty \qquad (x \to \infty),$$
where $\rho_x(u, v)$ is the 2D saddle-point density of the unnormalized log-partition function
$$K_x(u, v)  \quad = \quad  \sum_{p \le x} \ln\left(1 - \frac{1}{p} + \frac{e^{u/p}}{p} + \frac{e^{v/p}}{p}\right).$$

### 6.2 Quantitative Saddle-Point Profile ($x = 500{,}000$)
Numerically solving $\nabla K_x(u, v) = (t, 1/t)$ to machine precision (`research/theory_307.py`, Section 6) yields:

| $t = S(P)$ | $S(P\cup Q) = t + 1/t$ | $\log_{10} \rho_x(t, 1/t)$ | $\mathbb{E}[\|P\|]$ | $\mathbb{E}[\|Q\|]$ | $\mathbb{E}[\log_{10} D_P]$ | $\mathbb{E}[\log_{10} D_Q]$ |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: |
| $1.00^+$ | $2.0000$ | **$-85.24$** | $31.4$ | $31.4$ | $63.2$ | $63.2$ |
| $1.05$ | $2.0024$ | $-86.61$ | $32.0$ | $31.5$ | $64.2$ | $63.8$ |
| $1.10$ | $2.0091$ | $-90.61$ | $33.2$ | $32.3$ | $66.9$ | $66.1$ |
| $1.20$ | $2.0333$ | $-106.80$ | $37.5$ | $35.8$ | $77.3$ | $75.6$ |
| $1.30$ | $2.0692$ | $-136.78$ | $44.9$ | $42.4$ | $96.2$ | $93.6$ |
| $1.50$ | $2.1667$ | $-274.64$ | $75.4$ | $70.9$ | $180.3$ | $175.0$ |

Integrating along the hyperbola $t \ge 1$ gives $E(500{,}000) \approx 10^{-86.85}$ (unordered pairs), whence
$$C_{307} \approx 10^{-87.97}, \qquad E(x) \sim 10^{-87.97}\ln x.$$
*Interpretation:* Under standard Cramér-type independence heuristics, **Erdős #307 has infinitely many solutions**, yet an unstructured search up to any computationally feasible prime bound $x$ has exponentially small expected count (requiring $\ln x \sim 10^{88.0}$ for $E(x) \sim 1$). If a computationally discoverable solution exists, it must lie either in the peak balanced regime ($t \approx 1$, $|P|\approx |Q| \approx 30\text{--}33$, $D_P, D_Q \approx 10^{58}\text{--}10^{65}$) or via a non-random structured arithmetic construction.

### 6.3 Optimal Small-Prime Splits of $\{2, 3, 5, 7, 11, 13, 17, 19, 23, 29\}$
At the peak saddle point ($t \to 1^+$), every prime $p \le 71$ has inclusion probability $> 0.99999$ in $P \cup Q$. Exhaustively scoring all $2^9 = 512$ partitions of $\{2, 3, 5, 7, 11, 13, 17, 19, 23, 29\}$ (with $2 \in P$ WLOG, $t = 1.005$, $x = 5000$) yields $244$ feasible splits; **balanced splits** with $S(P_0) \approx S(Q_0) \approx 0.767$ beat unbalanced splits (such as $\{2,3,13,17,29\}$ vs $\{5,7,11,19,23\}$) by **$10^{13.4}\times$**:

| Rank | Core $P_0$ | Core $Q_0$ | $\log_{10}\rho$ ($x=5000$) | $\mathbb{E}(\|P\|, \|Q\|)$ | CRT Modulus $M^2 = D_{Q_0}^2$ |
| :---: | :--- | :--- | :---: | :---: | :---: |
| #1 | $\{2, 7, 13, 19\}$ | $\{3, 5, 11, 17, 23, 29\}$ | $-87.56$ | $(29.9, 32.0)$ | $3.50\times 10^{12}$ |
| #2 | $\{2, 11, 13, 17, 23\}$ | $\{3, 5, 7, 19, 29\}$ | $-87.56$ | $(31.1, 30.8)$ | $3.35\times 10^{9}$ |
| #3 | $\{2, 7, 19, 23, 29\}$ | $\{3, 5, 11, 13, 17\}$ | $-87.56$ | $(30.8, 31.1)$ | $1.33\times 10^{9}$ |
| #4 | $\{2, 7, 11, 29\}$ | $\{3, 5, 13, 17, 19, 23\}$ | $-87.56$ | $(30.2, 31.7)$ | $2.10\times 10^{12}$ |
| #5 | $\{2, 5, 13\}$ | $\{3, 7, 11, 17, 19, 23, 29\}$ | $-87.56$ | $(28.6, 33.3)$ | $2.48\times 10^{15}$ |

### 6.4 Exact $O(1)$ Tail-Completion Formulas for Algorithmic Engines
Given any disjoint cores $(P_0, Q_0)$ with $K := D_{P_0} D_{Q_0} - A(P_0) B(Q_0) > 0$ (i.e., $S(P_0) S(Q_0) < 1$):

1. **1-Prime Completion ($P = P_0 \cup \{p\}, \quad  Q = Q_0$):** Solves #307 iff $D_{P_0} \mid B(Q_0)$, $K = D_{P_0}^2$, and $p = B(Q_0)/D_{P_0}$ is a prime $\notin P_0 \cup Q_0$.
2. **2-Prime Completion ($P = P_0 \cup \{p_1, p_2\}, \quad  Q = Q_0$, zero factoring):** Solves #307 iff $C := B(Q_0)/D_{P_0} \in \mathbb{Z}$, $S := K/D_{P_0}^2 \in \mathbb{Z}_{>0}$, $\Delta := S^2 - 4C = d^2$ ($d > 0$), and $p_{1,2} = (S \pm d)/2$ are distinct primes $\notin P_0 \cup Q_0$.
3. **(1+1)-Split Completion ($P = P_0 \cup \{p\}, \quad  Q = Q_0 \cup \{q\}$, Cramer's rule):** Solves #307 iff
   $$p = \frac{D_{P_0} B(Q_0) + D_{Q_0}^2}{K}, \qquad q = \frac{D_{Q_0} A(P_0) + D_{P_0}^2}{K}$$
   are both exact integers and distinct primes $\notin P_0 \cup Q_0$.

All three formulas are verified with exact `Fraction` assertions in `research/theory_307.py` (Section 7).
