import Erdos307.Defs

namespace Erdos307

/-- For any finite set of distinct primes `P` and any `p ∈ P`,
    `A(P) ≡ D(P) / p (mod p)`. -/
theorem A_mod_eq_div_mod {P : List Nat} (hP : IsPrimeSet P) {p : Nat} (hp : p ∈ P) :
    A P % p = (D P / p) % p := by
  induction P with
  | nil => cases hp
  | cons q qs ih =>
    have hq_prime : IsPrime q := hP.head
    have hqs : IsPrimeSet qs := hP.tail
    simp only [A_cons, D_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · rw [Nat.mul_div_cancel_left (D qs) hq_prime.pos]
      rw [Nat.add_mul_mod_self_left]
    · have hp_dvd_Dqs : p ∣ D qs := mem_dvd_D hmem
      have hDqs_mod : D qs % p = 0 := Nat.mod_eq_zero_of_dvd hp_dvd_Dqs
      rw [Nat.mul_div_assoc q hp_dvd_Dqs]
      rw [Nat.add_mod, hDqs_mod, Nat.zero_add, Nat.mod_mod]
      rw [Nat.mul_mod, ih hqs hmem, ← Nat.mul_mod]

/-- No prime `p ∈ P` divides the numerator `A(P)`. -/
theorem not_dvd_A_of_mem {P : List Nat} (hP : IsPrimeSet P) {p : Nat} (hp : p ∈ P) :
    ¬ p ∣ A P := by
  intro hdvd
  have hmod0 : A P % p = 0 := Nat.mod_eq_zero_of_dvd hdvd
  have hdiv_mod0 : (D P / p) % p = 0 := by
    rw [← A_mod_eq_div_mod hP hp]
    exact hmod0
  have hp_dvd_div : p ∣ D P / p := Nat.dvd_of_mod_eq_zero hdiv_mod0
  rcases hp_dvd_div with ⟨k, hk⟩
  have hmul : D P = p * p * k := by
    have h1 : p * (D P / p) = D P := Nat.mul_div_cancel' (mem_dvd_D hp)
    rw [← h1, hk, Nat.mul_assoc]
  exact hP.squarefree_D (hP.2 p hp) ⟨k, hmul⟩

/-- The numerator `A(P)` and denominator `D(P)` are always coprime: `gcd(A(P), D(P)) = 1`. -/
theorem coprime_A_D {P : List Nat} (hP : IsPrimeSet P) : (A P).Coprime (D P) := by
  rw [Nat.Coprime]
  have hg_ne_zero : Nat.gcd (A P) (D P) ≠ 0 := by
    intro h0
    have hD0 : D P = 0 := (Nat.gcd_eq_zero_iff.mp h0).2
    exact hP.D_ne_zero hD0
  have hnot_ge2 : ¬ (2 ≤ Nat.gcd (A P) (D P)) := by
    intro hge2
    rcases exists_prime_dvd (Nat.gcd (A P) (D P)) hge2 with ⟨p, hp_prime, hp_dvd_g⟩
    have hp_dvd_A : p ∣ A P := Nat.dvd_trans hp_dvd_g (Nat.gcd_dvd_left (A P) (D P))
    have hp_dvd_D : p ∣ D P := Nat.dvd_trans hp_dvd_g (Nat.gcd_dvd_right (A P) (D P))
    have hp_mem : p ∈ P := (hP.dvd_D_iff hp_prime).mp hp_dvd_D
    exact not_dvd_A_of_mem hP hp_mem hp_dvd_A
  omega

/-- If `gcd(a, b) = 1`, `gcd(c, d) = 1`, and `a * c = b * d`, then `a = d` and `c = b`. -/
theorem coprime_eq_of_mul_eq {a b c d : Nat}
    (hab : a.Coprime b) (hcd : c.Coprime d) (heq : a * c = b * d) :
    a = d ∧ c = b := by
  have ha_dvd_d : a ∣ d := hab.dvd_of_dvd_mul_left ⟨c, by rw [← heq]⟩
  have hd_dvd_a : d ∣ a := hcd.symm.dvd_of_dvd_mul_right ⟨b, by rw [Nat.mul_comm d b, ← heq]⟩
  have had : a = d := Nat.dvd_antisymm ha_dvd_d hd_dvd_a
  refine ⟨had, ?_⟩
  by_cases ha0 : a = 0
  · subst ha0
    have hd0 : d = 0 := had.symm
    subst hd0
    have hb1 : b = 1 := by simpa [Nat.Coprime] using hab
    have hc1 : c = 1 := by simpa [Nat.Coprime] using hcd
    omega
  · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
    have hmul : a * c = a * b := by
      rw [heq, ← had, Nat.mul_comm]
    exact Nat.eq_of_mul_eq_mul_left ha_pos hmul

/-- **Fundamental Duality Theorem for Erdős #307**:
    For finite prime sets `P` and `Q`,
    `A(P) * A(Q) = D(P) * D(Q)` holds if and only if `A(P) = D(Q)` and `A(Q) = D(P)`. -/
theorem duality_iff {P Q : List Nat} (hP : IsPrimeSet P) (hQ : IsPrimeSet Q) :
    A P * A Q = D P * D Q ↔ A P = D Q ∧ A Q = D P := by
  constructor
  · intro heq
    exact coprime_eq_of_mul_eq (coprime_A_D hP) (coprime_A_D hQ) heq
  · rintro ⟨h1, h2⟩
    rw [h1, h2, Nat.mul_comm]

theorem duality_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    A P = D Q ∧ A Q = D P := by
  rcases (isErdos307Solution_iff P Q).mp h with ⟨hP, hQ, heq⟩
  exact (duality_iff hP hQ).mp heq

theorem isErdos307Solution_duality_iff (P Q : List Nat) :
    IsErdos307Solution P Q ↔ IsPrimeSet P ∧ IsPrimeSet Q ∧ A P = D Q ∧ A Q = D P := by
  rw [isErdos307Solution_iff]
  constructor
  · rintro ⟨hP, hQ, heq⟩
    exact ⟨hP, hQ, (duality_iff hP hQ).mp heq⟩
  · rintro ⟨hP, hQ, h1, h2⟩
    exact ⟨hP, hQ, (duality_iff hP hQ).mpr ⟨h1, h2⟩⟩

/-- **Automatic Disjointness**: Any solution `(P, Q)` to Erdős #307 must satisfy `P ∩ Q = ∅`. -/
theorem disjoint_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    ∀ p : Nat, p ∈ P → p ∉ Q := by
  intro p hpP hpQ
  have hP := h.1
  have hdual := duality_of_solution h
  have hp_dvd_DQ : p ∣ D Q := mem_dvd_D hpQ
  rw [← hdual.1] at hp_dvd_DQ
  exact not_dvd_A_of_mem hP hpP hp_dvd_DQ

/-- **Automatic Squarefreeness**: In any solution `(P, Q)`, both `A(P)` and `A(Q)` are squarefree. -/
theorem squarefree_A_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    (∀ r : Nat, IsPrime r → ¬ (r * r ∣ A P)) ∧ (∀ r : Nat, IsPrime r → ¬ (r * r ∣ A Q)) := by
  have hdual := duality_of_solution h
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [hdual.1]
    exact h.2.1.squarefree_D hr
  · rw [hdual.2]
    exact h.1.squarefree_D hr

/-- **Exact `q`-adic Duality (Quotient Form)**:
    In any solution `(P, Q)`, every `q ∈ Q` satisfies `(A(P) / q) ≡ D(P) (mod q)`. -/
theorem q_div_duality_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q)
    {q : Nat} (hq : q ∈ Q) :
    (A P / q) % q = D P % q := by
  have hQ := h.2.1
  have hdual := duality_of_solution h
  have hmod := A_mod_eq_div_mod hQ hq
  rw [hdual.2, ← hdual.1] at hmod
  exact hmod.symm

/-- **Exact `q^2`-Duality Theorem**:
    In any solution `(P, Q)`, every `q ∈ Q` satisfies `A(P) ≡ q * D(P) (mod q^2)`.
    Symmetrically, every `p ∈ P` satisfies `A(Q) ≡ p * D(Q) (mod p^2)`. -/
theorem q_sq_duality_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q)
    {q : Nat} (hq : q ∈ Q) :
    A P % (q * q) = (q * D P) % (q * q) := by
  have hdual := duality_of_solution h
  have hq_dvd_AP : q ∣ A P := by
    rw [hdual.1]
    exact mem_dvd_D hq
  have hAP_eq : A P = q * (A P / q) := (Nat.mul_div_cancel' hq_dvd_AP).symm
  rw [hAP_eq, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, q_div_duality_of_solution h hq]

/-- Symmetric `p^2`-duality for every `p ∈ P`. -/
theorem p_sq_duality_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q)
    {p : Nat} (hp : p ∈ P) :
    A Q % (p * p) = (p * D Q) % (p * p) :=
  q_sq_duality_of_solution (isErdos307Solution_symm h) hp

/-- No nonempty finite set of primes has `D(P) ∣ A(P)`. -/
theorem not_D_dvd_A {P : List Nat} (hP : IsPrimeSet P) (hne : P ≠ []) : ¬ D P ∣ A P := by
  cases P with
  | nil => exact absurd rfl hne
  | cons p ps =>
    intro hdvd
    have hp_dvd_D : p ∣ D (p :: ps) := mem_dvd_D List.mem_cons_self
    exact not_dvd_A_of_mem hP List.mem_cons_self (Nat.dvd_trans hp_dvd_D hdvd)

/-- No finite set of primes has `A(P) = m * D(P)` for any positive integer `m ≥ 1`. -/
theorem A_ne_mul_D {P : List Nat} (hP : IsPrimeSet P) {m : Nat} (hm : 1 ≤ m) :
    A P ≠ m * D P := by
  intro heq
  cases P with
  | nil =>
    simp only [A_nil, D_nil, Nat.mul_one] at heq
    omega
  | cons p ps =>
    exact not_D_dvd_A hP (by simp) ⟨m, by rw [Nat.mul_comm]; exact heq⟩

/-- No finite set of primes has reciprocal sum equal to any positive integer `m ≥ 1`. -/
theorem recipSum_ne_nat {P : List Nat} (hP : IsPrimeSet P) {m : Nat} (hm : 1 ≤ m) :
    recipSum P ≠ (m : Rat) := by
  intro heq
  rw [recipSum_eq_divInt P hP.pos_of_mem] at heq
  have hm_eq : (m : Rat) = Rat.divInt (m : Nat) (1 : Nat) := by
    change Rat.ofInt (Int.ofNat m) = _
    simp [Rat.ofInt, Rat.divInt, mkRat, Rat.normalize]
  rw [hm_eq] at heq
  have hDP_nz : D P ≠ 0 := hP.D_ne_zero
  simp only [Rat.divInt, inline, mkRat, hDP_nz, show (1 : Nat) ≠ 0 by omega,
    ↓reduceDIte, Rat.normalize_eq_iff] at heq
  have hnat : A P = m * D P := by omega
  exact A_ne_mul_D hP hm hnat

/-- In particular, no finite set of primes has `∑_{p ∈ P} 1/p = 1`. -/
theorem recipSum_ne_one {P : List Nat} (hP : IsPrimeSet P) : recipSum P ≠ 1 := by
  simpa using recipSum_ne_nat hP (m := 1) (by omega)

theorem A_ne_D {P : List Nat} (hP : IsPrimeSet P) : A P ≠ D P := by
  simpa using A_ne_mul_D hP (m := 1) (by omega)

/-- **Strict Ordering / WLOG Asymmetry**:
    In any solution `(P, Q)`, one set has reciprocal sum strictly greater than `1`
    and the other has reciprocal sum strictly less than `1`. -/
theorem strict_ordering_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    (D P < A P ∧ A Q < D Q) ∨ (A P < D P ∧ D Q < A Q) := by
  rcases (isErdos307Solution_iff P Q).mp h with ⟨hP, hQ, heq⟩
  have hne : A P ≠ D P := A_ne_D hP
  have hDP_pos : 0 < D P := hP.D_pos
  have hDQ_pos : 0 < D Q := hQ.D_pos
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · right
    refine ⟨hlt, ?_⟩
    exact Classical.byContradiction fun hnot => by
      have hle : A Q ≤ D Q := Nat.le_of_not_lt hnot
      have hprod_lt : A P * A Q < D P * D Q := by
        calc A P * A Q ≤ A P * D Q := Nat.mul_le_mul_left (A P) hle
          _ < D P * D Q := Nat.mul_lt_mul_of_pos_right hlt hDQ_pos
      omega
  · left
    refine ⟨hgt, ?_⟩
    exact Classical.byContradiction fun hnot => by
      have hge : D Q ≤ A Q := Nat.le_of_not_lt hnot
      have hprod_gt : D P * D Q < A P * A Q := by
        calc D P * D Q < A P * D Q := Nat.mul_lt_mul_of_pos_right hgt hDQ_pos
          _ ≤ A P * A Q := Nat.mul_le_mul_left (A P) hge
      omega

end Erdos307
