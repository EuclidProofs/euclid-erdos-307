import Std

namespace Erdos307

/-- A natural number `p` is prime if `p ≥ 2` and its only divisors are `1` and `p`. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

namespace IsPrime

theorem two_le {p : Nat} (hp : IsPrime p) : 2 ≤ p := hp.1

theorem one_lt {p : Nat} (hp : IsPrime p) : 1 < p := by
  have := hp.1; omega

theorem pos {p : Nat} (hp : IsPrime p) : 0 < p := by
  have := hp.1; omega

theorem ne_zero {p : Nat} (hp : IsPrime p) : p ≠ 0 := by
  have := hp.1; omega

theorem ne_one {p : Nat} (hp : IsPrime p) : p ≠ 1 := by
  have := hp.1; omega

theorem two : IsPrime 2 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 2 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  omega

theorem three : IsPrime 3 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 3 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hmod : 3 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  have : d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl <;> simp_all

theorem five : IsPrime 5 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 5 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hmod : 5 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  have : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl <;> simp_all

theorem coprime_of_not_dvd {p n : Nat} (hp : IsPrime p) (hnd : ¬ p ∣ n) : p.Coprime n := by
  rw [Nat.Coprime]
  have hdvd_p : Nat.gcd p n ∣ p := Nat.gcd_dvd_left p n
  have hdvd_n : Nat.gcd p n ∣ n := Nat.gcd_dvd_right p n
  rcases hp.2 _ hdvd_p with h1 | hp_eq
  · exact h1
  · rw [hp_eq] at hdvd_n
    exact absurd hdvd_n hnd

theorem dvd_mul {p a b : Nat} (hp : IsPrime p) (h : p ∣ a * b) : p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · exact Or.inr ((hp.coprime_of_not_dvd ha).dvd_of_dvd_mul_left h)

theorem eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (h : p ∣ q) : p = q := by
  rcases hq.2 p h with h1 | heq
  · exact absurd h1 hp.ne_one
  · exact heq

theorem dvd_prod {p : Nat} {L : List Nat} (hp : IsPrime p) (h : p ∣ L.prod) :
    ∃ q ∈ L, p ∣ q := by
  induction L with
  | nil =>
    simp only [List.prod_nil] at h
    have hle := Nat.le_of_dvd (by omega) h
    have := hp.1
    omega
  | cons x xs ih =>
    simp only [List.prod_cons] at h
    rcases hp.dvd_mul h with hx | hxs
    · exact ⟨x, List.mem_cons_self, hx⟩
    · rcases ih hxs with ⟨q, hq, hd⟩
      exact ⟨q, List.mem_cons_of_mem x hq, hd⟩

theorem mem_of_dvd_prod {p : Nat} {L : List Nat} (hp : IsPrime p)
    (hL : ∀ q ∈ L, IsPrime q) (h : p ∣ L.prod) : p ∈ L := by
  rcases hp.dvd_prod h with ⟨q, hq, hd⟩
  have heq : p = q := hp.eq_of_dvd (hL q hq) hd
  simpa [heq] using hq

theorem even_iff {p : Nat} (hp : IsPrime p) : 2 ∣ p ↔ p = 2 := by
  constructor
  · intro h
    exact (IsPrime.two.eq_of_dvd hp h).symm
  · intro h
    subst h
    exact Nat.dvd_refl 2

theorem odd_of_ne_two {p : Nat} (hp : IsPrime p) (hne : p ≠ 2) : p % 2 = 1 := by
  have hnd : ¬ 2 ∣ p := fun h => hne (hp.even_iff.mp h)
  omega

theorem not_dvd_of_lt {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hne : p ≠ q) : ¬ p ∣ q := by
  intro h
  exact hne (hp.eq_of_dvd hq h)

end IsPrime

/-- Every natural number `n ≥ 2` has a prime divisor. -/
theorem exists_prime_dvd : ∀ n : Nat, 2 ≤ n → ∃ p : Nat, IsPrime p ∧ p ∣ n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hn
    by_cases hp : IsPrime n
    · exact ⟨n, hp, Nat.dvd_refl n⟩
    · have hdiv : ∃ d : Nat, d ∣ n ∧ d ≠ 1 ∧ d ≠ n := by
        unfold IsPrime at hp
        exact Classical.byContradiction fun hno =>
          hp ⟨hn, fun d hd => Classical.byContradiction fun hne =>
            hno ⟨d, hd, fun h1 => hne (Or.inl h1), fun hn' => hne (Or.inr hn')⟩⟩
      rcases hdiv with ⟨d, hdvd, hd1, hdn⟩
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
      have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hd_lt : d < n := Nat.lt_of_le_of_ne hd_le hdn
      have hd_ge2 : 2 ≤ d := by omega
      rcases ih d hd_lt hd_ge2 with ⟨p, hpp, hpd⟩
      exact ⟨p, hpp, Nat.dvd_trans hpd hdvd⟩

/-- A finite set of distinct primes, represented faithfully as a duplicate-free list of primes. -/
def IsPrimeSet (P : List Nat) : Prop :=
  P.Nodup ∧ ∀ p ∈ P, IsPrime p

/-- Product of all elements in `P`: `D(P) = ∏_{p ∈ P} p`. -/
def D (P : List Nat) : Nat := P.prod

/-- Integer numerator of `∑_{p ∈ P} 1/p` over common denominator `D(P)`:
    `A([]) = 0`, `A(p :: ps) = D(ps) + p * A(ps)`. -/
def A : List Nat → Nat
  | [] => 0
  | p :: ps => D ps + p * A ps

/-- Explicit sum-of-quotients formula `∑_{p ∈ P} (D(P) / p)`. -/
def A_sum (P : List Nat) : Nat :=
  (P.map (fun p => D P / p)).sum

/-- Exact rational sum of reciprocals `∑_{p ∈ P} (1 / p)` in `Rat`. -/
def recipSum : List Nat → Rat
  | [] => 0
  | p :: ps => (1 : Rat) / (p : Rat) + recipSum ps

/-- Exact statement of a solution `(P, Q)` to Erdős Problem #307:
    two finite sets of distinct primes whose reciprocal sums multiply to `1`. -/
def IsErdos307Solution (P Q : List Nat) : Prop :=
  IsPrimeSet P ∧ IsPrimeSet Q ∧ recipSum P * recipSum Q = 1

/-- Erdős Problem #307 (Barbeau 1976; Erdős–Graham 1980):
    Do there exist two finite sets of primes `P` and `Q` with
    `(∑_{p ∈ P} 1/p) * (∑_{q ∈ Q} 1/q) = 1`? -/
def Erdos307Exists : Prop :=
  ∃ P Q : List Nat, IsErdos307Solution P Q

@[simp] theorem D_nil : D [] = 1 := rfl
@[simp] theorem D_cons (p : Nat) (ps : List Nat) : D (p :: ps) = p * D ps := rfl
@[simp] theorem A_nil : A [] = 0 := rfl
@[simp] theorem A_cons (p : Nat) (ps : List Nat) : A (p :: ps) = D ps + p * A ps := rfl

theorem mem_dvd_D {p : Nat} {P : List Nat} (hp : p ∈ P) : p ∣ D P := by
  induction P with
  | nil => cases hp
  | cons x xs ih =>
    simp only [D_cons]
    rcases List.mem_cons.mp hp with rfl | hmem
    · exact Nat.dvd_mul_right p (D xs)
    · exact Nat.dvd_trans (ih hmem) (Nat.dvd_mul_left (D xs) x)

theorem D_pos_of_pos {P : List Nat} (hpos : ∀ p ∈ P, 0 < p) : 0 < D P := by
  induction P with
  | nil => simp [D]
  | cons p ps ih =>
    simp only [D_cons]
    have hp : 0 < p := hpos p List.mem_cons_self
    have hps : 0 < D ps := ih (fun q hq => hpos q (List.mem_cons_of_mem p hq))
    exact Nat.mul_pos hp hps

theorem D_ne_zero_of_pos {P : List Nat} (hpos : ∀ p ∈ P, 0 < p) : D P ≠ 0 :=
  Nat.ne_of_gt (D_pos_of_pos hpos)

namespace IsPrimeSet

theorem nil : IsPrimeSet [] := ⟨List.nodup_nil, fun _ h => by cases h⟩

theorem tail {p : Nat} {ps : List Nat} (h : IsPrimeSet (p :: ps)) : IsPrimeSet ps :=
  ⟨(List.nodup_cons.mp h.1).2, fun q hq => h.2 q (List.mem_cons_of_mem p hq)⟩

theorem head {p : Nat} {ps : List Nat} (h : IsPrimeSet (p :: ps)) : IsPrime p :=
  h.2 p List.mem_cons_self

theorem not_mem_tail {p : Nat} {ps : List Nat} (h : IsPrimeSet (p :: ps)) : p ∉ ps :=
  (List.nodup_cons.mp h.1).1

theorem pos_of_mem {P : List Nat} (hP : IsPrimeSet P) : ∀ p ∈ P, 0 < p :=
  fun p hp => (hP.2 p hp).pos

theorem D_pos {P : List Nat} (hP : IsPrimeSet P) : 0 < D P :=
  D_pos_of_pos hP.pos_of_mem

theorem D_ne_zero {P : List Nat} (hP : IsPrimeSet P) : D P ≠ 0 :=
  D_ne_zero_of_pos hP.pos_of_mem

theorem dvd_D_iff {P : List Nat} (hP : IsPrimeSet P) {p : Nat} (hp : IsPrime p) :
    p ∣ D P ↔ p ∈ P :=
  ⟨fun h => hp.mem_of_dvd_prod hP.2 h, fun h => mem_dvd_D h⟩

theorem not_dvd_D_of_not_mem {P : List Nat} (hP : IsPrimeSet P) {p : Nat}
    (hp : IsPrime p) (hnot : p ∉ P) : ¬ p ∣ D P :=
  fun h => hnot ((hP.dvd_D_iff hp).mp h)

/-- `D(P)` is squarefree: no prime square `p^2` divides `D(P)`. -/
theorem squarefree_D {P : List Nat} (hP : IsPrimeSet P) {p : Nat} (hp : IsPrime p) :
    ¬ (p * p ∣ D P) := by
  induction P with
  | nil =>
    simp only [D_nil]
    intro h
    have hle := Nat.le_of_dvd (by omega) h
    have hp2 := hp.1
    have h4 : 2 * 2 ≤ p * p := Nat.mul_le_mul hp2 hp2
    omega
  | cons q qs ih =>
    simp only [D_cons]
    intro h
    have hq := hP.head
    have hqs := hP.tail
    by_cases hpq : p = q
    · subst hpq
      have hdvd_qs : p ∣ D qs := by
        rcases h with ⟨k, hk⟩
        have h1 : p * (p * k) = p * D qs := by
          calc p * (p * k) = p * p * k := (Nat.mul_assoc p p k).symm
            _ = D qs * p := by rw [Nat.mul_comm (D qs) p]; exact hk.symm
            _ = p * D qs := Nat.mul_comm (D qs) p
        have h2 : p * k = D qs := Nat.eq_of_mul_eq_mul_left hp.pos h1
        exact ⟨k, h2.symm⟩
      exact hP.not_mem_tail ((hqs.dvd_D_iff hp).mp hdvd_qs)
    · have hcop1 : p.Coprime q := hp.coprime_of_not_dvd (hp.not_dvd_of_lt hq hpq)
      have hcop : (p * p).Coprime q := Nat.Coprime.mul_left hcop1 hcop1
      have hdvd_qs : p * p ∣ D qs := hcop.dvd_of_dvd_mul_left h
      exact ih hqs hdvd_qs

end IsPrimeSet

private theorem map_mul_div_eq_mul_map_div (p : Nat) (L : List Nat) (D_val : Nat)
    (hdvd : ∀ q ∈ L, q ∣ D_val) :
    (L.map (fun q => p * D_val / q)).sum = p * (L.map (fun q => D_val / q)).sum := by
  induction L with
  | nil => simp
  | cons q qs ih =>
    have hq : q ∣ D_val := hdvd q List.mem_cons_self
    have hqs : ∀ r ∈ qs, r ∣ D_val := fun r hr => hdvd r (List.mem_cons_of_mem q hr)
    simp only [List.map_cons, List.sum_cons, Nat.mul_div_assoc p hq, ih hqs, Nat.mul_add]

/-- The recursive numerator `A(P)` equals the explicit sum `∑_{p ∈ P} (D(P) / p)`. -/
theorem A_eq_A_sum (P : List Nat) (hpos : ∀ p ∈ P, 0 < p) : A P = A_sum P := by
  induction P with
  | nil => rfl
  | cons p ps ih =>
    have hp : 0 < p := hpos p List.mem_cons_self
    have hps_pos : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    simp only [A_cons, A_sum, List.map_cons, List.sum_cons, D_cons]
    rw [Nat.mul_div_cancel_left (D ps) hp]
    rw [map_mul_div_eq_mul_map_div p ps (D ps) (fun q hq => mem_dvd_D hq)]
    rw [ih hps_pos]
    rfl

private theorem divInt_eq_divInt_nat {a b c d : Nat} (hb : b ≠ 0) (hd : d ≠ 0) :
    Rat.divInt a b = Rat.divInt c d ↔ a * d = c * b := by
  simp only [Rat.divInt, inline, mkRat, hb, hd, ↓reduceDIte, Rat.normalize_eq_iff]
  omega

private theorem one_div_nat_eq_divInt (p : Nat) :
    (1 : Rat) / (p : Rat) = Rat.divInt 1 p := by
  simp [Rat.div_def, Rat.inv_def, Rat.divInt]

/-- Exact rational equality `∑_{p ∈ P} 1/p = A(P) / D(P)`. -/
theorem recipSum_eq_divInt (P : List Nat) (hpos : ∀ p ∈ P, 0 < p) :
    recipSum P = Rat.divInt (A P) (D P) := by
  induction P with
  | nil =>
    simp [recipSum, A, D, Rat.divInt, mkRat, Rat.normalize]
  | cons p ps ih =>
    have hp : 0 < p := hpos p List.mem_cons_self
    have hps_pos : ∀ q ∈ ps, 0 < q := fun q hq => hpos q (List.mem_cons_of_mem p hq)
    have hp_nz : (p : Int) ≠ 0 := by omega
    have hDps_nz : (D ps : Int) ≠ 0 := by
      have := D_pos_of_pos hps_pos; omega
    simp only [recipSum, one_div_nat_eq_divInt, ih hps_pos]
    rw [Rat.divInt_add_divInt 1 (A ps) hp_nz hDps_nz]
    simp only [A_cons, D_cons]
    have hnum : (1 : Int) * (D ps : Int) + (A ps : Int) * (p : Int) = ((D ps + p * A ps : Nat) : Int) := by
      rw [Int.one_mul, Int.mul_comm (A ps : Int) (p : Int), Int.natCast_add, Int.natCast_mul]
    have hden : (p : Int) * (D ps : Int) = ((p * D ps : Nat) : Int) := by
      rw [Int.natCast_mul]
    rw [hnum, hden]

/-- Exact equivalence between the rational reciprocal-product equation
    `(∑_{p ∈ P} 1/p) * (∑_{q ∈ Q} 1/q) = 1` and the integer identity `A(P) * A(Q) = D(P) * D(Q)`. -/
theorem recipSum_mul_eq_one_iff (P Q : List Nat)
    (hP : ∀ p ∈ P, 0 < p) (hQ : ∀ q ∈ Q, 0 < q) :
    recipSum P * recipSum Q = 1 ↔ A P * A Q = D P * D Q := by
  rw [recipSum_eq_divInt P hP, recipSum_eq_divInt Q hQ]
  have hDP : D P ≠ 0 := D_ne_zero_of_pos hP
  have hDQ : D Q ≠ 0 := D_ne_zero_of_pos hQ
  rw [Rat.divInt_mul_divInt]
  have h1 : (1 : Rat) = Rat.divInt (1 : Nat) (1 : Nat) := by decide
  rw [h1]
  have hcast_num : ((A P : Int) * (A Q : Int)) = ((A P * A Q : Nat) : Int) := by
    simp [Int.natCast_mul]
  have hcast_den : ((D P : Int) * (D Q : Int)) = ((D P * D Q : Nat) : Int) := by
    simp [Int.natCast_mul]
  rw [hcast_num, hcast_den]
  have hmul_nz : D P * D Q ≠ 0 := Nat.mul_ne_zero hDP hDQ
  rw [divInt_eq_divInt_nat hmul_nz (by omega)]
  omega

theorem isErdos307Solution_iff (P Q : List Nat) :
    IsErdos307Solution P Q ↔ IsPrimeSet P ∧ IsPrimeSet Q ∧ A P * A Q = D P * D Q := by
  constructor
  · rintro ⟨hP, hQ, heq⟩
    exact ⟨hP, hQ, (recipSum_mul_eq_one_iff P Q hP.pos_of_mem hQ.pos_of_mem).mp heq⟩
  · rintro ⟨hP, hQ, heq⟩
    exact ⟨hP, hQ, (recipSum_mul_eq_one_iff P Q hP.pos_of_mem hQ.pos_of_mem).mpr heq⟩

theorem isErdos307Solution_symm {P Q : List Nat} (h : IsErdos307Solution P Q) :
    IsErdos307Solution Q P := by
  rcases h with ⟨hP, hQ, heq⟩
  exact ⟨hQ, hP, by rw [Rat.mul_comm]; exact heq⟩

end Erdos307
