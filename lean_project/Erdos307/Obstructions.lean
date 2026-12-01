import Erdos307.Duality

namespace Erdos307

/-! ### Permutation Invariance and Monotonicity of `A(P) / D(P)` -/

theorem D_perm {P Q : List Nat} (h : P.Perm Q) : D P = D Q := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [D_cons, ih]
  | swap x y l =>
    simp only [D_cons]
    rw [← Nat.mul_assoc, Nat.mul_comm y x, Nat.mul_assoc]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem A_perm {P Q : List Nat} (h : P.Perm Q) : A P = A Q := by
  induction h with
  | nil => rfl
  | cons x h' ih => simp only [A_cons, D_perm h', ih]
  | swap x y l =>
    simp only [A_cons, D_cons]
    rw [Nat.mul_add, Nat.mul_add, ← Nat.mul_assoc, ← Nat.mul_assoc, Nat.mul_comm y x]
    rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.add_comm (x * D l) (y * D l)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Pointwise dominance `S[i] ≥ T[i]` for lists of equal length. -/
inductive ListGe : List Nat → List Nat → Prop
  | nil : ListGe [] []
  | cons {s t : Nat} {ss tt : List Nat} : t ≤ s → ListGe ss tt → ListGe (s :: ss) (t :: tt)

theorem A_mul_D_le_of_ge : ∀ {S T : List Nat},
    ListGe S T → A S * D T ≤ A T * D S
  | [], [], .nil => by simp
  | s :: ss, t :: tt, .cons hts htail => by
    have ih := A_mul_D_le_of_ge htail
    simp only [A_cons, D_cons]
    have h1 : D ss * (t * D tt) ≤ D tt * (s * D ss) := by
      have hl : D ss * (t * D tt) = t * (D ss * D tt) := by
        rw [Nat.mul_left_comm]
      have hr : D tt * (s * D ss) = s * (D ss * D tt) := by
        rw [Nat.mul_left_comm, Nat.mul_comm (D tt) (D ss)]
      rw [hl, hr]
      exact Nat.mul_le_mul_right (D ss * D tt) hts
    have h2 : s * A ss * (t * D tt) ≤ t * A tt * (s * D ss) := by
      have hl : s * A ss * (t * D tt) = (s * t) * (A ss * D tt) := by
        calc s * A ss * (t * D tt)
            = s * (A ss * (t * D tt)) := Nat.mul_assoc _ _ _
          _ = s * (t * (A ss * D tt)) := by rw [Nat.mul_left_comm (A ss) t (D tt)]
          _ = (s * t) * (A ss * D tt) := (Nat.mul_assoc _ _ _).symm
      have hr : t * A tt * (s * D ss) = (s * t) * (A tt * D ss) := by
        calc t * A tt * (s * D ss)
            = t * (A tt * (s * D ss)) := Nat.mul_assoc _ _ _
          _ = t * (s * (A tt * D ss)) := by rw [Nat.mul_left_comm (A tt) s (D ss)]
          _ = (t * s) * (A tt * D ss) := (Nat.mul_assoc _ _ _).symm
          _ = (s * t) * (A tt * D ss) := by rw [Nat.mul_comm t s]
      rw [hl, hr]
      exact Nat.mul_le_mul_left (s * t) ih
    calc (D ss + s * A ss) * (t * D tt)
        = D ss * (t * D tt) + s * A ss * (t * D tt) := Nat.add_mul _ _ _
      _ ≤ D tt * (s * D ss) + t * A tt * (s * D ss) := Nat.add_le_add h1 h2
      _ = (D tt + t * A tt) * (s * D ss) := (Nat.add_mul _ _ _).symm

theorem A_append_ge_left (L₁ L₂ : List Nat) :
    A L₁ * D (L₁ ++ L₂) ≤ A (L₁ ++ L₂) * D L₁ := by
  induction L₁ with
  | nil => simp
  | cons x xs ih =>
    simp only [List.cons_append, A_cons, D_cons]
    have h1 : D xs * (x * D (xs ++ L₂)) = D (xs ++ L₂) * (x * D xs) := by
      calc D xs * (x * D (xs ++ L₂))
          = x * (D xs * D (xs ++ L₂)) := Nat.mul_left_comm _ _ _
        _ = x * (D (xs ++ L₂) * D xs) := by rw [Nat.mul_comm (D xs)]
        _ = D (xs ++ L₂) * (x * D xs) := (Nat.mul_left_comm _ _ _).symm
    have h2 : x * A xs * (x * D (xs ++ L₂)) ≤ x * A (xs ++ L₂) * (x * D xs) := by
      have hl : x * A xs * (x * D (xs ++ L₂)) = (x * x) * (A xs * D (xs ++ L₂)) := by
        calc x * A xs * (x * D (xs ++ L₂))
            = x * (A xs * (x * D (xs ++ L₂))) := Nat.mul_assoc _ _ _
          _ = x * (x * (A xs * D (xs ++ L₂))) := by rw [Nat.mul_left_comm (A xs) x]
          _ = (x * x) * (A xs * D (xs ++ L₂)) := (Nat.mul_assoc _ _ _).symm
      have hr : x * A (xs ++ L₂) * (x * D xs) = (x * x) * (A (xs ++ L₂) * D xs) := by
        calc x * A (xs ++ L₂) * (x * D xs)
            = x * (A (xs ++ L₂) * (x * D xs)) := Nat.mul_assoc _ _ _
          _ = x * (x * (A (xs ++ L₂) * D xs)) := by rw [Nat.mul_left_comm (A (xs ++ L₂)) x]
          _ = (x * x) * (A (xs ++ L₂) * D xs) := (Nat.mul_assoc _ _ _).symm
      rw [hl, hr]
      exact Nat.mul_le_mul_left (x * x) ih
    calc (D xs + x * A xs) * (x * D (xs ++ L₂))
        = D xs * (x * D (xs ++ L₂)) + x * A xs * (x * D (xs ++ L₂)) := Nat.add_mul _ _ _
      _ ≤ D (xs ++ L₂) * (x * D xs) + x * A (xs ++ L₂) * (x * D xs) := by
          rw [h1]; exact Nat.add_le_add_left h2 _
      _ = (D (xs ++ L₂) + x * A (xs ++ L₂)) * (x * D xs) := (Nat.add_mul _ _ _).symm

theorem A_take_le (L : List Nat) (k : Nat) :
    A (L.take k) * D L ≤ A L * D (L.take k) := by
  have hsplit : L.take k ++ L.drop k = L := List.take_append_drop k L
  have h := A_append_ge_left (L.take k) (L.drop k)
  simpa [hsplit] using h

/-! ### Cardinality Lower Bounds -/

/-- No solution `(P, Q)` can have `P = []` or `Q = []`. -/
theorem nonempty_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    P ≠ [] ∧ Q ≠ [] := by
  have hdual := duality_of_solution h
  refine ⟨?_, ?_⟩
  · intro hnil
    subst hnil
    have hDQ_pos : 0 < D Q := h.2.1.D_pos
    simp only [A_nil] at hdual
    omega
  · intro hnil
    subst hnil
    have hDP_pos : 0 < D P := h.1.D_pos
    simp only [A_nil] at hdual
    omega

/-- No solution `(P, Q)` can have `|P| ≤ 1` or `|Q| ≤ 1`. -/
theorem card_ge_two_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    2 ≤ P.length ∧ 2 ≤ Q.length := by
  have hdual := duality_of_solution h
  have hne := nonempty_of_solution h
  have hP_ge2 : 2 ≤ P.length := by
    cases P with
    | nil => exact absurd rfl hne.1
    | cons p ps =>
      cases ps with
      | nil =>
        have hp_ge2 : 2 ≤ p := h.1.head.two_le
        have hAP : A [p] = 1 := by simp [A, D]
        have hDP : D [p] = p := by simp [D]
        have hDQ1 : D Q = 1 := by rw [← hdual.1, hAP]
        have hAQp : A Q = p := by rw [hdual.2, hDP]
        have hmul : A Q = p * D Q := by rw [hDQ1, Nat.mul_one, hAQp]
        exact absurd hmul (A_ne_mul_D h.2.1 (m := p) (by omega))
      | cons _ _ => simp
  have hQ_ge2 : 2 ≤ Q.length := by
    cases Q with
    | nil => exact absurd rfl hne.2
    | cons q qs =>
      cases qs with
      | nil =>
        have hq_ge2 : 2 ≤ q := h.2.1.head.two_le
        have hAQ : A [q] = 1 := by simp [A, D]
        have hDQ : D [q] = q := by simp [D]
        have hDP1 : D P = 1 := by rw [← hdual.2, hAQ]
        have hAPq : A P = q := by rw [hdual.1, hDQ]
        have hmul : A P = q * D P := by rw [hDP1, Nat.mul_one, hAPq]
        exact absurd hmul (A_ne_mul_D h.1 (m := q) (by omega))
      | cons _ _ => simp
  exact ⟨hP_ge2, hQ_ge2⟩

/-- Any prime set `P` with `∑_{p ∈ P} 1/p > 1` (i.e. `D(P) < A(P)`) must have `|P| ≥ 3`. -/
theorem card_ge_three_of_gt {P : List Nat} (hP : IsPrimeSet P) (hgt : D P < A P) :
    3 ≤ P.length := by
  cases P with
  | nil => simp [A, D] at hgt
  | cons p ps =>
    cases ps with
    | nil =>
      simp only [A, D, List.prod_nil, List.prod_cons, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hgt
      have := hP.head.two_le
      omega
    | cons q qs =>
      cases qs with
      | nil =>
        have hp := hP.head
        have hq := hP.tail.head
        have hne : p ≠ q := fun heq => hP.not_mem_tail (by simp [heq])
        have hp2 := hp.two_le
        have hq2 := hq.two_le
        simp only [A, D, List.prod_nil, List.prod_cons, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hgt
        -- hgt : p * q < q + p
        by_cases hp_eq2 : p = 2
        · subst hp_eq2
          have hq3 : 3 ≤ q := by omega
          omega
        · have hp3 : 3 ≤ p := by omega
          have hmul : 3 * q ≤ p * q := Nat.mul_le_mul_right q hp3
          have hmul2 : 2 * p ≤ p * q := by
            rw [Nat.mul_comm 2 p]
            exact Nat.mul_le_mul_left p hq2
          omega
      | cons _ _ => simp

private theorem isPrime_31 : IsPrime 31 := by
  refine ⟨by omega, fun d hd => ?_⟩
  have hle : d ≤ 31 := Nat.le_of_dvd (by omega) hd
  have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (by omega)
  have hmod : 31 % d = 0 := Nat.mod_eq_zero_of_dvd hd
  have hcases : d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 ∨ d = 6 ∨ d = 7 ∨ d = 8 ∨
      d = 9 ∨ d = 10 ∨ d = 11 ∨ d = 12 ∨ d = 13 ∨ d = 14 ∨ d = 15 ∨ d = 16 ∨
      d = 17 ∨ d = 18 ∨ d = 19 ∨ d = 20 ∨ d = 21 ∨ d = 22 ∨ d = 23 ∨ d = 24 ∨
      d = 25 ∨ d = 26 ∨ d = 27 ∨ d = 28 ∨ d = 29 ∨ d = 30 ∨ d = 31 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp_all

private theorem sorted_three_primes_gt_eq {x y z : Nat}
    (hx : IsPrime x) (hy : IsPrime y) (hz : IsPrime z)
    (hxy : x < y) (hyz : y < z)
    (hgt : D [x, y, z] < A [x, y, z]) :
    x = 2 ∧ y = 3 ∧ z = 5 := by
  simp only [A, D, List.prod_nil, List.prod_cons, Nat.mul_one, Nat.mul_zero, Nat.add_zero] at hgt
  -- hgt : x * (y * z) < y * z + x * (z + y)
  have hx2 : 2 ≤ x := hx.two_le
  by_cases hx_eq2 : x = 2
  · subst hx_eq2
    have hy3 : 3 ≤ y := by omega
    by_cases hy_eq3 : y = 3
    · subst hy_eq3
      have hz_lt6 : z < 6 := by omega
      have hz_odd : z % 2 = 1 := hz.odd_of_ne_two (by omega)
      have hz_eq5 : z = 5 := by omega
      exact ⟨rfl, rfl, hz_eq5⟩
    · have hy_odd : y % 2 = 1 := hy.odd_of_ne_two (by omega)
      have hz_odd : z % 2 = 1 := hz.odd_of_ne_two (by omega)
      have hy5 : 5 ≤ y := by omega
      have hz7 : 7 ≤ z := by omega
      have h1 : 35 * (2 * (y * z)) = 70 * (y * z) := by omega
      have h2 : 70 * (2 * z) ≤ 28 * (y * z) := by
        have : 5 * z ≤ y * z := Nat.mul_le_mul_right z hy5
        omega
      have h3 : 70 * (2 * y) ≤ 20 * (y * z) := by
        have : y * 7 ≤ y * z := Nat.mul_le_mul_left y hz7
        omega
      have hsum : 70 * (y * z + 2 * (z + y)) ≤ 118 * (y * z) := by
        have hexp : 70 * (y * z + 2 * (z + y)) = 70 * (y * z) + 70 * (2 * z) + 70 * (2 * y) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_assoc]
        omega
      have hgt70 : 140 * (y * z) < 70 * (y * z + 2 * (z + y)) := by omega
      omega
  · have hx_odd : x % 2 = 1 := hx.odd_of_ne_two hx_eq2
    have hy_odd : y % 2 = 1 := hy.odd_of_ne_two (by omega)
    have hz_odd : z % 2 = 1 := hz.odd_of_ne_two (by omega)
    have hx3 : 3 ≤ x := by omega
    have hy5 : 5 ≤ y := by omega
    have hz7 : 7 ≤ z := by omega
    have h1 : 105 * (y * z) ≤ 35 * (x * (y * z)) := by
      have : 3 * (y * z) ≤ x * (y * z) := Nat.mul_le_mul_right (y * z) hx3
      omega
    have h2 : 105 * (x * z) ≤ 21 * (x * (y * z)) := by
      have : x * (5 * z) ≤ x * (y * z) := Nat.mul_le_mul_left x (Nat.mul_le_mul_right z hy5)
      have hl : 105 * (x * z) = 21 * (x * (5 * z)) := by
        calc 105 * (x * z) = (21 * 5) * (x * z) := rfl
          _ = 21 * (5 * (x * z)) := Nat.mul_assoc 21 5 (x * z)
          _ = 21 * (x * (5 * z)) := by rw [Nat.mul_left_comm 5 x z]
      rw [hl]
      exact Nat.mul_le_mul_left 21 this
    have h3 : 105 * (x * y) ≤ 15 * (x * (y * z)) := by
      have : x * (y * 7) ≤ x * (y * z) := Nat.mul_le_mul_left x (Nat.mul_le_mul_left y hz7)
      have hl : 105 * (x * y) = 15 * (x * (y * 7)) := by
        calc 105 * (x * y) = (15 * 7) * (x * y) := rfl
          _ = 15 * (7 * (x * y)) := Nat.mul_assoc 15 7 (x * y)
          _ = 15 * (x * (y * 7)) := by rw [Nat.mul_comm 7 (x * y), Nat.mul_assoc x y 7]
      rw [hl]
      exact Nat.mul_le_mul_left 15 this
    have hexp : 105 * (y * z + x * (z + y)) = 105 * (y * z) + 105 * (x * z) + 105 * (x * y) := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.add_assoc]
    have hgt105 : 105 * (x * (y * z)) < 105 * (y * z + x * (z + y)) :=
      Nat.mul_lt_mul_of_pos_left hgt (by omega)
    omega

private theorem le_bool_trans (a b c : Nat) (h1 : decide (a ≤ b) = true) (h2 : decide (b ≤ c) = true) :
    decide (a ≤ c) = true := by
  simp_all; omega

private theorem le_bool_total (a b : Nat) : (decide (a ≤ b) || decide (b ≤ a)) = true := by
  by_cases h : a ≤ b
  · simp [h]
  · have : b ≤ a := by omega
    simp [this]

private theorem pairwise_lt_of_nodup_le : ∀ {L : List Nat},
    L.Nodup → List.Pairwise (fun a b => decide (a ≤ b) = true) L → List.Pairwise (· < ·) L
  | [], _, _ => .nil
  | x :: xs, hnd, hle => by
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hle ⊢
    refine ⟨fun y hy => ?_, pairwise_lt_of_nodup_le hnd.2 hle.2⟩
    have hle_xy : x ≤ y := by simpa using hle.1 y hy
    have hne : x ≠ y := fun heq => hnd.1 (by simpa [heq] using hy)
    omega

/-- In any solution `(P, Q)` with `∑_{p ∈ P} 1/p > 1`, we must have `|P| ≥ 4`
    (since `{2, 3, 5}` is the unique 3-prime set with reciprocal sum `> 1`, and `A({2,3,5}) = 31` is prime). -/
theorem card_ge_four_of_solution_gt {P Q : List Nat} (h : IsErdos307Solution P Q)
    (hgt : D P < A P) : 4 ≤ P.length := by
  have hP := h.1
  have hge3 : 3 ≤ P.length := card_ge_three_of_gt hP hgt
  by_cases hlen3 : P.length = 3
  · exfalso
    let S := P.mergeSort (fun a b => decide (a ≤ b))
    have hperm : S.Perm P := List.mergeSort_perm P (fun a b => decide (a ≤ b))
    have hS_len : S.length = 3 := by rw [hperm.length_eq, hlen3]
    have hS_nd : S.Nodup := hperm.nodup_iff.mpr hP.1
    have hS_primes : ∀ p ∈ S, IsPrime p := fun p hp => hP.2 p (hperm.subset hp)
    have hS_sorted : List.Pairwise (fun a b => decide (a ≤ b) = true) S :=
      List.pairwise_mergeSort le_bool_trans le_bool_total P
    have hS_lt : List.Pairwise (· < ·) S := pairwise_lt_of_nodup_le hS_nd hS_sorted
    have hS_gt : D S < A S := by rw [D_perm hperm, A_perm hperm]; exact hgt
    match hS_eq : S with
    | [x, y, z] =>
      have hxy : x < y := (List.pairwise_cons.mp hS_lt).1 y List.mem_cons_self
      have hyz : y < z := (List.pairwise_cons.mp (List.pairwise_cons.mp hS_lt).2).1 z List.mem_cons_self
      have hx : IsPrime x := hS_primes x (by simp)
      have hy : IsPrime y := hS_primes y (by simp)
      have hz : IsPrime z := hS_primes z (by simp)
      rcases sorted_three_primes_gt_eq hx hy hz hxy hyz hS_gt with ⟨rfl, rfl, rfl⟩
      have hAP : A P = 31 := by
        rw [← A_perm hperm]
        decide
      have hDQ : D Q = 31 := by rw [← (duality_of_solution h).1, hAP]
      have hQ := h.2.1
      have hQ_ge2 : 2 ≤ Q.length := (card_ge_two_of_solution h).2
      have hQ_sub : ∀ q ∈ Q, q = 31 := by
        intro q hq
        have hq_dvd : q ∣ 31 := by rw [← hDQ]; exact mem_dvd_D hq
        exact (hQ.2 q hq).eq_of_dvd isPrime_31 hq_dvd
      match hQ_eq : Q with
      | [] => simp at hQ_ge2
      | [_] => simp at hQ_ge2
      | q₁ :: q₂ :: _ =>
        have h1 : q₁ = 31 := hQ_sub q₁ (by simp)
        have h2 : q₂ = 31 := hQ_sub q₂ (by simp)
        have hnd := hQ.1
        rw [List.nodup_cons] at hnd
        exact hnd.1 (by simp [h1, h2])
    | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hS_len
  · omega

/-- Every solution `(P, Q)` satisfies `|P| + |Q| ≥ 6`. -/
theorem total_card_ge_six_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    6 ≤ P.length + Q.length := by
  have h2 := card_ge_two_of_solution h
  rcases strict_ordering_of_solution h with ⟨hgt, _⟩ | ⟨_, hgt⟩
  · have h4 := card_ge_four_of_solution_gt h hgt
    omega
  · have h4 := card_ge_four_of_solution_gt (isErdos307Solution_symm h) hgt
    omega

/-! ### Exact 2-adic and Parity Obstructions -/

/-- If `2 ∉ P`, then `D(P)` is odd. -/
theorem D_mod_two_of_not_mem_two {P : List Nat} (hP : IsPrimeSet P) (h2 : 2 ∉ P) :
    D P % 2 = 1 := by
  induction P with
  | nil => simp [D]
  | cons p ps ih =>
    have hp_ne2 : p ≠ 2 := fun heq => h2 (by simp [heq])
    have hp_odd : p % 2 = 1 := hP.head.odd_of_ne_two hp_ne2
    have hps_not2 : 2 ∉ ps := fun hmem => h2 (List.mem_cons_of_mem p hmem)
    have hps_odd : D ps % 2 = 1 := ih hP.tail hps_not2
    simp only [D_cons]
    rw [Nat.mul_mod, hp_odd, hps_odd]

/-- If `2 ∉ P`, then `A(P) ≡ |P| (mod 2)`. -/
theorem A_mod_two_of_not_mem_two {P : List Nat} (hP : IsPrimeSet P) (h2 : 2 ∉ P) :
    A P % 2 = P.length % 2 := by
  induction P with
  | nil => simp [A]
  | cons p ps ih =>
    have hp_ne2 : p ≠ 2 := fun heq => h2 (by simp [heq])
    have hp_odd : p % 2 = 1 := hP.head.odd_of_ne_two hp_ne2
    have hps_not2 : 2 ∉ ps := fun hmem => h2 (List.mem_cons_of_mem p hmem)
    have hDps_odd : D ps % 2 = 1 := D_mod_two_of_not_mem_two hP.tail hps_not2
    have hAps : A ps % 2 = ps.length % 2 := ih hP.tail hps_not2
    simp only [A_cons, List.length_cons]
    rw [Nat.add_mod, Nat.mul_mod, hDps_odd, hp_odd, hAps]
    omega

/-- If `2 ∈ P`, then `D(P) ≡ 2 (mod 4)` (i.e., `2 ∣ D(P)` and `4 ∤ D(P)`). -/
theorem D_mod_four_of_mem_two {P : List Nat} (hP : IsPrimeSet P) (h2 : 2 ∈ P) :
    D P % 4 = 2 := by
  have hdvd2 : 2 ∣ D P := mem_dvd_D h2
  have hndvd4 : ¬ (4 ∣ D P) := by
    simpa using hP.squarefree_D IsPrime.two
  omega

/-- If `2 ∉ Q`, then `A(Q) ≡ D(Q) * (∑_{q ∈ Q} q) (mod 4)`. -/
theorem A_mod_four_eq_D_mul_sum {Q : List Nat} (hQ : IsPrimeSet Q) (h2 : 2 ∉ Q) :
    A Q % 4 = (D Q * Q.sum) % 4 := by
  induction Q with
  | nil => simp [A, D]
  | cons q qs ih =>
    have hq_ne2 : q ≠ 2 := fun heq => h2 (by simp [heq])
    have hq_odd : q % 2 = 1 := hQ.head.odd_of_ne_two hq_ne2
    have hqs_not2 : 2 ∉ qs := fun hmem => h2 (List.mem_cons_of_mem q hmem)
    have hih : A qs % 4 = (D qs * qs.sum) % 4 := ih hQ.tail hqs_not2
    have hq_sq : (q * q) % 4 = 1 := by
      have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
      rw [Nat.mul_mod]
      rcases hq4 with h | h <;> rw [h]
    simp only [A_cons, D_cons, List.sum_cons]
    have hexp : q * D qs * (q + qs.sum) = q * q * D qs + q * (D qs * qs.sum) := by
      rw [Nat.mul_add]
      have h1 : q * D qs * q = q * q * D qs := by
        rw [Nat.mul_assoc, Nat.mul_comm (D qs) q, ← Nat.mul_assoc]
      have h2 : q * D qs * qs.sum = q * (D qs * qs.sum) := Nat.mul_assoc _ _ _
      rw [h1, h2]
    rw [hexp, Nat.add_mod (D qs) (q * A qs), Nat.add_mod (q * q * D qs) (q * (D qs * qs.sum))]
    have hleft : (q * q * D qs) % 4 = D qs % 4 := by
      rw [Nat.mul_mod, hq_sq, Nat.one_mul, Nat.mod_mod]
    have hright : (q * (D qs * qs.sum)) % 4 = (q * A qs) % 4 := by
      rw [Nat.mul_mod, ← hih, ← Nat.mul_mod]
    rw [hleft, hright]

/-- Number of elements of `L` congruent to `r (mod 4)`. -/
def countMod4 (r : Nat) (L : List Nat) : Nat :=
  (L.filter (fun q => q % 4 == r)).length

theorem sum_mod_four_eq_counts {Q : List Nat} (hQ : IsPrimeSet Q) (h2 : 2 ∉ Q) :
    Q.sum % 4 = (countMod4 1 Q + 3 * countMod4 3 Q) % 4 := by
  induction Q with
  | nil => simp [countMod4]
  | cons q qs ih =>
    have hq_ne2 : q ≠ 2 := fun heq => h2 (by simp [heq])
    have hq_odd : q % 2 = 1 := hQ.head.odd_of_ne_two hq_ne2
    have hqs_not2 : 2 ∉ qs := fun hmem => h2 (List.mem_cons_of_mem q hmem)
    have hih := ih hQ.tail hqs_not2
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hq4 with h1 | h3
    · simp only [List.sum_cons, countMod4, List.filter_cons, h1, beq_self_eq_true,
        show (1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hih ⊢
      omega
    · simp only [List.sum_cons, countMod4, List.filter_cons, h3, beq_self_eq_true,
        show (3 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte, List.length_cons] at hih ⊢
      omega

theorem length_eq_countMod4_sum {Q : List Nat} (hQ : IsPrimeSet Q) (h2 : 2 ∉ Q) :
    Q.length = countMod4 1 Q + countMod4 3 Q := by
  induction Q with
  | nil => simp [countMod4]
  | cons q qs ih =>
    have hq_ne2 : q ≠ 2 := fun heq => h2 (by simp [heq])
    have hq_odd : q % 2 = 1 := hQ.head.odd_of_ne_two hq_ne2
    have hqs_not2 : 2 ∉ qs := fun hmem => h2 (List.mem_cons_of_mem q hmem)
    have hih := ih hQ.tail hqs_not2
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    rcases hq4 with h1 | h3
    · simp only [List.length_cons, countMod4, List.filter_cons, h1, beq_self_eq_true,
        show (1 == 3) = false by decide, Bool.false_eq_true, ↓reduceIte] at hih ⊢
      omega
    · simp only [List.length_cons, countMod4, List.filter_cons, h3, beq_self_eq_true,
        show (3 == 1) = false by decide, Bool.false_eq_true, ↓reduceIte] at hih ⊢
      omega

theorem D_mod_four_eq_counts {Q : List Nat} (hQ : IsPrimeSet Q) (h2 : 2 ∉ Q) :
    D Q % 4 = (1 + 2 * countMod4 3 Q) % 4 := by
  induction Q with
  | nil => simp [D, countMod4]
  | cons q qs ih =>
    have hq_ne2 : q ≠ 2 := fun heq => h2 (by simp [heq])
    have hq_odd : q % 2 = 1 := hQ.head.odd_of_ne_two hq_ne2
    have hqs_not2 : 2 ∉ qs := fun hmem => h2 (List.mem_cons_of_mem q hmem)
    have hih := ih hQ.tail hqs_not2
    have hq4 : q % 4 = 1 ∨ q % 4 = 3 := by omega
    simp only [D_cons]
    rw [Nat.mul_mod, hih]
    rcases hq4 with h1 | h3
    · rw [h1]
      simp only [countMod4, List.filter_cons, h1, show (1 == 3) = false by decide,
        Bool.false_eq_true, ↓reduceIte]
      omega
    · rw [h3]
      simp only [countMod4, List.filter_cons, h3, beq_self_eq_true, ↓reduceIte, List.length_cons]
      omega

/-- Exact Mod-4 Identity for any odd prime set `X`:
    - If `|X|` is odd, `A(X) ≡ |X| (mod 4)`.
    - If `|X|` is even, `A(X) ≡ |X| + 2 * n₃(X) (mod 4)`. -/
theorem A_mod_four_of_odd_prime_set {X : List Nat} (hX : IsPrimeSet X) (h2 : 2 ∉ X) :
    (X.length % 2 = 1 → A X % 4 = X.length % 4) ∧
    (X.length % 2 = 0 → A X % 4 = (X.length + 2 * countMod4 3 X) % 4) := by
  have hA4 := A_mod_four_eq_D_mul_sum hX h2
  have hD4 := D_mod_four_eq_counts hX h2
  have hS4 := sum_mod_four_eq_counts hX h2
  have hlen := length_eq_countMod4_sum hX h2
  rw [Nat.mul_mod, hD4, hS4] at hA4
  have h13 : (1 + 2 * countMod4 3 X) % 4 = 1 ∨ (1 + 2 * countMod4 3 X) % 4 = 3 := by omega
  rcases h13 with h1 | h3
  · rw [h1] at hA4
    constructor <;> intro hpar <;> omega
  · rw [h3] at hA4
    constructor <;> intro hpar <;> omega

/-- **Exact 2-adic Obstruction when `2 ∈ P`**:
    If `(P, Q)` is a solution with `2 ∈ P`, then:
    1. `2 ∉ Q`,
    2. `2 ∣ A(Q)` and `4 ∤ A(Q)` (i.e. `A(Q) % 4 = 2`),
    3. `|Q|` is even (`Q.length % 2 = 0`),
    4. `∑_{q ∈ Q} q ≡ 2 (mod 4)` (equivalently `countMod4 1 Q + 3 * countMod4 3 Q ≡ 2 (mod 4)`). -/
theorem two_mem_P_obstruction {P Q : List Nat} (h : IsErdos307Solution P Q) (h2 : 2 ∈ P) :
    2 ∉ Q ∧ (2 ∣ A Q ∧ ¬ (4 ∣ A Q)) ∧ Q.length % 2 = 0 ∧
      Q.sum % 4 = 2 ∧ (countMod4 1 Q + 3 * countMod4 3 Q) % 4 = 2 := by
  have h2Q : 2 ∉ Q := disjoint_of_solution h 2 h2
  have hdual := duality_of_solution h
  have hAQ4 : A Q % 4 = 2 := by
    rw [hdual.2]
    exact D_mod_four_of_mem_two h.1 h2
  have hdvd2 : 2 ∣ A Q := by omega
  have hndvd4 : ¬ (4 ∣ A Q) := by omega
  have hlen : Q.length % 2 = 0 := by
    have hpar := A_mod_two_of_not_mem_two h.2.1 h2Q
    omega
  have hDQ_odd : D Q % 2 = 1 := D_mod_two_of_not_mem_two h.2.1 h2Q
  have hprod : (D Q * Q.sum) % 4 = 2 := by
    rw [← A_mod_four_eq_D_mul_sum h.2.1 h2Q]
    exact hAQ4
  have hQsum : Q.sum % 4 = 2 := by
    rw [Nat.mul_mod] at hprod
    have hDQ4 : D Q % 4 = 1 ∨ D Q % 4 = 3 := by omega
    rcases hDQ4 with hd | hd <;> rw [hd] at hprod <;> omega
  have hcounts : (countMod4 1 Q + 3 * countMod4 3 Q) % 4 = 2 := by
    rw [← sum_mod_four_eq_counts h.2.1 h2Q]
    exact hQsum
  exact ⟨h2Q, ⟨hdvd2, hndvd4⟩, hlen, hQsum, hcounts⟩

/-- Corollary for `|Q| = 2` with `2 ∈ P`: the two odd primes in `Q` must be congruent mod 4. -/
theorem pair_Q_mod_four_of_two_mem_P {P : List Nat} {q₁ q₂ : Nat}
    (h : IsErdos307Solution P [q₁, q₂]) (h2 : 2 ∈ P) :
    q₁ % 4 = q₂ % 4 := by
  have hobs := two_mem_P_obstruction h h2
  have h2Q := hobs.1
  have hsum := hobs.2.2.2.1
  have hq1_odd : q₁ % 2 = 1 := (h.2.1.2 q₁ (by simp)).odd_of_ne_two (fun heq => h2Q (by simp [heq]))
  have hq2_odd : q₂ % 2 = 1 := (h.2.1.2 q₂ (by simp)).odd_of_ne_two (fun heq => h2Q (by simp [heq]))
  simp only [List.sum_cons, List.sum_nil, Nat.add_zero] at hsum
  omega

/-- **Exact Parity Obstruction when `2 ∉ P` and `2 ∉ Q`**:
    Both `|P|` and `|Q|` must be odd, and both `|P| ≥ 3` and `|Q| ≥ 3`. -/
theorem both_odd_obstruction {P Q : List Nat} (h : IsErdos307Solution P Q)
    (h2P : 2 ∉ P) (h2Q : 2 ∉ Q) :
    P.length % 2 = 1 ∧ Q.length % 2 = 1 ∧ 3 ≤ P.length ∧ 3 ≤ Q.length := by
  have hdual := duality_of_solution h
  have hDP_odd : D P % 2 = 1 := D_mod_two_of_not_mem_two h.1 h2P
  have hDQ_odd : D Q % 2 = 1 := D_mod_two_of_not_mem_two h.2.1 h2Q
  have hPlen_odd : P.length % 2 = 1 := by
    rw [← A_mod_two_of_not_mem_two h.1 h2P, hdual.1]
    exact hDQ_odd
  have hQlen_odd : Q.length % 2 = 1 := by
    rw [← A_mod_two_of_not_mem_two h.2.1 h2Q, hdual.2]
    exact hDP_odd
  have hge2 := card_ge_two_of_solution h
  exact ⟨hPlen_odd, hQlen_odd, by omega, by omega⟩

/-- **Exact Mod-4 Count Laws when `2 ∈ P`**:
    For `P' = P.erase 2`, we have:
    1. `n₃(Q) ≡ |Q|/2 + 1 (mod 2)`, and
    2. `n₁(P') ≡ n₃(Q) (mod 2)`. -/
theorem two_mem_P_mod_four_counts {P Q : List Nat} (h : IsErdos307Solution P Q) (h2 : 2 ∈ P) :
    countMod4 3 Q % 2 = (Q.length / 2 + 1) % 2 ∧
    countMod4 1 (P.erase 2) % 2 = countMod4 3 Q % 2 := by
  have hobs := two_mem_P_obstruction h h2
  have h2Q : 2 ∉ Q := hobs.1
  have hQeven : Q.length % 2 = 0 := hobs.2.2.1
  have hQcounts : (countMod4 1 Q + 3 * countMod4 3 Q) % 4 = 2 := hobs.2.2.2.2
  have hQlen : Q.length = countMod4 1 Q + countMod4 3 Q := length_eq_countMod4_sum h.2.1 h2Q
  have hfirst : countMod4 3 Q % 2 = (Q.length / 2 + 1) % 2 := by omega
  let P' := P.erase 2
  have hperm : P.Perm (2 :: P') := List.perm_cons_erase h2
  have hnd_cons : (2 :: P').Nodup := hperm.nodup_iff.mp h.1.1
  have h2_not_P' : 2 ∉ P' := (List.nodup_cons.mp hnd_cons).1
  have hP'_ps : IsPrimeSet P' :=
    ⟨(List.nodup_cons.mp hnd_cons).2,
     fun p hp => h.1.2 p (hperm.symm.subset (List.mem_cons_of_mem 2 hp))⟩
  have hDQ_eq : D Q = D P' + 2 * A P' := by
    rw [← (duality_of_solution h).1, A_perm hperm]; rfl
  have hDQ4 := D_mod_four_eq_counts h.2.1 h2Q
  have hDP'4 := D_mod_four_eq_counts hP'_ps h2_not_P'
  have hAP'2 := A_mod_two_of_not_mem_two hP'_ps h2_not_P'
  have hP'len := length_eq_countMod4_sum hP'_ps h2_not_P'
  have hmod : D Q % 4 = (D P' + 2 * A P') % 4 := by rw [hDQ_eq]
  rw [hDQ4] at hmod
  have hsecond : countMod4 1 P' % 2 = countMod4 3 Q % 2 := by
    have h1 : (D P' + 2 * A P') % 4 = (D P' % 4 + 2 * (A P' % 2)) % 4 := by omega
    rw [h1, hDP'4, hAP'2, hP'len] at hmod
    omega
  exact ⟨hfirst, hsecond⟩

/-- **Exact Mod-4 Count Laws when `2 ∉ P` and `2 ∉ Q`**:
    `n₃(Q) ≡ (|P| - 1)/2 (mod 2)` and `n₃(P) ≡ (|Q| - 1)/2 (mod 2)`. -/
theorem both_odd_mod_four_counts {P Q : List Nat} (h : IsErdos307Solution P Q)
    (h2P : 2 ∉ P) (h2Q : 2 ∉ Q) :
    countMod4 3 Q % 2 = ((P.length - 1) / 2) % 2 ∧
    countMod4 3 P % 2 = ((Q.length - 1) / 2) % 2 := by
  have hodd := both_odd_obstruction h h2P h2Q
  have hdual := duality_of_solution h
  have hAP4 := (A_mod_four_of_odd_prime_set h.1 h2P).1 hodd.1
  have hAQ4 := (A_mod_four_of_odd_prime_set h.2.1 h2Q).1 hodd.2.1
  have hDQ4 := D_mod_four_eq_counts h.2.1 h2Q
  have hDP4 := D_mod_four_eq_counts h.1 h2P
  rw [hdual.1, hDQ4] at hAP4
  rw [hdual.2, hDP4] at hAQ4
  omega

/-! ### Sharp Cardinality Bound for Odd Prime Sets (`|P| ≥ 9` when `2 ∉ P` and `∑ 1/p > 1`) -/

private theorem not_prime_4 : ¬ IsPrime 4 := fun h => by
  rcases h.2 2 ⟨2, rfl⟩ with h1 | h4 <;> omega
private theorem not_prime_6 : ¬ IsPrime 6 := fun h => by
  rcases h.2 2 ⟨3, rfl⟩ with h1 | h6 <;> omega
private theorem not_prime_8 : ¬ IsPrime 8 := fun h => by
  rcases h.2 2 ⟨4, rfl⟩ with h1 | h8 <;> omega
private theorem not_prime_9 : ¬ IsPrime 9 := fun h => by
  rcases h.2 3 ⟨3, rfl⟩ with h1 | h9 <;> omega
private theorem not_prime_10 : ¬ IsPrime 10 := fun h => by
  rcases h.2 2 ⟨5, rfl⟩ with h1 | h10 <;> omega
private theorem not_prime_12 : ¬ IsPrime 12 := fun h => by
  rcases h.2 2 ⟨6, rfl⟩ with h1 | h12 <;> omega
private theorem not_prime_14 : ¬ IsPrime 14 := fun h => by
  rcases h.2 2 ⟨7, rfl⟩ with h1 | h14 <;> omega
private theorem not_prime_15 : ¬ IsPrime 15 := fun h => by
  rcases h.2 3 ⟨5, rfl⟩ with h1 | h15 <;> omega
private theorem not_prime_16 : ¬ IsPrime 16 := fun h => by
  rcases h.2 2 ⟨8, rfl⟩ with h1 | h16 <;> omega
private theorem not_prime_18 : ¬ IsPrime 18 := fun h => by
  rcases h.2 2 ⟨9, rfl⟩ with h1 | h18 <;> omega
private theorem not_prime_20 : ¬ IsPrime 20 := fun h => by
  rcases h.2 2 ⟨10, rfl⟩ with h1 | h20 <;> omega
private theorem not_prime_21 : ¬ IsPrime 21 := fun h => by
  rcases h.2 3 ⟨7, rfl⟩ with h1 | h21 <;> omega
private theorem not_prime_22 : ¬ IsPrime 22 := fun h => by
  rcases h.2 2 ⟨11, rfl⟩ with h1 | h22 <;> omega

private theorem next_odd_prime_5 {p : Nat} (hp : IsPrime p) (h : 3 < p) : 5 ≤ p := by
  by_cases h4 : p = 4; · subst h4; exact absurd hp not_prime_4
  · omega
private theorem next_odd_prime_7 {p : Nat} (hp : IsPrime p) (h : 5 < p) : 7 ≤ p := by
  by_cases h6 : p = 6; · subst h6; exact absurd hp not_prime_6
  · omega
private theorem next_odd_prime_11 {p : Nat} (hp : IsPrime p) (h : 7 < p) : 11 ≤ p := by
  by_cases h8 : p = 8; · subst h8; exact absurd hp not_prime_8
  by_cases h9 : p = 9; · subst h9; exact absurd hp not_prime_9
  by_cases h10 : p = 10; · subst h10; exact absurd hp not_prime_10
  omega
private theorem next_odd_prime_13 {p : Nat} (hp : IsPrime p) (h : 11 < p) : 13 ≤ p := by
  by_cases h12 : p = 12; · subst h12; exact absurd hp not_prime_12
  · omega
private theorem next_odd_prime_17 {p : Nat} (hp : IsPrime p) (h : 13 < p) : 17 ≤ p := by
  by_cases h14 : p = 14; · subst h14; exact absurd hp not_prime_14
  by_cases h15 : p = 15; · subst h15; exact absurd hp not_prime_15
  by_cases h16 : p = 16; · subst h16; exact absurd hp not_prime_16
  omega
private theorem next_odd_prime_19 {p : Nat} (hp : IsPrime p) (h : 17 < p) : 19 ≤ p := by
  by_cases h18 : p = 18; · subst h18; exact absurd hp not_prime_18
  · omega
private theorem next_odd_prime_23 {p : Nat} (hp : IsPrime p) (h : 19 < p) : 23 ≤ p := by
  by_cases h20 : p = 20; · subst h20; exact absurd hp not_prime_20
  by_cases h21 : p = 21; · subst h21; exact absurd hp not_prime_21
  by_cases h22 : p = 22; · subst h22; exact absurd hp not_prime_22
  omega

/-- The 8 smallest odd primes `[3, 5, 7, 11, 13, 17, 19, 23]`. -/
def oddPrimes8 : List Nat := [3, 5, 7, 11, 13, 17, 19, 23]

theorem oddPrimes8_A_lt_D : A oddPrimes8 < D oddPrimes8 := by decide

private theorem sorted_odd_primes_ge_tail :
    ∀ (T : List Nat) (S : List Nat),
      T ∈ [[3, 5, 7, 11, 13, 17, 19, 23],
           [5, 7, 11, 13, 17, 19, 23],
           [7, 11, 13, 17, 19, 23],
           [11, 13, 17, 19, 23],
           [13, 17, 19, 23],
           [17, 19, 23],
           [19, 23],
           [23],
           []] →
      S.length ≤ T.length →
      List.Pairwise (· < ·) S →
      (∀ p ∈ S, IsPrime p ∧ 2 < p) →
      (∀ t, T.head? = some t → ∀ s, S.head? = some s → t ≤ s) →
      ListGe S (T.take S.length)
  | _, [], _, _, _, _, _ => by simp [ListGe.nil]
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | t :: ts, s :: ss, hTmem, hlen, hlt, hpr, hhead => by
    have hts_le : t ≤ s := hhead t rfl s rfl
    simp only [List.length_cons, List.take_succ_cons]
    refine ListGe.cons hts_le ?_
    have hss_len : ss.length ≤ ts.length := by simp only [List.length_cons] at hlen; omega
    have hss_lt : List.Pairwise (· < ·) ss := (List.pairwise_cons.mp hlt).2
    have hss_pr : ∀ p ∈ ss, IsPrime p ∧ 2 < p := fun p hp => hpr p (List.mem_cons_of_mem s hp)
    have hts_mem : ts ∈ [[3, 5, 7, 11, 13, 17, 19, 23],
           [5, 7, 11, 13, 17, 19, 23],
           [7, 11, 13, 17, 19, 23],
           [11, 13, 17, 19, 23],
           [13, 17, 19, 23],
           [17, 19, 23],
           [19, 23],
           [23],
           []] := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
      rcases hTmem with h | h | h | h | h | h | h | h | h <;>
        cases h <;> simp
    have hnext_head : ∀ t', ts.head? = some t' → ∀ s', ss.head? = some s' → t' ≤ s' := by
      intro t' ht' s' hs'
      have hs'_mem : s' ∈ ss := by
        cases ss with
        | nil => cases hs'
        | cons u us => simp at hs'; subst hs'; exact List.mem_cons_self
      have hs_lt_s' : s < s' := (List.pairwise_cons.mp hlt).1 s' hs'_mem
      have hs'_pr : IsPrime s' := (hss_pr s' hs'_mem).1
      have ht_lt_s' : t < s' := Nat.lt_of_le_of_lt hts_le hs_lt_s'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hTmem
      rcases hTmem with h | h | h | h | h | h | h | h | h
      · cases h; simp at ht'; subst ht'; exact next_odd_prime_5 hs'_pr ht_lt_s'
      · cases h; simp at ht'; subst ht'; exact next_odd_prime_7 hs'_pr ht_lt_s'
      · cases h; simp at ht'; subst ht'; exact next_odd_prime_11 hs'_pr ht_lt_s'
      · cases h; simp at ht'; subst ht'; exact next_odd_prime_13 hs'_pr ht_lt_s'
      · cases h; simp at ht'; subst ht'; exact next_odd_prime_17 hs'_pr ht_lt_s'
      · cases h; simp at ht'; subst ht'; exact next_odd_prime_19 hs'_pr ht_lt_s'
      · cases h; simp at ht'; subst ht'; exact next_odd_prime_23 hs'_pr ht_lt_s'
      · cases h; simp at ht'
      · cases h
    exact sorted_odd_primes_ge_tail ts ss hts_mem hss_len hss_lt hss_pr hnext_head

/-- **Sharp Odd-Prime Cardinality Bound**:
    Any prime set `P` with `2 ∉ P` and `∑_{p ∈ P} 1/p > 1` (i.e. `D(P) < A(P)`)
    must contain at least `9` primes (`9 ≤ P.length`). -/
theorem odd_card_ge_nine_of_gt {P : List Nat} (hP : IsPrimeSet P) (h2 : 2 ∉ P)
    (hgt : D P < A P) : 9 ≤ P.length := by
  exact Classical.byContradiction fun hnot => by
    have hle8 : P.length ≤ 8 := by omega
    let S := P.mergeSort (fun a b => decide (a ≤ b))
    have hperm : S.Perm P := List.mergeSort_perm P (fun a b => decide (a ≤ b))
    have hS_len : S.length ≤ 8 := by rw [hperm.length_eq]; exact hle8
    have hS_nd : S.Nodup := hperm.nodup_iff.mpr hP.1
    have hS_sorted : List.Pairwise (fun a b => decide (a ≤ b) = true) S :=
      List.pairwise_mergeSort le_bool_trans le_bool_total P
    have hS_lt : List.Pairwise (· < ·) S := pairwise_lt_of_nodup_le hS_nd hS_sorted
    have hS_pr : ∀ p ∈ S, IsPrime p ∧ 2 < p := by
      intro p hp
      have hpP : p ∈ P := hperm.subset hp
      have hp_pr := hP.2 p hpP
      have hp_ne2 : p ≠ 2 := fun heq => h2 (heq ▸ hpP)
      exact ⟨hp_pr, by have := hp_pr.two_le; omega⟩
    have hhead : ∀ t, oddPrimes8.head? = some t → ∀ s, S.head? = some s → t ≤ s := by
      intro t ht s hs
      simp [oddPrimes8] at ht
      subst ht
      have hs_mem : s ∈ S := List.mem_of_head? hs
      exact (hS_pr s hs_mem).2
    have hge : ListGe S (oddPrimes8.take S.length) :=
      sorted_odd_primes_ge_tail oddPrimes8 S (by simp [oddPrimes8])
        (by simpa [oddPrimes8] using hS_len) hS_lt hS_pr hhead
    have hstep1 : A S * D (oddPrimes8.take S.length) ≤ A (oddPrimes8.take S.length) * D S :=
      A_mul_D_le_of_ge hge
    have hstep2 : A (oddPrimes8.take S.length) * D oddPrimes8 ≤
        A oddPrimes8 * D (oddPrimes8.take S.length) :=
      A_take_le oddPrimes8 S.length
    have hD_take_pos : 0 < D (oddPrimes8.take S.length) := by
      apply D_pos_of_pos
      intro q hq
      have hq8 : q ∈ oddPrimes8 := List.mem_of_mem_take hq
      simp only [oddPrimes8, List.mem_cons, List.not_mem_nil, or_false] at hq8
      omega
    have hDS_pos : 0 < D S := by rw [D_perm hperm]; exact hP.D_pos
    have hD8_pos : 0 < D oddPrimes8 := by decide
    have hcomb : A S * D oddPrimes8 * D (oddPrimes8.take S.length) ≤
        A oddPrimes8 * D S * D (oddPrimes8.take S.length) := by
      calc A S * D oddPrimes8 * D (oddPrimes8.take S.length)
          = (A S * D (oddPrimes8.take S.length)) * D oddPrimes8 := by
              rw [Nat.mul_right_comm]
        _ ≤ (A (oddPrimes8.take S.length) * D S) * D oddPrimes8 :=
              Nat.mul_le_mul_right (D oddPrimes8) hstep1
        _ = (A (oddPrimes8.take S.length) * D oddPrimes8) * D S := by
              rw [Nat.mul_right_comm]
        _ ≤ (A oddPrimes8 * D (oddPrimes8.take S.length)) * D S :=
              Nat.mul_le_mul_right (D S) hstep2
        _ = A oddPrimes8 * D S * D (oddPrimes8.take S.length) := by
              rw [Nat.mul_right_comm]
    have hle_final : A S * D oddPrimes8 ≤ A oddPrimes8 * D S :=
      Nat.le_of_mul_le_mul_right hcomb hD_take_pos
    have hlt_strict : A oddPrimes8 * D S < D oddPrimes8 * D S :=
      Nat.mul_lt_mul_of_pos_right oddPrimes8_A_lt_D hDS_pos
    have hAS_lt : A S * D oddPrimes8 < D S * D oddPrimes8 := by
      rw [Nat.mul_comm (D S) (D oddPrimes8)]
      exact Nat.lt_of_le_of_lt hle_final hlt_strict
    have hAS_lt_DS : A S < D S := Nat.lt_of_mul_lt_mul_right hAS_lt
    rw [A_perm hperm, D_perm hperm] at hAS_lt_DS
    omega

/-- In any odd-only solution (`2 ∉ P` and `2 ∉ Q`), the total number of primes is at least `12`
    (the larger-sum set has `≥ 9` primes and the smaller-sum set has `≥ 3` primes, both odd). -/
theorem odd_only_total_card_ge_twelve {P Q : List Nat} (h : IsErdos307Solution P Q)
    (h2P : 2 ∉ P) (h2Q : 2 ∉ Q) : 12 ≤ P.length + Q.length := by
  have hodd := both_odd_obstruction h h2P h2Q
  rcases strict_ordering_of_solution h with ⟨hgt, _⟩ | ⟨_, hgt⟩
  · have h9 := odd_card_ge_nine_of_gt h.1 h2P hgt
    omega
  · have h9 := odd_card_ge_nine_of_gt h.2.1 h2Q hgt
    omega

/-- If `(P, Q)` is a solution with `2 ∈ Q` and `∑_{p ∈ P} 1/p > 1`, then `|P| ≥ 10` (even and `≥ 9`). -/
theorem card_ge_ten_of_two_mem_Q_gt {P Q : List Nat} (h : IsErdos307Solution P Q)
    (h2Q : 2 ∈ Q) (hgt : D P < A P) : 10 ≤ P.length := by
  have hobs := two_mem_P_obstruction (isErdos307Solution_symm h) h2Q
  have h2P : 2 ∉ P := hobs.1
  have hPeven : P.length % 2 = 0 := hobs.2.2.1
  have hP9 : 9 ≤ P.length := odd_card_ge_nine_of_gt h.1 h2P hgt
  omega

/-- If every `q ∈ Q` satisfies `m ≤ q`, then `m * A(Q) ≤ |Q| * D(Q)`. -/
theorem min_bound_mul_A_le_card_mul_D : ∀ {Q : List Nat} {m : Nat},
    (∀ q ∈ Q, m ≤ q) → m * A Q ≤ Q.length * D Q
  | [], _, _ => by simp
  | q :: qs, m, hm => by
    have hq : m ≤ q := hm q List.mem_cons_self
    have hqs : m * A qs ≤ qs.length * D qs :=
      min_bound_mul_A_le_card_mul_D (fun r hr => hm r (List.mem_cons_of_mem q hr))
    simp only [A_cons, D_cons, List.length_cons]
    have h1 : m * D qs ≤ q * D qs := Nat.mul_le_mul_right (D qs) hq
    have h2 : m * (q * A qs) ≤ qs.length * (q * D qs) := by
      calc m * (q * A qs) = q * (m * A qs) := Nat.mul_left_comm m q (A qs)
        _ ≤ q * (qs.length * D qs) := Nat.mul_le_mul_left q hqs
        _ = qs.length * (q * D qs) := Nat.mul_left_comm q qs.length (D qs)
    calc m * (D qs + q * A qs)
        = m * D qs + m * (q * A qs) := Nat.mul_add _ _ _
      _ ≤ q * D qs + qs.length * (q * D qs) := Nat.add_le_add h1 h2
      _ = (qs.length + 1) * (q * D qs) := by
          rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- In any solution `(P, Q)`, if every `q ∈ Q` satisfies `m ≤ q`, then `m * D(P) ≤ |Q| * A(P)`,
    i.e., `min(Q) ≤ |Q| * ∑_{p ∈ P} 1/p`. -/
theorem min_bound_Q_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) {m : Nat}
    (hm : ∀ q ∈ Q, m ≤ q) : m * D P ≤ Q.length * A P := by
  have hdual := duality_of_solution h
  rw [← hdual.2, hdual.1]
  exact min_bound_mul_A_le_card_mul_D hm

/-- **Pair-`Q` Cardinality Obstruction**:
    In ANY solution `(P, Q)` with `|Q| = 2`, the complementary prime set `P` must have `|P| ≥ 10`
    (regardless of whether `2 ∈ P` or `2 ∈ Q`, and hence `|P| + |Q| ≥ 12`). -/
theorem card_ge_ten_of_pair_Q {P Q : List Nat} (h : IsErdos307Solution P Q)
    (hQ2 : Q.length = 2) : 10 ≤ P.length := by
  have hAQ_lt_DQ : A Q < D Q := by
    have hne := A_ne_D h.2.1
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact hlt
    · have h3 := card_ge_three_of_gt h.2.1 hgt
      omega
  have hDP_lt_AP : D P < A P := by
    rcases strict_ordering_of_solution h with ⟨hgt, _⟩ | ⟨_, hgt⟩
    · exact hgt
    · omega
  by_cases h2Q : 2 ∈ Q
  · exact card_ge_ten_of_two_mem_Q_gt h h2Q hDP_lt_AP
  · have h2P : 2 ∈ P := Classical.byContradiction fun h2P_not => by
      have hodd := both_odd_obstruction h h2P_not h2Q
      omega
    have h3DP_lt_2AP : 3 * D P < 2 * A P := by
      match hQ_eq : Q with
      | [q₁, q₂] =>
        have hdual := duality_of_solution h
        have hQ_ps : IsPrimeSet [q₁, q₂] := h.2.1
        have hq1_pr : IsPrime q₁ := hQ_ps.head
        have hq2_pr : IsPrime q₂ := hQ_ps.tail.head
        have hq1_ne2 : q₁ ≠ 2 := fun heq => h2Q (by simp [heq])
        have hq2_ne2 : q₂ ≠ 2 := fun heq => h2Q (by simp [heq])
        have hq1_odd : q₁ % 2 = 1 := hq1_pr.odd_of_ne_two hq1_ne2
        have hq2_odd : q₂ % 2 = 1 := hq2_pr.odd_of_ne_two hq2_ne2
        have hq1_ge3 : 3 ≤ q₁ := by have := hq1_pr.two_le; omega
        have hq2_ge3 : 3 ≤ q₂ := by have := hq2_pr.two_le; omega
        have hne12 : q₁ ≠ q₂ := fun heq => hQ_ps.not_mem_tail (by simp [heq])
        have hAP_eq : A P = q₁ * q₂ := by
          rw [hdual.1]; simp [D]
        have hDP_eq : D P = q₂ + q₁ := by
          rw [← hdual.2]; simp [A, D]
        rw [hAP_eq, hDP_eq]
        by_cases hq1_3 : q₁ = 3
        · subst hq1_3
          have hq2_5 : 5 ≤ q₂ := by omega
          omega
        · have hq1_5 : 5 ≤ q₁ := by omega
          by_cases hq2_3 : q₂ = 3
          · subst hq2_3
            omega
          · have hq2_5 : 5 ≤ q₂ := by omega
            have h1 : 5 * q₂ ≤ q₁ * q₂ := Nat.mul_le_mul_right q₂ hq1_5
            have h2 : q₁ * 5 ≤ q₁ * q₂ := Nat.mul_le_mul_left q₁ hq2_5
            omega
      | [] | [_] | _ :: _ :: _ :: _ => simp at hQ2
    let P' := P.erase 2
    have hperm : P.Perm (2 :: P') := List.perm_cons_erase h2P
    have hnd_cons : (2 :: P').Nodup := hperm.nodup_iff.mp h.1.1
    have h2_not_P' : 2 ∉ P' := (List.nodup_cons.mp hnd_cons).1
    have hP'_nd : P'.Nodup := (List.nodup_cons.mp hnd_cons).2
    have hP'_pr : ∀ p ∈ P', IsPrime p := fun p hp =>
      h.1.2 p (hperm.symm.subset (List.mem_cons_of_mem 2 hp))
    have hP'_ps : IsPrimeSet P' := ⟨hP'_nd, hP'_pr⟩
    have hAP_eq : A P = D P' + 2 * A P' := by rw [A_perm hperm]; rfl
    have hDP_eq : D P = 2 * D P' := by rw [D_perm hperm]; rfl
    have hDP'_lt_AP' : D P' < A P' := by rw [hAP_eq, hDP_eq] at h3DP_lt_2AP; omega
    have hP'_ge9 : 9 ≤ P'.length := odd_card_ge_nine_of_gt hP'_ps h2_not_P' hDP'_lt_AP'
    have hlen : P.length = P'.length + 1 := by
      have := hperm.length_eq
      simp only [List.length_cons] at this
      exact this
    omega

end Erdos307
