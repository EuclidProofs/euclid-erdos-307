import Erdos307.Obstructions

namespace Erdos307

/-! ### Append Identities and AM-GM Sum Bound `S(P) + S(Q) > 2` -/

theorem D_append (P Q : List Nat) : D (P ++ Q) = D P * D Q := by
  induction P with
  | nil => simp [D]
  | cons p ps ih =>
    simp only [List.cons_append, D_cons, ih, Nat.mul_assoc]

theorem A_append (P Q : List Nat) : A (P ++ Q) = A P * D Q + D P * A Q := by
  induction P with
  | nil => simp [A, D]
  | cons p ps ih =>
    simp only [List.cons_append, A_cons, D_cons, D_append, ih]
    rw [Nat.add_mul, Nat.mul_add, Nat.mul_assoc, Nat.mul_assoc, Nat.add_assoc]

/-- For any solution `(P, Q)`, the disjoint union `P ++ Q` is itself a valid finite prime set. -/
theorem union_isPrimeSet_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    IsPrimeSet (P ++ Q) := by
  refine ⟨?_, ?_⟩
  · rw [List.nodup_append]
    exact ⟨h.1.1, h.2.1.1, fun a ha b hb heq => disjoint_of_solution h a ha (heq ▸ hb)⟩
  · intro r hr
    rcases List.mem_append.mp hr with hP | hQ
    · exact h.1.2 r hP
    · exact h.2.1.2 r hQ

private theorem two_mul_lt_sq_add_sq {x y : Nat} (hne : x ≠ y) :
    2 * (x * y) < x * x + y * y := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hlt
    -- y = x + k + 1
    rw [hk]
    have h1 : x * (x + k + 1) = x * x + x * k + x := by
      rw [Nat.mul_add, Nat.mul_add, Nat.mul_one]
    have h2 : (x + k + 1) * (x + k + 1) =
        x * x + 2 * (x * k) + 2 * x + k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.one_mul, Nat.mul_one, Nat.mul_comm k x]
      omega
    omega
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt hgt
    rw [hk]
    have h1 : (y + k + 1) * y = y * y + k * y + y := by
      rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
    have h2 : (y + k + 1) * (y + k + 1) =
        y * y + 2 * (k * y) + 2 * y + k * k + 2 * k + 1 := by
      rw [Nat.add_mul, Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add,
          Nat.one_mul, Nat.mul_one, Nat.mul_comm y k]
      omega
    omega

/-- **AM-GM Sum Bound for Erdős #307**:
    In any solution `(P, Q)`, `∑_{r ∈ P ∪ Q} 1/r = S(P) + S(Q) > 2`,
    expressed exactly in integer arithmetic as `2 * D(P ++ Q) < A(P ++ Q)`. -/
theorem am_gm_sum_gt_two {P Q : List Nat} (h : IsErdos307Solution P Q) :
    2 * D (P ++ Q) < A (P ++ Q) := by
  have hdual := duality_of_solution h
  have hne : D P ≠ D Q := by
    intro heq
    have hAP_eq : A P = D P := by rw [hdual.1, heq]
    exact A_ne_D h.1 hAP_eq
  rw [D_append, A_append, hdual.1, hdual.2]
  have hsq : 2 * (D P * D Q) < D P * D P + D Q * D Q := two_mul_lt_sq_add_sq hne
  omega

/-! ### Sound Composite Witness and Consecutive-Prime Dominance -/

/-- Structurally recursive bounded trial division: returns `true` if some `m ∈ [d, d + fuel)`
    satisfies `m < n` and `m ∣ n`. -/
def hasDivisorFrom (n d : Nat) : Nat → Bool
  | 0 => false
  | fuel + 1 =>
    if d < n && n % d == 0 then true
    else hasDivisorFrom n (d + 1) fuel

/-- Sound composite witness for all composite integers `n < 289` (`17^2 = 289`). -/
def isCompositeWitness (n : Nat) : Bool :=
  decide (n < 2) || hasDivisorFrom n 2 17

private theorem hasDivisorFrom_sound {n : Nat} :
    ∀ {d fuel : Nat}, 2 ≤ d → hasDivisorFrom n d fuel = true →
      ∃ m : Nat, 2 ≤ m ∧ m < n ∧ m ∣ n
  | _, 0, _, h => by simp [hasDivisorFrom] at h
  | d, fuel + 1, hd2, h => by
    simp only [hasDivisorFrom] at h
    split at h
    · rename_i hcond
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hcond
      exact ⟨d, hd2, hcond.1, Nat.dvd_of_mod_eq_zero hcond.2⟩
    · exact hasDivisorFrom_sound (by omega) h

theorem not_prime_of_isCompositeWitness {n : Nat} (h : isCompositeWitness n = true) :
    ¬ IsPrime n := by
  simp only [isCompositeWitness, Bool.or_eq_true, decide_eq_true_eq] at h
  intro hpr
  rcases h with hlt2 | hdiv
  · have := hpr.two_le; omega
  · rcases hasDivisorFrom_sound (by omega) hdiv with ⟨m, hm2, hmlt, hmdvd⟩
    rcases hpr.2 m hmdvd with h1 | heq <;> omega

/-- Checks that every integer strictly between `lo` and `hi` is witnessed composite. -/
def allCompositeBetween (lo hi : Nat) : Bool :=
  (List.range (hi - lo - 1)).all (fun i => isCompositeWitness (lo + 1 + i))

theorem not_prime_between_of_allComposite {lo hi n : Nat}
    (h : allCompositeBetween lo hi = true) (hlo : lo < n) (hhi : n < hi) : ¬ IsPrime n := by
  simp only [allCompositeBetween, List.all_eq_true, List.mem_range] at h
  have hi_idx : n - lo - 1 < hi - lo - 1 := by omega
  have hw := h (n - lo - 1) hi_idx
  have heq : lo + 1 + (n - lo - 1) = n := by omega
  rw [heq] at hw
  exact not_prime_of_isCompositeWitness hw

/-- Checks that a list is strictly increasing with no primes missing between consecutive entries. -/
def isConsecutivePrimes : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest =>
    decide (a < b) && allCompositeBetween a b && isConsecutivePrimes (b :: rest)

theorem listGe_of_consecutive_primes :
    ∀ (T S : List Nat),
      isConsecutivePrimes T = true →
      S.length ≤ T.length →
      List.Pairwise (· < ·) S →
      (∀ p ∈ S, IsPrime p) →
      (∀ t, T.head? = some t → ∀ s, S.head? = some s → t ≤ s) →
      ListGe S (T.take S.length)
  | _, [], _, _, _, _, _ => by simp [ListGe.nil]
  | [], _ :: _, _, hlen, _, _, _ => by simp at hlen
  | t :: ts, s :: ss, hcons, hlen, hlt, hpr, hhead => by
    have hts_le : t ≤ s := hhead t rfl s rfl
    simp only [List.length_cons, List.take_succ_cons]
    refine ListGe.cons hts_le ?_
    have hss_len : ss.length ≤ ts.length := by simp only [List.length_cons] at hlen; omega
    have hss_lt : List.Pairwise (· < ·) ss := (List.pairwise_cons.mp hlt).2
    have hss_pr : ∀ p ∈ ss, IsPrime p := fun p hp => hpr p (List.mem_cons_of_mem s hp)
    cases ts with
    | nil =>
      cases ss with
      | nil => simp [ListGe.nil]
      | cons _ _ => simp at hss_len
    | cons t' ts' =>
      simp only [isConsecutivePrimes, Bool.and_eq_true, decide_eq_true_eq] at hcons
      have hgap : allCompositeBetween t t' = true := hcons.1.2
      have hts_cons : isConsecutivePrimes (t' :: ts') = true := hcons.2
      have hnext_head : ∀ u, (t' :: ts').head? = some u → ∀ s', ss.head? = some s' → u ≤ s' := by
        intro u hu s' hs'
        simp at hu
        subst hu
        have hs'_mem : s' ∈ ss := List.mem_of_head? hs'
        have hs_lt_s' : s < s' := (List.pairwise_cons.mp hlt).1 s' hs'_mem
        have ht_lt_s' : t < s' := Nat.lt_of_le_of_lt hts_le hs_lt_s'
        have hs'_pr : IsPrime s' := hss_pr s' hs'_mem
        exact Classical.byContradiction fun hnot =>
          not_prime_between_of_allComposite hgap ht_lt_s' (by omega) hs'_pr
      exact listGe_of_consecutive_primes (t' :: ts') ss hts_cons hss_len hss_lt hss_pr hnext_head

theorem D_le_of_listGe : ∀ {S T : List Nat}, ListGe S T → D T ≤ D S
  | [], [], .nil => Nat.le_refl 1
  | _ :: _, _ :: _, .cons hts htail => Nat.mul_le_mul hts (D_le_of_listGe htail)

theorem D_take_le_D (L : List Nat) (k : Nat) (hpos : ∀ p ∈ L, 0 < p) :
    D (L.take k) ≤ D L := by
  have hsplit : L.take k ++ L.drop k = L := List.take_append_drop k L
  have hDdrop_pos : 0 < D (L.drop k) :=
    D_pos_of_pos (fun q hq => hpos q (List.mem_of_mem_drop hq))
  calc D (L.take k) = D (L.take k) * 1 := (Nat.mul_one _).symm
    _ ≤ D (L.take k) * D (L.drop k) := Nat.mul_le_mul_left _ hDdrop_pos
    _ = D (L.take k ++ L.drop k) := (D_append _ _).symm
    _ = D L := by rw [hsplit]

/-! ### Exact 58-Prime Cutoff (`|P| + |Q| ≥ 59`, `max(P ∪ Q) ≥ 277`, `D_P D_Q ≥ 277#`) -/

/-- The first 58 primes, ending at `271`, whose reciprocal sum is `≈ 1.99874 < 2`. -/
def primes58 : List Nat :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
   73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151,
   157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233,
   239, 241, 251, 257, 263, 269, 271]

/-- The first 59 primes, ending at `277`; `D(primes59) = 277# ≈ 8.77 × 10^{112}`. -/
def primes59 : List Nat := primes58 ++ [277]

theorem primes58_length : primes58.length = 58 := by decide
theorem primes59_length : primes59.length = 59 := by decide
theorem primes58_A_lt_two_D : A primes58 < 2 * D primes58 := by decide
theorem primes58_consecutive : isConsecutivePrimes primes58 = true := by decide
theorem primes59_consecutive : isConsecutivePrimes primes59 = true := by decide
theorem primes58_all_pos : ∀ p ∈ primes58, 0 < p := by decide

private theorem le_bool_trans' (a b c : Nat) (h1 : decide (a ≤ b) = true) (h2 : decide (b ≤ c) = true) :
    decide (a ≤ c) = true := by
  simp_all; omega

private theorem le_bool_total' (a b : Nat) : (decide (a ≤ b) || decide (b ≤ a)) = true := by
  by_cases h : a ≤ b
  · simp [h]
  · have : b ≤ a := by omega
    simp [this]

private theorem pairwise_lt_of_nodup_le' : ∀ {L : List Nat},
    L.Nodup → List.Pairwise (fun a b => decide (a ≤ b) = true) L → List.Pairwise (· < ·) L
  | [], _, _ => .nil
  | x :: xs, hnd, hle => by
    rw [List.nodup_cons] at hnd
    rw [List.pairwise_cons] at hle ⊢
    refine ⟨fun y hy => ?_, pairwise_lt_of_nodup_le' hnd.2 hle.2⟩
    have hle_xy : x ≤ y := by simpa using hle.1 y hy
    have hne : x ≠ y := fun heq => hnd.1 (by simpa [heq] using hy)
    omega

/-- Any finite prime set `U` with `|U| ≤ 58` satisfies `∑_{p ∈ U} 1/p < 2` (`A(U) < 2 * D(U)`). -/
theorem primeSet_A_lt_two_D_of_card_le_58 {U : List Nat} (hU : IsPrimeSet U)
    (hlen : U.length ≤ 58) : A U < 2 * D U := by
  let S := U.mergeSort (fun a b => decide (a ≤ b))
  have hperm : S.Perm U := List.mergeSort_perm U (fun a b => decide (a ≤ b))
  have hS_len : S.length ≤ primes58.length := by
    rw [hperm.length_eq, primes58_length]; exact hlen
  have hS_nd : S.Nodup := hperm.nodup_iff.mpr hU.1
  have hS_sorted : List.Pairwise (fun a b => decide (a ≤ b) = true) S :=
    List.pairwise_mergeSort le_bool_trans' le_bool_total' U
  have hS_lt : List.Pairwise (· < ·) S := pairwise_lt_of_nodup_le' hS_nd hS_sorted
  have hS_pr : ∀ p ∈ S, IsPrime p := fun p hp => hU.2 p (hperm.subset hp)
  have hhead : ∀ t, primes58.head? = some t → ∀ s, S.head? = some s → t ≤ s := by
    intro t ht s hs
    simp [primes58] at ht
    subst ht
    exact (hS_pr s (List.mem_of_head? hs)).two_le
  have hge : ListGe S (primes58.take S.length) :=
    listGe_of_consecutive_primes primes58 S primes58_consecutive hS_len hS_lt hS_pr hhead
  have hstep1 : A S * D (primes58.take S.length) ≤ A (primes58.take S.length) * D S :=
    A_mul_D_le_of_ge hge
  have hstep2 : A (primes58.take S.length) * D primes58 ≤
      A primes58 * D (primes58.take S.length) :=
    A_take_le primes58 S.length
  have hD_take_pos : 0 < D (primes58.take S.length) :=
    D_pos_of_pos (fun q hq => primes58_all_pos q (List.mem_of_mem_take hq))
  have hDS_pos : 0 < D S := by rw [D_perm hperm]; exact hU.D_pos
  have hcomb : A S * D primes58 * D (primes58.take S.length) ≤
      A primes58 * D S * D (primes58.take S.length) := by
    calc A S * D primes58 * D (primes58.take S.length)
        = (A S * D (primes58.take S.length)) * D primes58 := by rw [Nat.mul_right_comm]
      _ ≤ (A (primes58.take S.length) * D S) * D primes58 :=
            Nat.mul_le_mul_right (D primes58) hstep1
      _ = (A (primes58.take S.length) * D primes58) * D S := by rw [Nat.mul_right_comm]
      _ ≤ (A primes58 * D (primes58.take S.length)) * D S :=
            Nat.mul_le_mul_right (D S) hstep2
      _ = A primes58 * D S * D (primes58.take S.length) := by rw [Nat.mul_right_comm]
  have hle_final : A S * D primes58 ≤ A primes58 * D S :=
    Nat.le_of_mul_le_mul_right hcomb hD_take_pos
  have hlt_strict : A primes58 * D S < (2 * D primes58) * D S :=
    Nat.mul_lt_mul_of_pos_right primes58_A_lt_two_D hDS_pos
  have hAS_lt : A S * D primes58 < (2 * D S) * D primes58 := by
    have hrearr : (2 * D primes58) * D S = (2 * D S) * D primes58 := by
      rw [Nat.mul_right_comm]
    rw [← hrearr]
    exact Nat.lt_of_le_of_lt hle_final hlt_strict
  have hAS_lt_2DS : A S < 2 * D S := Nat.lt_of_mul_lt_mul_right hAS_lt
  rw [A_perm hperm, D_perm hperm] at hAS_lt_2DS
  exact hAS_lt_2DS

/-- **59-Prime Total Cardinality Theorem**:
    EVERY solution `(P, Q)` to Erdős Problem #307 satisfies `|P| + |Q| ≥ 59`. -/
theorem total_card_ge_59_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    59 ≤ P.length + Q.length := by
  have hU := union_isPrimeSet_of_solution h
  have hgt := am_gm_sum_gt_two h
  exact Classical.byContradiction fun hnot => by
    have hle58 : (P ++ Q).length ≤ 58 := by simp only [List.length_append]; omega
    have hlt := primeSet_A_lt_two_D_of_card_le_58 hU hle58
    omega

private theorem listGe_last_ge : ∀ {S T : List Nat} {x y : Nat},
    ListGe S T → S.getLast? = some x → T.getLast? = some y → y ≤ x
  | [], [], _, _, .nil, hx, _ => by simp at hx
  | [s], [t], x, y, .cons hts .nil, hx, hy => by
    simp at hx hy; subst hx; subst hy; exact hts
  | _ :: s₂ :: ss, _ :: t₂ :: tt, x, y, .cons _ htail, hx, hy => by
    simp only [List.getLast?_cons_cons] at hx hy
    exact listGe_last_ge htail hx hy

private theorem primes59_getLast : primes59.getLast? = some 277 := by decide

private theorem sorted_union_ge_primes59 {P Q : List Nat} (h : IsErdos307Solution P Q) :
    let U := P ++ Q
    let S := U.mergeSort (fun a b => decide (a ≤ b))
    ListGe (S.take 59) primes59 := by
  intro U S
  have hU := union_isPrimeSet_of_solution h
  have h59 : 59 ≤ U.length := by
    have := total_card_ge_59_of_solution h
    simpa [U, List.length_append] using this
  have hperm : S.Perm U := List.mergeSort_perm U (fun a b => decide (a ≤ b))
  have hS_len59 : 59 ≤ S.length := by rw [hperm.length_eq]; exact h59
  have hS_nd : S.Nodup := hperm.nodup_iff.mpr hU.1
  have hS_sorted : List.Pairwise (fun a b => decide (a ≤ b) = true) S :=
    List.pairwise_mergeSort le_bool_trans' le_bool_total' U
  have hS_lt : List.Pairwise (· < ·) S := pairwise_lt_of_nodup_le' hS_nd hS_sorted
  have hT_len : (S.take 59).length = 59 := List.length_take_of_le hS_len59
  have hT_lt : List.Pairwise (· < ·) (S.take 59) := hS_lt.sublist (List.take_sublist 59 S)
  have hT_pr : ∀ p ∈ S.take 59, IsPrime p := fun p hp =>
    hU.2 p (hperm.subset (List.mem_of_mem_take hp))
  have hhead : ∀ t, primes59.head? = some t → ∀ s, (S.take 59).head? = some s → t ≤ s := by
    intro t ht s hs
    simp [primes59, primes58] at ht
    subst ht
    exact (hT_pr s (List.mem_of_head? hs)).two_le
  have hge := listGe_of_consecutive_primes primes59 (S.take 59) primes59_consecutive
    (by rw [hT_len, primes59_length]; exact Nat.le_refl 59) hT_lt hT_pr hhead
  have htake_eq : primes59.take (S.take 59).length = primes59 := by
    rw [hT_len, ← primes59_length, List.take_length]
  rwa [htake_eq] at hge

/-- **Maximum Prime Lower Bound**:
    EVERY solution `(P, Q)` to Erdős #307 contains at least one prime `r ≥ 277`. -/
theorem max_prime_ge_277_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    ∃ r ∈ P ++ Q, 277 ≤ r := by
  let U := P ++ Q
  let S := U.mergeSort (fun a b => decide (a ≤ b))
  have hperm : S.Perm U := List.mergeSort_perm U (fun a b => decide (a ≤ b))
  have hge : ListGe (S.take 59) primes59 := sorted_union_ge_primes59 h
  have h59 : 59 ≤ S.length := by
    rw [hperm.length_eq]
    have := total_card_ge_59_of_solution h
    simpa [U, List.length_append] using this
  have hne : S.take 59 ≠ [] := by
    intro hnil
    have hlen : (S.take 59).length = 59 := List.length_take_of_le h59
    rw [hnil] at hlen
    simp at hlen
  obtain ⟨r, hr_last⟩ : ∃ r, (S.take 59).getLast? = some r := by
    cases hgl : (S.take 59).getLast? with
    | none => exact absurd (List.getLast?_eq_none_iff.mp hgl) hne
    | some r => exact ⟨r, rfl⟩
  have hr_ge : 277 ≤ r := listGe_last_ge hge hr_last primes59_getLast
  have hr_mem_take : r ∈ S.take 59 := List.mem_of_getLast? hr_last
  have hr_mem_U : r ∈ U := hperm.subset (List.mem_of_mem_take hr_mem_take)
  exact ⟨r, hr_mem_U, hr_ge⟩

/-- **Primorial Lower Bound (`D_P * D_Q ≥ 277# ≈ 8.77 × 10^{112}`)**:
    EVERY solution `(P, Q)` to Erdős #307 satisfies `D(primes59) ≤ D(P) * D(Q)`. -/
theorem primorial_277_le_D_mul_D {P Q : List Nat} (h : IsErdos307Solution P Q) :
    D primes59 ≤ D P * D Q := by
  let U := P ++ Q
  let S := U.mergeSort (fun a b => decide (a ≤ b))
  have hU := union_isPrimeSet_of_solution h
  have hperm : S.Perm U := List.mergeSort_perm U (fun a b => decide (a ≤ b))
  have hge : ListGe (S.take 59) primes59 := sorted_union_ge_primes59 h
  have hS_pos : ∀ p ∈ S, 0 < p := fun p hp => (hU.2 p (hperm.subset hp)).pos
  calc D primes59 ≤ D (S.take 59) := D_le_of_listGe hge
    _ ≤ D S := D_take_le_D S 59 hS_pos
    _ = D U := D_perm hperm
    _ = D P * D Q := D_append P Q

private theorem two_pow_length_le_D {P : List Nat} (hP : IsPrimeSet P) :
    2 ^ P.length ≤ D P := by
  induction P with
  | nil => simp [D]
  | cons p ps ih =>
    simp only [List.length_cons, D_cons, Nat.pow_succ, Nat.mul_comm _ 2]
    exact Nat.mul_le_mul hP.head.two_le (ih hP.tail)

private theorem ten_pow_55_lt_two_pow_200 : 10 ^ 55 < 2 ^ 200 := by decide
private theorem two_pow_182_lt_ten_pow_55 : 2 ^ 182 < 10 ^ 55 := by decide
private theorem primorial_277_gt_100_mul_ten_pow_110 :
    100 * (10 ^ 55 * 10 ^ 55) < D primes59 := by decide

private theorem D_gt_ten_pow_55_of_solution {P Q : List Nat} (h : IsErdos307Solution P Q) :
    10 ^ 55 < D P := by
  by_cases hlen : P.length ≤ 200
  · have hbound : 2 * A P ≤ P.length * D P :=
      min_bound_mul_A_le_card_mul_D (fun p hp => (h.1.2 p hp).two_le)
    have hDQ_le : D Q ≤ 100 * D P := by
      have h1 : 2 * D Q ≤ 200 * D P := by
        rw [← (duality_of_solution h).1]
        exact Nat.le_trans hbound (Nat.mul_le_mul_right (D P) hlen)
      omega
    have hprod_le : D P * D Q ≤ 100 * (D P * D P) := by
      calc D P * D Q ≤ D P * (100 * D P) := Nat.mul_le_mul_left (D P) hDQ_le
        _ = 100 * (D P * D P) := by rw [Nat.mul_left_comm]
    have hprim : D primes59 ≤ D P * D Q := primorial_277_le_D_mul_D h
    have hsq_lt : 10 ^ 55 * 10 ^ 55 < D P * D P := by
      have h100 : 100 * (10 ^ 55 * 10 ^ 55) < 100 * (D P * D P) :=
        Nat.lt_of_lt_of_le primorial_277_gt_100_mul_ten_pow_110 (Nat.le_trans hprim hprod_le)
      exact Nat.lt_of_mul_lt_mul_left h100
    exact Classical.byContradiction fun hnot => by
      have hle : D P ≤ 10 ^ 55 := Nat.le_of_not_lt hnot
      have hsq_le : D P * D P ≤ 10 ^ 55 * 10 ^ 55 := Nat.mul_le_mul hle hle
      omega
  · have h200 : 200 ≤ P.length := by omega
    have hpow : 2 ^ 200 ≤ 2 ^ P.length := Nat.pow_le_pow_right (by omega) h200
    exact Nat.lt_of_lt_of_le ten_pow_55_lt_two_pow_200
      (Nat.le_trans hpow (two_pow_length_le_D h.1))

/-- **Both-Denominators 182-Bit / `10^{55}` Lower Bound**:
    In EVERY solution `(P, Q)` to Erdős #307, BOTH denominators satisfy
    `D(P) > 10^{55} > 2^{182}` and `D(Q) > 10^{55} > 2^{182}`
    (so neither denominator can fit in 128-bit arithmetic). -/
theorem both_D_gt_ten_pow_55 {P Q : List Nat} (h : IsErdos307Solution P Q) :
    10 ^ 55 < D P ∧ 10 ^ 55 < D Q :=
  ⟨D_gt_ten_pow_55_of_solution h, D_gt_ten_pow_55_of_solution (isErdos307Solution_symm h)⟩

theorem both_D_gt_two_pow_182 {P Q : List Nat} (h : IsErdos307Solution P Q) :
    2 ^ 182 < D P ∧ 2 ^ 182 < D Q := by
  have ⟨hP, hQ⟩ := both_D_gt_ten_pow_55 h
  exact ⟨Nat.lt_trans two_pow_182_lt_ten_pow_55 hP, Nat.lt_trans two_pow_182_lt_ten_pow_55 hQ⟩

end Erdos307
