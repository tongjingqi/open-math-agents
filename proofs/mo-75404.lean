import OMAStatements.S_mo_75404

/-!
Every one-entry is used by a supported permutation, by the Birkhoff
decomposition. For a supported permutation using k ones and l twos,
its contribution to the permanent is 2^l. Summing the resulting
per-permutation deficit bounds the total count of ones.
-/

open Finset Matrix OMA.S_mo_75404

namespace RegularSupportCount

private lemma covered {n c : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (hr : ∀ i, ∑ j, M i j = c) (hc : ∀ j, ∑ i, M i j = c)
    (i j : Fin n) (hij : M i j = 1) :
    ∃ σ ∈ supported M, σ i = j := by
  classical
  have hpos : 0 < c := by
    have h := single_le_sum (f := M i) (fun _ _ => Nat.zero_le _) (mem_univ j)
    rw [hr, hij] at h
    omega
  let A : Matrix (Fin n) (Fin n) ℚ := fun a b => (M a b : ℚ) / c
  have hA : A ∈ doublyStochastic ℚ (Fin n) := by
    apply mem_doublyStochastic_iff_sum.mpr
    refine ⟨fun a b => div_nonneg (by positivity) (by positivity), ?_, ?_⟩
    · intro a
      simp [A, ← sum_div, ← Nat.cast_sum, hr, Nat.ne_of_gt hpos]
    · intro b
      simp [A, ← sum_div, ← Nat.cast_sum, hc, Nat.ne_of_gt hpos]
  obtain ⟨w, hw, _, heq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hA
  have entry (a b : Fin n) :
      (∑ σ : Equiv.Perm (Fin n), if σ a = b then w σ else 0) = A a b := by
    have h := congrArg (fun B : Matrix (Fin n) (Fin n) ℚ => B a b) heq
    simpa [Matrix.sum_apply, Matrix.smul_apply, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, mul_ite] using h
  have hex : ∃ σ : Equiv.Perm (Fin n), σ i = j ∧ 0 < w σ := by
    by_contra! h
    have hz : ∑ σ : Equiv.Perm (Fin n), (if σ i = j then w σ else 0) = 0 := by
      apply sum_eq_zero
      intro σ _
      split_ifs with hs
      · exact le_antisymm (h σ hs) (hw σ)
      · rfl
    rw [entry, show A i j = (1 : ℚ) / c by simp [A, hij]] at hz
    exact (ne_of_gt (by positivity : (0 : ℚ) < 1 / (c : ℚ))) hz
  obtain ⟨σ, he, hwσ⟩ := hex
  refine ⟨σ, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
  intro a
  have h := single_le_sum (s := univ) (f := fun τ : Equiv.Perm (Fin n) =>
    if τ a = σ a then w τ else 0) (fun τ _ => by split_ifs <;> simp [hw]) (mem_univ σ)
  rw [entry, if_pos rfl] at h
  by_contra! hn
  have hz : M a (σ a) = 0 := by omega
  simp [A, hz] at h
  linarith

private def hits {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) (σ : Equiv.Perm (Fin n)) : ℕ :=
  ∑ i, if M i (σ i) = 1 then 1 else 0

private lemma count_hits {n c : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (hr : ∀ i, ∑ j, M i j = c) (hc : ∀ j, ∑ i, M i j = c) :
    ones M ≤ ∑ σ ∈ supported M, hits M σ := by
  classical
  unfold ones hits
  rw [sum_comm (s := supported M)]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ ∑ j, ∑ σ ∈ supported M, if M i j = 1 ∧ σ i = j then 1 else 0 := by
      apply sum_le_sum
      intro j _
      by_cases h : M i j = 1
      · obtain ⟨σ, hs, he⟩ := covered M hr hc i j h
        have hh := single_le_sum (f := fun τ : Equiv.Perm (Fin n) =>
          if M i j = 1 ∧ τ i = j then 1 else (0 : ℕ)) (fun _ _ => Nat.zero_le _) hs
        simpa [h, he] using hh
      · simp [h]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro σ _
      rw [sum_eq_single (σ i)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

private lemma loss (k l : ℕ) :
    (k+l) * 2^l + (2^(k+l)-1)*k ≤ (k+l)*2^(k+l) := by
  have hk : k + 1 ≤ 2^k := by
    induction k with
    | zero => decide
    | succ k ih => rw [pow_succ]; omega
  have arith (j a b : ℕ) (hj : 1 ≤ j) (ha : k+1 ≤ a) (hb : 0 < b) :
      (k+j)*b + (a*b-1)*k ≤ (k+j)*(a*b) := by
    have hpos : 0 < a*b := Nat.mul_pos (by omega) hb
    have hsub : a*b - 1 + 1 = a*b := by omega
    have h1 := Nat.mul_le_mul_left (j*b) ha
    have h2 := Nat.mul_le_mul_right (b*k) hj
    nlinarith only [h1, h2, congrArg (fun x : ℕ => x*k) hsub, Nat.zero_le k]
  cases l with
  | zero =>
    simp only [Nat.add_zero, pow_zero, mul_one]
    have hs : 2^k-1+1 = 2^k := by omega
    nlinarith only [congrArg (fun x : ℕ => x*k) hs]
  | succ l =>
    rw [pow_add (2 : ℕ) k (l+1)]
    exact arith (l+1) _ _ (by omega) hk (by positivity)

private lemma pointwise {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ)
    (hb : ∀ i j, M i j ≤ 2) (σ : Equiv.Perm (Fin n)) (hs : σ ∈ supported M) :
    n * (∏ i, M i (σ i)) + (2^n - 1) * hits M σ ≤ n * 2^n := by
  classical
  let S := univ.filter fun i => M i (σ i) = 1
  let T := univ.filter fun i => ¬ M i (σ i) = 1
  have hcard : S.card + T.card = n := by
    simpa [S,T] using (card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
      (p := fun i => M i (σ i) = 1))
  have hh : hits M σ = S.card := by simp [hits,S]
  have hp : (∏ i, M i (σ i)) = 2 ^ T.card := by
    have hi := (mem_filter.mp hs).2
    calc
      _ = ∏ i, (if M i (σ i) = 1 then 1 else 2) := by
        apply prod_congr rfl
        intro i _
        have := hi i
        have := hb i (σ i)
        split_ifs <;> omega
      _ = _ := by simp [prod_ite,T]
  rw [hp, hh]
  simpa only [hcard] using loss S.card T.card

end RegularSupportCount

theorem OMA.solution : type_of% @OMA.S_mo_75404.main := by
  classical
  intro n c M hb hr hc
  have hp : M.permanent = ∑ σ ∈ supported M, ∏ i, M i (σ i) := by
    rw [← Matrix.permanent_transpose, Matrix.permanent]
    symm
    apply sum_subset (subset_univ _)
    intro σ _ hs
    have h : ¬ ∀ i, 0 < M i (σ i) := by simpa [supported] using hs
    push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by omega)
  rw [hp]
  calc
    _ ≤ n * (∑ σ ∈ supported M, ∏ i, M i (σ i)) +
        (2^n-1) * ∑ σ ∈ supported M, RegularSupportCount.hits M σ := by
      gcongr
      exact RegularSupportCount.count_hits M hr hc
    _ = ∑ σ ∈ supported M, (n * (∏ i, M i (σ i)) + (2^n-1) * RegularSupportCount.hits M σ) := by
      rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ ∑ _σ ∈ supported M, n * 2^n := sum_le_sum fun σ hs => RegularSupportCount.pointwise M hb σ hs
    _ = _ := by simp [Nat.mul_comm]
