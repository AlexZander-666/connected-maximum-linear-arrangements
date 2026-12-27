import P71Labels

/-! Cardinality domain, arithmetic form of the answer, and boundary cases. -/

namespace P71
open Finset

variable {n m i : ℕ}

lemma space_card (hn : 2 ≤ n) : (space n).card = n.choose 2 := by
  have h := long_space (n := n) (i := n-1) (by omega)
  rw [long_last Subset.rfl, tri, Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  exact h

theorem domain_iff (hn : 2 ≤ n) :
    (∃ E, Feasible n m E) ↔ n-1 ≤ m ∧ m ≤ n*(n-1)/2 := by
  rw [← Nat.choose_two_right]
  constructor
  · rintro ⟨E, hs, hm, hc⟩
    have hb := color_bound hc E id (fun _ he hnot ↦ (hnot he).elim)
    rw [image_id, vertices, Nat.card_Icc, hm] at hb
    have hu := card_le_card hs
    rw [space_card hn, hm] at hu
    exact ⟨by omega, hu⟩
  · rintro ⟨hm, hu⟩
    obtain ⟨E, hf, _⟩ := exists_winner hn hm hu
    exact ⟨E, hf⟩

lemma tri_eq (i : ℕ) : tri i = i*(i+1)/2 := by
  rw [tri, Nat.choose_two_right, Nat.add_sub_cancel, Nat.mul_comm]

theorem value_formula (n m : ℕ) :
    value n m = ∑ i ∈ Icc 1 (n-1), min (i*(i+1)/2) (m-(n-2*i)) := by
  simp only [value, cap, levels, tri_eq]

lemma tree_cap (n i : ℕ) : cap n (n-1) i = rankAt n i := by
  have h := rank_tri n i
  unfold cap rankAt at *
  omega

lemma tree_quota (n i : ℕ) : quota n (n-1) i = need n i := by
  simp only [quota, need, tree_cap]

lemma tree_factor (hi : i ∈ levels n) :
    factor n (n-1) i = if 2*i = n+1 then 2 else 1 := by
  have hh := mem_levels.mp hi
  have h := (quota_bounds (m := n-1) le_rfl hi).2.2
  simp only [factor, tree_quota, min_eq_right h, Icc_self, sum_singleton, Nat.sub_self,
    Nat.choose_zero_right, Nat.mul_one]
  by_cases hc : 2*i = n+1
  · rw [if_pos hc, need_middle hi hc, Nat.choose_one_right]
    omega
  rw [if_neg hc]
  by_cases ho : 2*i ≤ n
  · rw [need_outer hi ho, Nat.choose_self]
  · have h0 : need n i = 0 := by unfold need rankAt; omega
    rw [h0, Nat.choose_zero_right]

theorem tree_count (hn : 2 ≤ n) : count n (n-1) = if n%2 = 1 then 2 else 1 := by
  unfold count
  by_cases hodd : n%2 = 1
  · rw [if_pos hodd]
    have hj : (n+1)/2 ∈ levels n := mem_levels.mpr (by omega)
    rw [prod_eq_single_of_mem _ hj]
    · rw [tree_factor hj, if_pos (by omega)]
    · intro i hi hne
      rw [tree_factor hi, if_neg (by omega)]
  · rw [if_neg hodd]
    apply prod_eq_one
    intro i hi
    rw [tree_factor hi, if_neg (by omega)]

lemma full_structure (hn : 2 ≤ n) :
    maximizers n (n.choose 2) = {space n} := by
  have hlow : n-1 ≤ n.choose 2 := by
    have h := rank_tri n (n-1)
    rw [tri, Nat.sub_add_cancel (by omega : 1 ≤ n), rankAt] at h
    omega
  have hmax : ∀ E ∈ maximizers n (n.choose 2), E = space n := by
    intro E he
    obtain ⟨hs, hsize, _⟩ := (mem_maximizers.mp he).1
    exact eq_of_subset_of_card_le hs (by rw [space_card hn, hsize])
  obtain ⟨E, he⟩ := exists_winner hn hlow le_rfl
  have he' := mem_maximizers.mpr ((maximizer_iff hn hlow le_rfl).mpr (winner_pattern he))
  ext F
  rw [mem_singleton]
  exact ⟨hmax F, fun h ↦ (h.trans (hmax E he').symm).symm ▸ he'⟩

lemma icc_step (i : ℕ) : Icc 1 (i+1) = insert (i+1) (Icc 1 i) := by
  ext j
  simp only [mem_Icc, mem_insert]
  omega

lemma sum_tri (k : ℕ) : ∑ i ∈ Icc 1 k, tri i = (k+2).choose 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [icc_step, sum_insert (by simp), ih]
    change (k+2).choose 2 + (k+2).choose 3 = (k+3).choose 3
    exact (Nat.choose_succ_succ (k+2) 2).symm

theorem complete_value (hn : 2 ≤ n) : value n (n.choose 2) = (n+1).choose 3 := by
  have he : space n ∈ maximizers n (n.choose 2) := by rw [full_structure hn]; simp
  have hf := (mem_maximizers.mp he).1
  have hlow := ((domain_iff hn).mp ⟨space n, hf⟩).1
  have hp := (maximizer_iff hn hlow le_rfl).mp (mem_maximizers.mp he)
  have hh := (pattern_winner hn le_rfl hp).2
  rw [← hh, weight_long hf.1]
  calc
    _ = ∑ i ∈ Icc 1 (n-1), tri i :=
      sum_congr rfl fun i hi ↦ long_space (mem_levels.mp hi).2
    _ = (n+1).choose 3 := by rw [sum_tri, show n-1+2 = n+1 by omega]

theorem complete_count (hn : 2 ≤ n) : count n (n.choose 2) = 1 := by
  have hlow : n-1 ≤ n.choose 2 := by
    have h := rank_tri n (n-1)
    rw [tri, Nat.sub_add_cancel (by omega : 1 ≤ n), rankAt] at h
    omega
  rw [← count_maximizers hn hlow le_rfl, full_structure hn, card_singleton]

end P71
