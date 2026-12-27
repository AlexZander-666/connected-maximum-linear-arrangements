import P71Calibration

/-! Full statement for connected simple graphs with a prescribed number of edges. -/

namespace P71
open Finset

variable {n m : ℕ}

/-- The required optional slots after reserving the mandatory endpoint edges. -/
lemma quota_extra (hm : n-1 ≤ m) (hi : i ∈ levels n) :
    quota n m i = need n i +
      (min (m+1-n) (tri i - rankAt n i) -
        min (m+1-n) (tri (i-1) - rankAt n (i-1))) := by
  have h := mem_levels.mp hi
  have a := rank_tri n i
  have b := rank_tri n (i-1)
  have c := rank_step n (i-1)
  have hi' := Nat.sub_add_cancel h.1
  rw [hi'] at c
  have hc := tri_succ (i-1)
  rw [hi'] at hc
  have hcap : cap n m (i-1) = min (tri (i-1)) (rankAt n (i-1) + (m+1-n)) := by
    by_cases he : i = 1
    · subst i
      simp [cap_zero]
    · exact cap_form hm (mem_levels.mpr (by omega))
  rw [quota, need, cap_form hm hi, hcap]
  omega

/-- Convert available-room inequalities to the form using only still undecided edges. -/
lemma room_open {D F W : Edges} {t d : ℕ} (hfw : F ⊆ W) :
    Room D F W t d ↔ F.card ≤ t ∧ t-F.card ≤ (W \ F).card ∧
      d-(F ∩ D).card ≤ min (t-F.card) ((W \ F) ∩ D).card := by
  have he : (W \ F) ∩ D = (W ∩ D) \ (F ∩ D) := by
    ext e
    simp only [mem_sdiff, mem_inter]
    exact ⟨fun h ↦ ⟨⟨h.1.1, h.2⟩, fun z ↦ h.1.2 z.1⟩,
      fun h ↦ ⟨⟨h.1.1, fun z ↦ h.2 ⟨z, h.1.2⟩⟩, h.1.2⟩⟩
  have hs : F ∩ D ⊆ W ∩ D := inter_subset_inter_right hfw
  have := card_le_card hs
  have hsize := card_le_card hfw
  rw [he, card_sdiff_of_subset hfw, card_sdiff_of_subset hs, Room]
  omega

/-- Direct arithmetic maximum, characterization, and a product of binomial sums. -/
theorem solution (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n*(n-1)/2) :
    IsGreatest {z | ∃ E, Feasible n m E ∧ weight E = z}
      (∑ i ∈ Icc 1 (n-1), min (i*(i+1)/2) (m-(n-2*i))) ∧
    (∀ E, E ∈ maximizers n m ↔
      E ⊆ space n ∧ ∀ i ∈ levels n,
        (E ∩ layer n i).card = quota n m i ∧
        need n i ≤ (E ∩ layer n i ∩ ends n i).card) ∧
    (maximizers n m).card =
      ∏ i ∈ levels n, ∑ j ∈ Icc (need n i) (min (min 2 i) (quota n m i)),
        (min 2 i).choose j * (i - min 2 i).choose (quota n m i - j) := by
  rw [← Nat.choose_two_right] at hu
  rw [← value_formula]
  refine ⟨optimum hn hm hu, ?_, count_maximizers hn hm hu⟩
  intro E
  rw [mem_maximizers, maximizer_iff hn hm hu]
  exact ⟨fun p ↦ ⟨p.1, fun i hi ↦ (p.2 i hi).2⟩,
    fun p ↦ ⟨p.1, fun i hi ↦ ⟨inter_subset_right, p.2 i hi⟩⟩⟩

end P71
