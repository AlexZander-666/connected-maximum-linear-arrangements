import P71Optimal

/-! A mutually exclusive split by the actual number of endpoint edges. -/

namespace P71
open Finset

variable {n m i : ℕ} {A B D L : Edges}

lemma split_union (ha : A ⊆ D) (hb : B ⊆ L \ D) :
    (A ∪ B) ∩ D = A ∧ (A ∪ B) \ D = B := by
  constructor
  · ext e
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨he | he, hd⟩
      · exact he
      · exact ((mem_sdiff.mp (hb he)).2 hd).elim
    · exact fun he ↦ ⟨.inl he, ha he⟩
  · ext e
    simp only [mem_sdiff, mem_union]
    constructor
    · rintro ⟨he | he, hd⟩
      · exact (hd (ha he)).elim
      · exact he
    · exact fun he ↦ ⟨.inr he, (mem_sdiff.mp (hb he)).2⟩

lemma fixed_end_count (hd : D ⊆ L) {t d j : ℕ} (hj : j ∈ Icc d (min D.card t)) :
    (((L.powersetCard t).filter (fun S ↦ d ≤ (S ∩ D).card)).filter
      (fun S ↦ (S ∩ D).card = j)).card =
    D.card.choose j * (L.card - D.card).choose (t-j) := by
  rw [mem_Icc] at hj
  rw [← card_sdiff_of_subset hd, ← card_powersetCard, ← card_powersetCard, ← card_product]
  refine card_bij' (fun S _ ↦ (S ∩ D, S \ D)) (fun p _ ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [mem_filter, mem_powersetCard] at hS
    have h := card_inter_add_card_sdiff S D
    exact mem_product.mpr ⟨mem_powersetCard.mpr ⟨inter_subset_right, hS.2⟩,
      mem_powersetCard.mpr ⟨sdiff_subset_sdiff hS.1.1.1 Subset.rfl, by dsimp; omega⟩⟩
  · rintro ⟨U,V⟩ hp
    simp only [mem_product, mem_powersetCard] at hp
    have hdis : Disjoint U V := disjoint_sdiff.mono hp.1.1 hp.2.1
    have he := (split_union hp.1.1 hp.2.1).1
    simp only [mem_filter, mem_powersetCard, he, hp.1.2, card_union_of_disjoint hdis, hp.2.2]
    exact ⟨⟨⟨union_subset (hp.1.1.trans hd) (hp.2.1.trans sdiff_subset), by omega⟩,
      hj.1⟩, trivial⟩
  · intro S _
    exact (union_comm _ _).trans (sdiff_union_inter S D)
  · rintro ⟨U,V⟩ hp
    simp only [mem_product, mem_powersetCard] at hp
    exact Prod.ext (split_union hp.1.1 hp.2.1).1 (split_union hp.1.1 hp.2.1).2

def factor (n m i : ℕ) :=
  ∑ j ∈ Icc (need n i) (min (min 2 i) (quota n m i)),
    (min 2 i).choose j * (i - min 2 i).choose (quota n m i - j)

def count (n m : ℕ) := ∏ i ∈ levels n, factor n m i

theorem choices_card (m : ℕ) (hi : i ∈ levels n) :
    (choices n m i).card = factor n m i := by
  let S := choices n m i
  let H := Icc (need n i) (min (ends n i).card (quota n m i))
  let g (U : Edges) := (U ∩ ends n i).card
  have hall : S.filter (fun U ↦ g U ∈ H) = S := by
    apply filter_true_of_mem
    intro U hu
    obtain ⟨_, ht, hd⟩ := mem_choices.mp hu
    exact mem_Icc.mpr ⟨hd, le_min (card_le_card inter_subset_right)
      ((card_le_card inter_subset_left).trans ht.le)⟩
  have hsum := sum_card_fiberwise_eq_card_filter S H g
  rw [hall] at hsum
  unfold factor
  rw [← ends_card hi]
  refine hsum.symm.trans (sum_congr rfl ?_)
  intro j hj
  have h := fixed_end_count (ends_sub hi) (t := quota n m i) (d := need n i) hj
  rw [layer_card] at h
  exact h

/-- Only for specifying the collection to be counted. The formula uses no such search. -/
noncomputable def maximizers (n m : ℕ) : Finset Edges := by
  classical
  exact (space n).powerset.filter fun E ↦
    Feasible n m E ∧ ∀ F, Feasible n m F → weight F ≤ weight E

lemma mem_maximizers {E : Edges} :
    E ∈ maximizers n m ↔ Feasible n m E ∧ ∀ F, Feasible n m F → weight F ≤ weight E := by
  classical
  simp only [maximizers, mem_filter, mem_powerset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨h.1.1, h⟩⟩

def maxProfileEquiv (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n.choose 2) :
    ↥(maximizers n m) ≃ Profile n m :=
  (Equiv.subtypeEquivRight (fun _ ↦
    mem_maximizers.trans ((maximizer_iff hn hm hu).trans (winner_iff hn hu).symm))).trans
    (profileEquiv hn hu)

/-- Number of maximizing edge sets at fixed positions. -/
theorem count_maximizers (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n.choose 2) :
    (maximizers n m).card = count n m := by
  rw [card_eq_of_equiv_fintype (maxProfileEquiv hn hm hu), Fintype.card_pi]
  unfold count
  rw [← prod_attach (levels n) (factor n m)]
  apply prod_congr rfl
  intro j _
  rw [Fintype.card_coe]
  exact choices_card m j.property

end P71
