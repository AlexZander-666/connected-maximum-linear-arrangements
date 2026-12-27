import P71Count

/-! Local and global extension of a prescribed prefix, including ties. -/

namespace P71
open Finset

/-- F is forced. W is the set of all allowed edges, including F. -/
def Room (D F W : Edges) (t d : ℕ) : Prop :=
  F.card ≤ t ∧ t ≤ W.card ∧ d ≤ (W ∩ D).card ∧ F.card + d ≤ t + (F ∩ D).card

lemma room_iff {D F W : Edges} {t d : ℕ} (hfw : F ⊆ W) :
    Room D F W t d ↔ ∃ S, F ⊆ S ∧ S ⊆ W ∧ S.card = t ∧ d ≤ (S ∩ D).card := by
  constructor
  · rintro ⟨hle, hge, hd, hx⟩
    let X := (W ∩ D) \ F
    have hu : (W ∩ D) ∩ F = F ∩ D := by
      ext e
      simp only [mem_inter]
      exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hfw h.1, h.2⟩, h.1⟩⟩
    have hcard : (F ∩ D).card + X.card = (W ∩ D).card := by
      rw [← hu]
      exact card_inter_add_card_sdiff _ _
    have hab : d - (F ∩ D).card ≤ X.card := by omega
    obtain ⟨T, _, ht, hct⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) hab
    have htw : T ⊆ W := ht.trans (sdiff_subset.trans inter_subset_left)
    have htd : T ⊆ D := ht.trans (sdiff_subset.trans inter_subset_right)
    have hdis : Disjoint F T := disjoint_sdiff.mono_right ht
    have hft : (F ∪ T).card ≤ t := by rw [card_union_of_disjoint hdis]; omega
    obtain ⟨S, hs, hw, ht'⟩ := exists_subsuperset_card_eq (union_subset hfw htw) hft hge
    have hf : F ⊆ S := subset_union_left.trans hs
    have hts : T ⊆ S := subset_union_right.trans hs
    have hsd : (F ∩ D) ∪ T ⊆ S ∩ D :=
      union_subset (inter_subset_inter_right hf) (subset_inter hts htd)
    have hbd := card_le_card hsd
    rw [card_union_of_disjoint (hdis.mono_left inter_subset_left)] at hbd
    exact ⟨S, hf, hw, ht', by omega⟩
  · rintro ⟨S, hf, hw, rfl, hd⟩
    refine ⟨card_le_card hf, card_le_card hw,
      hd.trans (card_le_card (inter_subset_inter_right hw)), ?_⟩
    have hsub : S ∩ D ⊆ (F ∩ D) ∪ (S \ F) := by
      intro e he
      obtain ⟨hs, he'⟩ := mem_inter.mp he
      by_cases h : e ∈ F
      · exact mem_union.mpr (.inl (mem_inter.mpr ⟨h, he'⟩))
      · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨hs, h⟩))
    have hb := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_sdiff_of_subset hf] at hb
    have := card_le_card hf
    omega

variable {n m k : ℕ} {F W E : Edges}

/-- Whether one and the same optimal graph can contain F and avoid all edges outside W. -/
theorem extend_iff (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n.choose 2)
    (hfw : F ⊆ W) (hw : W ⊆ space n) :
    (∃ E ∈ maximizers n m, F ⊆ E ∧ E ⊆ W) ↔
    ∀ i ∈ levels n, Room (ends n i) (F ∩ layer n i) (W ∩ layer n i)
      (quota n m i) (need n i) := by
  constructor
  · rintro ⟨E, he, hfe, hew⟩ i hi
    have hp := (maximizer_iff hn hm hu).mp (mem_maximizers.mp he)
    rw [room_iff (inter_subset_inter_right hfw)]
    exact ⟨E ∩ layer n i, inter_subset_inter_right hfe, inter_subset_inter_right hew,
      (hp.2 i hi).2⟩
  · intro h
    have each (j : ↥(levels n)) :
        ∃ S : ↥(choices n m j.val), F ∩ layer n j.val ⊆ S.val ∧ S.val ⊆ W := by
      obtain ⟨S, hf, hs, ht, hd⟩ :=
        (room_iff (inter_subset_inter_right hfw)).mp (h j.val j.property)
      exact ⟨⟨S, mem_choices.mpr ⟨hs.trans inter_subset_right, ht, hd⟩⟩,
        hf, hs.trans inter_subset_left⟩
    let p : Profile n m := fun j ↦ (each j).choose
    refine ⟨join p, mem_maximizers.mpr ((maximizer_iff hn hm hu).mpr (join_pattern p)), ?_, ?_⟩
    · intro e he
      have hi := level_mem (hw (hfw he))
      let j : ↥(levels n) := ⟨level n e, hi⟩
      have hs : e ∈ (p j).val :=
        (each j).choose_spec.1 (mem_inter.mpr ⟨he, (mem_layer hi).mpr ⟨hw (hfw he), rfl⟩⟩)
      exact mem_biUnion.mpr ⟨j, mem_attach _ _, hs⟩
    · intro e he
      obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
      exact (each j).choose_spec.2 hj

/-- If whole layers 1,…,k have been decided, only those layers need checking. -/
theorem prefix_iff (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n.choose 2)
    (hf : F ⊆ long n k (space n)) :
    (∃ E ∈ maximizers n m, long n k E = F) ↔
      ∀ i ∈ levels n, i ≤ k → Rule n m i (F ∩ layer n i) := by
  constructor
  · rintro ⟨E, he, rfl⟩ i hi hik
    have hp := (maximizer_iff hn hm hu).mp (mem_maximizers.mp he)
    have h : long n k E ∩ layer n i = E ∩ layer n i := by
      ext e
      simp only [long, mem_inter, mem_filter, mem_layer hi]
      exact ⟨fun a ↦ ⟨a.1.1, a.2⟩, fun a ↦ ⟨⟨a.1, a.2.2.symm ▸ hik⟩, a.2⟩⟩
    rw [h]
    exact hp.2 i hi
  · intro h
    have each (j : ↥(levels n)) :
        ∃ S : ↥(choices n m j.val), j.val ≤ k → S.val = F ∩ layer n j.val := by
      by_cases hj : j.val ≤ k
      · exact ⟨⟨_, mem_choices.mpr (h _ j.property hj)⟩, fun _ ↦ rfl⟩
      · obtain ⟨S, hs⟩ := choices_nonempty hm j.property
        exact ⟨⟨S, hs⟩, fun hh ↦ (hj hh).elim⟩
    let p : Profile n m := fun j ↦ (each j).choose
    refine ⟨join p, mem_maximizers.mpr ((maximizer_iff hn hm hu).mpr (join_pattern p)), ?_⟩
    ext e
    constructor
    · intro he
      obtain ⟨h1, h2⟩ := mem_filter.mp he
      have hx := join_space p h1
      have hi := level_mem hx
      let j : ↥(levels n) := ⟨level n e, hi⟩
      have ht : join p ∩ layer n j.val = F ∩ layer n j.val :=
        (joined_slice p j).trans ((each j).choose_spec h2)
      have he' : e ∈ join p ∩ layer n j.val :=
        mem_inter.mpr ⟨h1, (mem_layer hi).mpr ⟨hx, rfl⟩⟩
      rw [ht] at he'
      exact (mem_inter.mp he').1
    · intro he
      obtain ⟨hx, h2⟩ := mem_filter.mp (hf he)
      have hi := level_mem hx
      let j : ↥(levels n) := ⟨level n e, hi⟩
      have ht : join p ∩ layer n j.val = F ∩ layer n j.val :=
        (joined_slice p j).trans ((each j).choose_spec h2)
      have he' : e ∈ F ∩ layer n j.val :=
        mem_inter.mpr ⟨he, (mem_layer hi).mpr ⟨hx, rfl⟩⟩
      rw [← ht] at he'
      exact mem_filter.mpr ⟨(mem_inter.mp he').1, h2⟩

end P71
