import P71

namespace P71
open Finset

variable {n m : ℕ} {F R : Edges}

lemma free_layer {i : ℕ} (hi : i ∈ levels n) :
    ((space n \ R) ∩ layer n i) \ (F ∩ layer n i) = layer n i \ (F ∪ R) :=
  Finset.ext fun e ↦ by
    simp only [mem_sdiff, mem_inter, mem_union, mem_layer hi]
    tauto

/-- A single optimal graph can honor every required and forbidden edge exactly
when each layer has enough undecided edges and enough undecided endpoints. -/
theorem free_edges (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n.choose 2)
    (hf : F ⊆ space n) (_hr : R ⊆ space n) (hfr : Disjoint F R) :
    (∃ E ∈ maximizers n m, F ⊆ E ∧ Disjoint E R) ↔
    ∀ i ∈ levels n,
      let Fi := F ∩ layer n i
      let Wi := layer n i \ (F ∪ R)
      Fi.card ≤ quota n m i ∧
      quota n m i - Fi.card ≤ Wi.card ∧
      need n i - (Fi ∩ ends n i).card ≤
        min (quota n m i - Fi.card) (Wi ∩ ends n i).card :=
  have hfw : F ⊆ space n \ R := subset_sdiff.mpr ⟨hf, hfr⟩
  have avoid : (∃ E ∈ maximizers n m, F ⊆ E ∧ Disjoint E R) ↔
      (∃ E ∈ maximizers n m, F ⊆ E ∧ E ⊆ space n \ R) :=
    ⟨fun ⟨E, he, hfe, her⟩ ↦
       ⟨E, he, hfe, subset_sdiff.mpr ⟨(mem_maximizers.mp he).1.1, her⟩⟩,
     fun ⟨E, he, hfe, hew⟩ ↦ ⟨E, he, hfe, (subset_sdiff.mp hew).2⟩⟩
  avoid.trans ((extend_iff hn hm hu hfw sdiff_subset).trans
    (forall_congr' fun i ↦ forall_congr' fun hi ↦ by
      rw [room_open (inter_subset_inter_right hfw), free_layer hi]))

end P71
