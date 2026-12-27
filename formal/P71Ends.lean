import P71Rank

/-! Exact treatment of the first edge, two new positions and a tied midpoint. -/

namespace P71
open Finset

variable {n i m : ℕ} {E : Edges}

lemma need_outer (hi : i ∈ levels n) (ha : 2*i ≤ n) : need n i = min 2 i := by
  rw [mem_levels] at hi
  unfold need rankAt
  omega

lemma need_middle (hi : i ∈ levels n) (ha : 2*i = n+1) : need n i = 1 := by
  rw [mem_levels] at hi
  unfold need rankAt
  omega

lemma tight_left (hf : Feasible n m E) (hi : i ∈ levels n)
    (ht : (long n i E).card = cap n m i) (ha : 2*i ≤ n) : (i,n) ∈ E := by
  have h := mem_levels.mp hi
  obtain ⟨e, he, hx⟩ := tight_touches hf hi ht (x := i) (mem_vertices.mpr (by omega)) (.inl le_rfl)
  rw [long, mem_filter] at he
  have hv := mem_space.mp (hf.1 he.1)
  unfold level span at he
  have heq : e = (i,n) := by rw [Prod.ext_iff]; dsimp; omega
  exact heq ▸ he.1

lemma tight_right (hf : Feasible n m E) (hi : i ∈ levels n)
    (ht : (long n i E).card = cap n m i) (ha : 2*i ≤ n) : (1,n-i+1) ∈ E := by
  have h := mem_levels.mp hi
  obtain ⟨e, he, hx⟩ := tight_touches hf hi ht (x := n-i+1)
    (mem_vertices.mpr (by omega)) (.inr le_rfl)
  rw [long, mem_filter] at he
  have hv := mem_space.mp (hf.1 he.1)
  unfold level span at he
  have heq : e = (1,n-i+1) := by rw [Prod.ext_iff]; dsimp; omega
  exact heq ▸ he.1

lemma tight_ends (hf : Feasible n m E) (hi : i ∈ levels n)
    (ht : (long n i E).card = cap n m i) :
    need n i ≤ (E ∩ layer n i ∩ ends n i).card := by
  have h := mem_levels.mp hi
  by_cases ha : 2*i ≤ n
  · have hd : ends n i ⊆ E := by
      intro e he
      simp only [ends, mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact tight_right hf hi ht ha
      · exact tight_left hf hi ht ha
    have hd' : ends n i ⊆ E ∩ layer n i := subset_inter hd (ends_sub hi)
    rw [inter_eq_right.mpr hd', ends_card hi, need_outer hi ha]
  by_cases hb : 2*i = n+1
  · obtain ⟨e, he, hx⟩ := tight_touches hf hi ht (x := i)
      (mem_vertices.mpr (by omega)) (.inl le_rfl)
    rw [long, mem_filter] at he
    have hv := mem_space.mp (hf.1 he.1)
    unfold level span at he
    have hd : e ∈ ends n i := by
      simp only [ends, mem_insert, mem_singleton, Prod.ext_iff]
      omega
    rw [need_middle hi hb]
    exact card_pos.mpr ⟨e, mem_inter.mpr ⟨mem_inter.mpr ⟨he.1, ends_sub hi hd⟩, hd⟩⟩
  · unfold need rankAt
    omega

lemma pattern_ends (hp : Pattern n m E) (hi : i ∈ levels n) (ha : 2*i ≤ n) :
    (i,n) ∈ E ∧ (1,n-i+1) ∈ E := by
  have h := (hp.2 i hi).2.2
  rw [need_outer hi ha, ← ends_card hi] at h
  have ht := eq_of_subset_of_card_le inter_subset_right h
  have hs : ends n i ⊆ E := fun e he ↦ by
    rw [← ht] at he
    exact (mem_inter.mp (mem_inter.mp he).1).1
  exact ⟨hs (by simp [ends]), hs (by simp [ends])⟩

lemma pattern_linked (hn : 2 ≤ n) (hp : Pattern n m E) : Linked n E := by
  intro f hf x hx
  have hb := (pattern_ends hp (i := 1) (mem_levels.mpr (by omega)) (by omega)).1
  have h1 : f 1 = f n := hf (1,n) hb
  rw [mem_vertices] at hx
  by_cases ha : 2*x ≤ n
  · have h := pattern_ends hp (i := x) (mem_levels.mpr (by omega)) ha
    exact (hf (x,n) h.1).trans h1.symm
  by_cases hc : 2*x = n+1
  · have hi : x ∈ levels n := mem_levels.mpr (by omega)
    have h := (hp.2 x hi).2.2
    rw [need_middle hi hc] at h
    obtain ⟨e, he⟩ := card_pos.mp h
    obtain ⟨he', hd⟩ := mem_inter.mp he
    have hm := (mem_inter.mp he').1
    have heq : n-x+1 = x := by omega
    simp only [ends, mem_insert, mem_singleton, heq] at hd
    rcases hd with rfl | rfl
    · exact (hf _ hm).symm
    · exact (hf _ hm).trans h1.symm
  · have hi : n-x+1 ∈ levels n := mem_levels.mpr (by omega)
    have h := (pattern_ends hp hi (by omega)).2
    rw [show n-(n-x+1)+1 = x by omega] at h
    exact (hf _ h).symm

end P71
