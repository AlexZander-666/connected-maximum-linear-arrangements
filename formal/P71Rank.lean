import P71Basic

/-! Short edges must connect the colors still separated by a long-edge prefix. -/

namespace P71
open Finset

variable {n i m : ℕ} {E : Edges}

lemma color_bound (hc : Linked n E) (F : Edges) (f : ℕ → ℕ)
    (h : ∀ e ∈ E, e ∉ F → f e.1 = f e.2) :
    ((vertices n).image f).card ≤ F.card + 1 := by
  induction F using Finset.induction_on generalizing f with
  | empty =>
    have hh := hc f (fun e he ↦ h e he (notMem_empty _))
    rw [card_empty, zero_add, card_le_one]
    intro a ha b hb
    obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
    exact (hh x hx).trans (hh y hy).symm
  | @insert a F ha ih =>
    let g (x : ℕ) := if f x = f a.1 then f a.2 else f x
    have hg : ∀ e ∈ E, e ∉ F → g e.1 = g e.2 := by
      intro e he hn
      by_cases heq : e = a
      · subst e
        simp [g]
      · have ht := h e he (by simp [heq, hn])
        simp only [g, ht]
    have hs : (vertices n).image f ⊆ insert (f a.1) ((vertices n).image g) := by
      intro b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      by_cases heq : f x = f a.1
      · simp [heq]
      · exact mem_insert.mpr (.inr (mem_image.mpr ⟨x, hx, by simp [g, heq]⟩))
    have hb := (card_le_card hs).trans (card_insert_le _ _)
    have hp := ih g hg
    rw [card_insert_of_notMem ha]
    omega

/-- Distinct vertices missed by all long edges need at least this many short edges. -/
lemma missed_bound (hc : Linked n E)
    (M : Finset ℕ) (hm : M ⊆ vertices n)
    (ho : ∃ x ∈ vertices n, x ∉ M)
    (ha : ∀ e ∈ long n i E, e.1 ∉ M ∧ e.2 ∉ M) :
    (long n i E).card + M.card ≤ E.card := by
  let f (x : ℕ) := if x ∈ M then x else 0
  have hf : ∀ e ∈ E, e ∉ E \ long n i E → f e.1 = f e.2 := by
    intro e he hno
    have hel : e ∈ long n i E := by
      by_contra hneg
      exact hno (mem_sdiff.mpr ⟨he, hneg⟩)
    simp [f, (ha e hel).1, (ha e hel).2]
  have hin : insert 0 M ⊆ (vertices n).image f := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx'
    · obtain ⟨y, hy, hy'⟩ := ho
      exact mem_image.mpr ⟨y, hy, by simp [f, hy']⟩
    · exact mem_image.mpr ⟨x, hm hx', by simp [f, hx']⟩
  have hzero : 0 ∉ M := fun h0 ↦ by simpa using (mem_vertices.mp (hm h0)).1
  have hb := (card_le_card hin).trans (color_bound hc _ f hf)
  have hl : long n i E ⊆ E := filter_subset _ _
  have he := card_sdiff_add_card_eq_card hl
  rw [card_insert_of_notMem hzero] at hb
  omega

def middle (n i : ℕ) := Icc (i+1) (n-i)

lemma middle_card (n i : ℕ) : (middle n i).card = n-2*i := by
  rw [middle, Nat.card_Icc]
  omega

lemma middle_sub (n i : ℕ) : middle n i ⊆ vertices n := by
  intro x hx
  rw [middle, mem_Icc] at hx
  rw [mem_vertices]
  omega

lemma misses_middle (hs : E ⊆ space n) {e : Edge} (he : e ∈ long n i E) :
    e.1 ∉ middle n i ∧ e.2 ∉ middle n i := by
  rw [long, mem_filter] at he
  have hv := mem_space.mp (hs he.1)
  simp only [middle, mem_Icc]
  unfold level span at he
  omega

lemma long_subset (hs : E ⊆ space n) (i : ℕ) : long n i E ⊆ long n i (space n) :=
  fun _ he ↦ mem_filter.mpr ⟨hs (mem_filter.mp he).1, (mem_filter.mp he).2⟩

lemma long_bound (hf : Feasible n m E) (hi : i ∈ levels n) :
    (long n i E).card ≤ cap n m i := by
  obtain ⟨hs, hm, hc⟩ := hf
  rw [mem_levels] at hi
  have ho : ∃ x ∈ vertices n, x ∉ middle n i := by
    refine ⟨1, mem_vertices.mpr (by omega), ?_⟩
    rw [middle, mem_Icc]
    omega
  have hb := missed_bound hc _ (middle_sub n i) ho (fun _ h ↦ misses_middle hs h)
  rw [middle_card, hm] at hb
  have ht := card_le_card (long_subset hs i)
  rw [long_space hi.2] at ht
  unfold cap
  omega

/-- If a prefix is tight, none of its outer positions is isolated. -/
lemma tight_touches (hf : Feasible n m E) (hi : i ∈ levels n)
    (ht : (long n i E).card = cap n m i) {x : ℕ}
    (hx : x ∈ vertices n) (hout : x ≤ i ∨ n-i+1 ≤ x) :
    ∃ e ∈ long n i E, e.1 = x ∨ e.2 = x := by
  obtain ⟨hs, hm, hc⟩ := hf
  rw [mem_levels] at hi
  have hv := mem_vertices.mp hx
  by_cases hall : (long n i E).card = tri i
  · have eq := eq_of_subset_of_card_le (long_subset hs i) (by rw [hall, long_space hi.2])
    rw [eq]
    rcases hout with h | h
    · refine ⟨(x,n), mem_filter.mpr ⟨mem_space.mpr (by dsimp; omega), ?_⟩, .inl rfl⟩
      unfold level span
      dsimp
      omega
    · refine ⟨(1,x), mem_filter.mpr ⟨mem_space.mpr (by dsimp; omega), ?_⟩, .inr rfl⟩
      unfold level span
      dsimp
      omega
  · by_contra hno
    have ho : ∃ z ∈ vertices n, z ∉ insert x (middle n i) := by
      by_cases h1 : x = 1
      · refine ⟨n, mem_vertices.mpr (by omega), ?_⟩
        simp only [mem_insert, middle, mem_Icc]
        omega
      · refine ⟨1, mem_vertices.mpr (by omega), ?_⟩
        simp only [mem_insert, middle, mem_Icc]
        omega
    have ha : ∀ e ∈ long n i E,
        e.1 ∉ insert x (middle n i) ∧ e.2 ∉ insert x (middle n i) := by
      intro e he
      have h0 := misses_middle hs he
      have h1 : ¬(e.1 = x ∨ e.2 = x) := fun hh ↦ hno ⟨e, he, hh⟩
      simp only [mem_insert, h0.1, h0.2, or_false]
      exact not_or.mp h1
    have hm' := insert_subset hx (middle_sub n i)
    have hb := missed_bound hc _ hm' ho ha
    have hnm : x ∉ middle n i := by rw [middle, mem_Icc]; omega
    rw [card_insert_of_notMem hnm, middle_card, hm] at hb
    unfold cap at ht
    omega

end P71
