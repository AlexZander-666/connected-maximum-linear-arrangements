import P71Ends

/-! Saturation of every threshold is equivalent to a local rule on each layer. -/

namespace P71
open Finset

variable {n m i : ℕ} {E : Edges}

lemma weight_le (hf : Feasible n m E) : weight E ≤ value n m := by
  rw [weight_long hf.1]
  exact sum_le_sum (fun _ hi ↦ long_bound hf hi)

lemma equality_iff (hf : Feasible n m E) :
    weight E = value n m ↔ ∀ i ∈ levels n, (long n i E).card = cap n m i := by
  rw [weight_long hf.1]
  exact sum_eq_sum_iff_of_le (fun _ hi ↦ long_bound hf hi)

lemma winner_pattern (hw : Winner n m E) : Pattern n m E := by
  obtain ⟨hf, h⟩ := hw
  have ht := (equality_iff hf).mp h
  refine ⟨hf.1, fun i hi ↦ ⟨inter_subset_right, ?_, tight_ends hf hi (ht i hi)⟩⟩
  have hi' := mem_levels.mp hi
  have hprev : (long n (i-1) E).card = cap n m (i-1) := by
    by_cases h1 : i = 1
    · subst i
      simp [long_zero hf.1, cap_zero]
    · exact ht _ (mem_levels.mpr (by omega))
  have hh := long_step hf.1 (i := i-1) (by rwa [Nat.sub_add_cancel hi'.1])
  rw [Nat.sub_add_cancel hi'.1, ht i hi, hprev] at hh
  unfold quota
  omega

lemma pattern_saturates (hp : Pattern n m E) (hi : i < n) :
    (long n i E).card = cap n m i := by
  induction i with
  | zero => rw [long_zero hp.1, card_empty, cap_zero]
  | succ i ih =>
    have hl : i+1 ∈ levels n := mem_levels.mpr ⟨by omega, hi⟩
    rw [long_step hp.1 hl, ih (by omega), (hp.2 _ hl).2.1, cap_add]

lemma pattern_winner (hn : 2 ≤ n) (hm : m ≤ n.choose 2)
    (hp : Pattern n m E) : Winner n m E := by
  have hj := pattern_saturates hp (i := n-1) (by omega)
  rw [long_last hp.1, cap_last hn hm] at hj
  have hf : Feasible n m E := ⟨hp.1, hj, pattern_linked hn hp⟩
  exact ⟨hf, (equality_iff hf).mpr fun _ hi ↦ pattern_saturates hp (mem_levels.mp hi).2⟩

/-- Exactly the fixed-position maximizers once existence is proved below. -/
theorem winner_iff (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    Winner n m E ↔ Pattern n m E :=
  ⟨winner_pattern, pattern_winner hn hm⟩

def choices (n m i : ℕ) : Finset Edges :=
  ((layer n i).powersetCard (quota n m i)).filter
    fun S ↦ need n i ≤ (S ∩ ends n i).card

@[simp] lemma mem_choices {S : Edges} : S ∈ choices n m i ↔ Rule n m i S := by
  simp only [choices, mem_filter, mem_powersetCard, Rule, and_assoc]

lemma choices_nonempty (hm : n-1 ≤ m) (hi : i ∈ levels n) :
    (choices n m i).Nonempty := by
  obtain ⟨h1, h2, h3⟩ := quota_bounds hm hi
  rw [← ends_card hi] at h3
  have hsize : quota n m i ≤ (layer n i).card := by rwa [layer_card]
  obtain ⟨D, _, hD, hd⟩ := exists_subsuperset_card_eq (empty_subset _) (by simp) h3
  obtain ⟨S, hs, hsl, ht⟩ := exists_subsuperset_card_eq (hD.trans (ends_sub hi))
    (hd.symm ▸ h1 : D.card ≤ quota n m i) hsize
  exact ⟨S, mem_choices.mpr ⟨hsl, ht, hd ▸ card_le_card (subset_inter hs hD)⟩⟩

/-- No tree choices are recorded. Each coordinate is the actual subset of one layer. -/
abbrev Profile (n m : ℕ) := (j : ↥(levels n)) → ↥(choices n m j.val)

def join (p : Profile n m) : Edges := (levels n).attach.biUnion fun j ↦ (p j).val

lemma join_space (p : Profile n m) : join p ⊆ space n := by
  intro e he
  obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
  exact ((mem_layer j.property).mp ((mem_choices.mp (p j).property).1 hj)).1

lemma joined_slice (p : Profile n m) (j : ↥(levels n)) :
    join p ∩ layer n j.val = (p j).val := by
  ext e
  constructor
  · intro h
    obtain ⟨hu, hl⟩ := mem_inter.mp h
    obtain ⟨k, _, hk⟩ := mem_biUnion.mp hu
    have he := ((mem_layer k.property).mp ((mem_choices.mp (p k).property).1 hk)).2
    have hj := ((mem_layer j.property).mp hl).2
    have hkj : k = j := Subtype.ext (he.symm.trans hj)
    subst k
    exact hk
  · intro h
    exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨j, mem_attach _ _, h⟩,
      (mem_choices.mp (p j).property).1 h⟩

lemma join_pattern (p : Profile n m) : Pattern n m (join p) := by
  refine ⟨join_space p, fun i hi ↦ ?_⟩
  have heq : join p ∩ layer n i = (p ⟨i, hi⟩).val := joined_slice p ⟨i, hi⟩
  rw [heq]
  exact mem_choices.mp (p ⟨i, hi⟩).property

def readProfile (hp : Pattern n m E) : Profile n m :=
  fun j ↦ ⟨E ∩ layer n j.val, mem_choices.mpr (hp.2 _ j.property)⟩

lemma join_read (hp : Pattern n m E) : join (readProfile hp) = E := by
  ext e
  constructor
  · intro he
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp he
    exact (mem_inter.mp hj).1
  · intro he
    have hl := level_mem (hp.1 he)
    exact mem_biUnion.mpr ⟨⟨level n e, hl⟩, mem_attach _ _,
      mem_inter.mpr ⟨he, (mem_layer hl).mpr ⟨hp.1 he, rfl⟩⟩⟩

/-- The forward and reverse maps are mutually inverse on the indicated domains. -/
def profileEquiv (hn : 2 ≤ n) (hm : m ≤ n.choose 2) :
    {E : Edges // Winner n m E} ≃ Profile n m where
  toFun E := readProfile (winner_pattern E.property)
  invFun p := ⟨join p, pattern_winner hn hm (join_pattern p)⟩
  left_inv E := Subtype.ext (join_read (winner_pattern E.property))
  right_inv p := funext fun j ↦ Subtype.ext (joined_slice p j)

theorem exists_winner (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n.choose 2) :
    ∃ E, Winner n m E := by
  have hp : Nonempty (Profile n m) := by
    exact ⟨fun j ↦ ⟨(choices_nonempty hm j.property).choose,
      (choices_nonempty hm j.property).choose_spec⟩⟩
  obtain ⟨p⟩ := hp
  exact ⟨join p, pattern_winner hn hu (join_pattern p)⟩

theorem optimum (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n.choose 2) :
    IsGreatest {z | ∃ E, Feasible n m E ∧ weight E = z} (value n m) := by
  refine ⟨exists_winner hn hm hu, ?_⟩
  rintro z ⟨E, hf, rfl⟩
  exact weight_le hf

/-- Equivalence with the ordinary definition of a maximizing graph. -/
theorem maximizer_iff (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n.choose 2) :
    (Feasible n m E ∧ ∀ F, Feasible n m F → weight F ≤ weight E) ↔ Pattern n m E := by
  rw [← winner_iff hn hu]
  constructor
  · rintro ⟨hf, h⟩
    obtain ⟨F, hg, heq⟩ := exists_winner hn hm hu
    exact ⟨hf, le_antisymm (weight_le hf) (heq ▸ h F hg)⟩
  · rintro ⟨hf, heq⟩
    exact ⟨hf, fun _ hg ↦ heq.symm ▸ weight_le hg⟩

end P71
