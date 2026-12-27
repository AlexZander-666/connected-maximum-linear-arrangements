import P71

/-! Explicit propositions for independent checks of the paper. -/
namespace P71
open Finset

def MainStatement : Prop :=
  ∀ {n m : ℕ}, 2 ≤ n → n - 1 ≤ m → m ≤ n * (n - 1) / 2 →
    IsGreatest {z | ∃ E, Feasible n m E ∧ weight E = z}
      (∑ i ∈ Icc 1 (n-1), min (i*(i+1)/2) (m-(n-2*i))) ∧
    (∀ E, E ∈ maximizers n m ↔ E ⊆ space n ∧ ∀ i ∈ levels n,
        (E ∩ layer n i).card = quota n m i ∧
        need n i ≤ (E ∩ layer n i ∩ ends n i).card) ∧
    (maximizers n m).card =
      ∏ i ∈ levels n, ∑ j ∈ Icc (need n i) (min (min 2 i) (quota n m i)),
        (min 2 i).choose j * (i - min 2 i).choose (quota n m i - j)

def ExtensionStatement : Prop :=
  ∀ {n m : ℕ} {F W : Edges}, 2 ≤ n → n-1 ≤ m → m ≤ n.choose 2 →
    F ⊆ W → W ⊆ space n →
    ((∃ E ∈ maximizers n m, F ⊆ E ∧ E ⊆ W) ↔
      ∀ i ∈ levels n, Room (ends n i) (F ∩ layer n i) (W ∩ layer n i)
        (quota n m i) (need n i))

def LabelStatement : Prop :=
  ∀ {n m : ℕ} {V : Type*} [Fintype V], 2 ≤ n → m ≤ n.choose 2 →
    ∀ (σ : Labeling V n) (G : SimpleGraph V),
    ((edgeList G).card = m ∧ G.Connected ∧ arrangement σ G = value n m) ↔
      Pattern n m (place σ G)

theorem main_checked : MainStatement := fun hn hm hu ↦ solution hn hm hu
theorem extension_checked : ExtensionStatement :=
  fun hn hm hu hf hw ↦ extend_iff hn hm hu hf hw
theorem labels_checked : LabelStatement :=
  fun hn hu σ G ↦ labeled_equality hn hu σ G

end P71
