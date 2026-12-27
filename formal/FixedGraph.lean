import P71

/-! Characterization of fixed graphs attaining the global optimum over labelings. -/

namespace P71

/-- A connected graph with the prescribed edge count attains the global maximum over
its labelings exactly when some labeling realizes the layer pattern. -/
theorem fixed_graph {n m : ℕ} {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hn : 2 ≤ n) (hm : n - 1 ≤ m) (hu : m ≤ n.choose 2)
    (hc : (edgeList G).card = m) (hg : G.Connected) :
    IsGreatest {z | ∃ σ : Labeling V n, arrangement σ G = z} (value n m) ↔
      ∃ σ : Labeling V n, Pattern n m (place σ G) := by
  constructor
  · intro h
    obtain ⟨σ, he⟩ := h.1
    exact ⟨σ, (labeled_equality hn hu σ G).mp ⟨hc, hg, he⟩⟩
  · rintro ⟨σ, hp⟩
    refine ⟨⟨σ, ((labeled_equality hn hu σ G).mpr hp).2.2⟩, ?_⟩
    rintro z ⟨τ, he⟩
    exact (labeled_optimum hn hm hu σ).2 ⟨G, τ, hc, hg, he⟩

end P71
