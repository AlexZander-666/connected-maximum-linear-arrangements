import P71Prefix
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Passage to arbitrary finite simple graphs, with the usual walk connectivity. -/

namespace P71
open Finset SimpleGraph

variable {n m : ℕ} {V : Type*}

abbrev Labeling (V : Type*) (n : ℕ) := V ≃ ↥(vertices n)

def pos (σ : Labeling V n) (x : V) : ℕ := (σ x).val

lemma pos_inj (σ : Labeling V n) : Function.Injective (pos σ) :=
  fun _ _ h ↦ σ.injective (Subtype.ext h)

lemma pos_mem (σ : Labeling V n) (x : V) : pos σ x ∈ vertices n := (σ x).property

lemma pos_surj (σ : Labeling V n) {i : ℕ} (hi : i ∈ vertices n) :
    ∃ x, pos σ x = i :=
  ⟨σ.symm ⟨i, hi⟩, congrArg Subtype.val (σ.apply_symm_apply ⟨i, hi⟩)⟩

def code (σ : Labeling V n) : Sym2 V → Edge :=
  Sym2.lift ⟨fun x y ↦ (min (pos σ x) (pos σ y), max (pos σ x) (pos σ y)),
    fun x y ↦ by dsimp only; rw [min_comm, max_comm]⟩

lemma code_pair (σ : Labeling V n) (x y : V) :
    code σ s(x,y) = (min (pos σ x) (pos σ y), max (pos σ x) (pos σ y)) := rfl

lemma code_injective (σ : Labeling V n) : Function.Injective (code σ) := by
  intro a b
  refine Sym2.inductionOn₂ a b ?_
  intro x y z w
  simp only [code_pair, Prod.mk.injEq, Sym2.eq_iff]
  intro h
  have hu : (pos σ x = pos σ z ∧ pos σ y = pos σ w) ∨
      (pos σ x = pos σ w ∧ pos σ y = pos σ z) := by omega
  simpa only [(pos_inj σ).eq_iff] using hu

def distance (σ : Labeling V n) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun x y ↦ ((pos σ x : ℤ) - (pos σ y : ℤ)).natAbs, fun _ _ ↦ by dsimp only; omega⟩

lemma code_span (σ : Labeling V n) (a : Sym2 V) : span (code σ a) = distance σ a := by
  refine Sym2.inductionOn a ?_
  intro x y
  change max (pos σ x) (pos σ y) - min (pos σ x) (pos σ y) =
    ((pos σ x : ℤ) - (pos σ y : ℤ)).natAbs
  omega

def recover (σ : Labeling V n) (E : Edges) : SimpleGraph V :=
  fromRel fun x y ↦ code σ s(x,y) ∈ E

lemma recover_adj (σ : Labeling V n) (E : Edges) (x y : V) :
    (recover σ E).Adj x y ↔ x ≠ y ∧ code σ s(x,y) ∈ E := by
  rw [recover, fromRel_adj, Sym2.eq_swap (a := y) (b := x), or_self]

lemma code_color (σ : Labeling V n) (f : ℕ → ℕ) (x y : V) :
    f (code σ s(x,y)).1 = f (code σ s(x,y)).2 ↔ f (pos σ x) = f (pos σ y) := by
  rw [code_pair]
  rcases le_total (pos σ x) (pos σ y) with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, eq_comm]

lemma constant_along_walk {G : SimpleGraph V} {x y : V} (h : G.Reachable x y)
    (c : V → ℕ) (hc : ∀ a b, G.Adj a b → c a = c b) : c x = c y := by
  rw [reachable_iff_reflTransGen] at h
  induction h with
  | refl => rfl
  | tail _ h ih => exact ih.trans (hc _ _ h)

variable [Fintype V]

noncomputable def edgeList (G : SimpleGraph V) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset

lemma edgeList_mem {G : SimpleGraph V} {x y : V} :
    s(x,y) ∈ edgeList G ↔ G.Adj x y := by
  classical
  rw [edgeList, mem_edgeFinset, mem_edgeSet]

noncomputable def place (σ : Labeling V n) (G : SimpleGraph V) : Edges :=
  (edgeList G).image (code σ)

noncomputable def arrangement (σ : Labeling V n) (G : SimpleGraph V) :=
  ∑ e ∈ edgeList G, distance σ e

lemma place_edge {σ : Labeling V n} {G : SimpleGraph V} {x y : V} :
    code σ s(x,y) ∈ place σ G ↔ G.Adj x y := by
  rw [place, mem_image]
  constructor
  · rintro ⟨a, ha, he⟩
    exact edgeList_mem.mp (code_injective σ he ▸ ha)
  · exact fun h ↦ ⟨_, edgeList_mem.mpr h, rfl⟩

lemma place_cases {σ : Labeling V n} {G : SimpleGraph V} {e : Edge} (h : e ∈ place σ G) :
    ∃ x y, G.Adj x y ∧ code σ s(x,y) = e := by
  obtain ⟨a, ha, rfl⟩ := mem_image.mp h
  revert ha
  refine Sym2.inductionOn a ?_
  exact fun x y hxy ↦ ⟨x, y, edgeList_mem.mp hxy, rfl⟩

lemma place_space (σ : Labeling V n) (G : SimpleGraph V) : place σ G ⊆ space n := by
  intro e he
  obtain ⟨x, y, hxy, rfl⟩ := place_cases he
  have hx := mem_vertices.mp (pos_mem σ x)
  have hy := mem_vertices.mp (pos_mem σ y)
  have hne := (pos_inj σ).ne hxy.ne
  rw [mem_space, code_pair]
  dsimp
  omega

lemma place_card (σ : Labeling V n) (G : SimpleGraph V) :
    (place σ G).card = (edgeList G).card := card_image_of_injective _ (code_injective σ)

lemma place_weight (σ : Labeling V n) (G : SimpleGraph V) :
    weight (place σ G) = arrangement σ G := by
  rw [weight, place, sum_image (code_injective σ).injOn]
  exact sum_congr rfl fun e _ ↦ code_span σ e

lemma recover_place (σ : Labeling V n) (G : SimpleGraph V) :
    recover σ (place σ G) = G := by
  apply SimpleGraph.ext
  funext x y
  rw [eq_iff_iff, recover_adj, place_edge]
  exact ⟨And.right, fun ha ↦ ⟨ha.ne, ha⟩⟩

lemma place_recover (σ : Labeling V n) {E : Edges} (he : E ⊆ space n) :
    place σ (recover σ E) = E := by
  ext e
  constructor
  · intro h
    obtain ⟨x, y, hxy, rfl⟩ := place_cases h
    exact ((recover_adj σ E x y).mp hxy).2
  · intro h
    have hv := mem_space.mp (he h)
    obtain ⟨x, hx⟩ := pos_surj σ (i := e.1) (mem_vertices.mpr (by omega))
    obtain ⟨y, hy⟩ := pos_surj σ (i := e.2) (mem_vertices.mpr (by omega))
    have hne : x ≠ y := by intro heq; subst x; omega
    have hcode : code σ s(x,y) = e := by
      rw [code_pair, hx, hy, min_eq_left hv.2.1.le, max_eq_right hv.2.1.le]
    exact hcode ▸ (place_edge.mpr ((recover_adj σ E x y).mpr ⟨hne, hcode.symm ▸ h⟩) :
      code σ s(x,y) ∈ place σ (recover σ E))

/-- Color connectivity for the position set is precisely graph connectivity. -/
theorem linked_iff (hn : 2 ≤ n) (σ : Labeling V n) (G : SimpleGraph V) :
    Linked n (place σ G) ↔ G.Connected := by
  classical
  obtain ⟨r, hr⟩ := pos_surj σ (i := 1) (mem_vertices.mpr (by omega))
  constructor
  · intro h
    let c (x : V) := if G.Reachable r x then (1 : ℕ) else 0
    let f (i : ℕ) := if hi : i ∈ vertices n then c (σ.symm ⟨i, hi⟩) else 0
    have heq (x : V) : f (pos σ x) = c x := by
      unfold f
      rw [dif_pos (pos_mem σ x)]
      exact congrArg c (σ.symm_apply_apply x)
    have hconst : ∀ e ∈ place σ G, f e.1 = f e.2 := by
      intro e he
      obtain ⟨x, y, hxy, rfl⟩ := place_cases he
      rw [code_color, heq, heq]
      have hx : G.Reachable r x ↔ G.Reachable r y :=
        ⟨fun p ↦ p.trans hxy.reachable, fun p ↦ p.trans hxy.reachable.symm⟩
      simp [c, hx]
    rw [connected_iff_exists_forall_reachable]
    refine ⟨r, fun x ↦ ?_⟩
    have hx := h f hconst _ (pos_mem σ x)
    have hr' : f 1 = c r := hr ▸ heq r
    rw [heq, hr'] at hx
    by_contra hneg
    simp [c, hneg] at hx
  · intro hc f hf i hi
    obtain ⟨x, rfl⟩ := pos_surj σ hi
    have hcol : ∀ a b, G.Adj a b → f (pos σ a) = f (pos σ b) :=
      fun a b hab ↦ (code_color σ f a b).mp (hf _ (place_edge.mpr hab))
    have hx : f (pos σ x) = f (pos σ r) :=
      constant_along_walk (hc x r) (fun a ↦ f (pos σ a)) hcol
    rwa [hr] at hx

theorem place_feasible (hn : 2 ≤ n) (σ : Labeling V n) (G : SimpleGraph V) :
    Feasible n m (place σ G) ↔ (edgeList G).card = m ∧ G.Connected := by
  rw [Feasible, place_card, linked_iff hn, and_iff_right (place_space σ G)]

/-- The full optimum over graphs and bijective labelings on any fixed vertex set of size n. -/
theorem labeled_optimum (hn : 2 ≤ n) (hm : n-1 ≤ m) (hu : m ≤ n.choose 2)
    (σ : Labeling V n) :
    IsGreatest {z | ∃ (G : SimpleGraph V) (τ : Labeling V n),
      (edgeList G).card = m ∧ G.Connected ∧ arrangement τ G = z} (value n m) := by
  constructor
  · obtain ⟨E, hf, he⟩ := exists_winner hn hm hu
    let G := recover σ E
    have hp : place σ G = E := place_recover σ hf.1
    have hg := (place_feasible (m := m) hn σ G).mp (by rwa [hp])
    refine ⟨G, σ, hg.1, hg.2, ?_⟩
    rw [← place_weight, hp, he]
  · rintro z ⟨G, τ, hc, hg, rfl⟩
    rw [← place_weight]
    exact weight_le ((place_feasible hn τ G).mpr ⟨hc, hg⟩)

theorem labeled_equality (hn : 2 ≤ n) (hu : m ≤ n.choose 2)
    (σ : Labeling V n) (G : SimpleGraph V) :
    ((edgeList G).card = m ∧ G.Connected ∧ arrangement σ G = value n m) ↔
      Pattern n m (place σ G) := by
  rw [← winner_iff hn hu, Winner, place_feasible hn, place_weight, and_assoc]

end P71
