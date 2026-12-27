import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-! Fixed positions, spans, and long-edge thresholds. -/

namespace P71
open Finset

abbrev Edge := ℕ × ℕ
abbrev Edges := Finset Edge

def vertices (n : ℕ) := Icc 1 n
def levels (n : ℕ) := Icc 1 (n - 1)

def space (n : ℕ) : Edges :=
  ((vertices n) ×ˢ (vertices n)).filter fun e ↦ e.1 < e.2

def span (e : Edge) := e.2 - e.1

def weight (E : Edges) := ∑ e ∈ E, span e

/-- For an undirected graph, every coloring constant along edges is constant. -/
def Linked (n : ℕ) (E : Edges) : Prop :=
  ∀ f : ℕ → ℕ, (∀ e ∈ E, f e.1 = f e.2) → ∀ x ∈ vertices n, f x = f 1

def Feasible (n m : ℕ) (E : Edges) : Prop :=
  E ⊆ space n ∧ E.card = m ∧ Linked n E

def level (n : ℕ) (e : Edge) := n - span e

def layer (n i : ℕ) : Edges := (Icc 1 i).image fun j ↦ (j, j + (n - i))

def ends (n i : ℕ) : Edges := {(1, n - i + 1), (i, n)}

def long (n i : ℕ) (E : Edges) := E.filter fun e ↦ level n e ≤ i

def tri (i : ℕ) := (i + 1).choose 2
def rankAt (n i : ℕ) := min n (2*i) - 1
def need (n i : ℕ) := rankAt n i - rankAt n (i-1)
def cap (n m i : ℕ) := min (tri i) (m - (n - 2*i))
def quota (n m i : ℕ) := cap n m i - cap n m (i-1)
def value (n m : ℕ) := ∑ i ∈ levels n, cap n m i

/-- A layer is paid for by its actual set of edges, with no designated tree witness. -/
def Rule (n m i : ℕ) (S : Edges) : Prop :=
  S ⊆ layer n i ∧ S.card = quota n m i ∧ need n i ≤ (S ∩ ends n i).card

def Pattern (n m : ℕ) (E : Edges) : Prop :=
  E ⊆ space n ∧ ∀ i ∈ levels n, Rule n m i (E ∩ layer n i)

def Winner (n m : ℕ) (E : Edges) : Prop := Feasible n m E ∧ weight E = value n m

variable {n i m : ℕ} {e : Edge} {E : Edges}

@[simp] lemma mem_vertices : i ∈ vertices n ↔ 1 ≤ i ∧ i ≤ n := mem_Icc

@[simp] lemma mem_levels : i ∈ levels n ↔ 1 ≤ i ∧ i < n := by
  simp only [levels, mem_Icc]
  omega

@[simp] lemma mem_space : e ∈ space n ↔ 1 ≤ e.1 ∧ e.1 < e.2 ∧ e.2 ≤ n := by
  simp only [space, mem_filter, mem_product, mem_vertices]
  omega

lemma level_mem (he : e ∈ space n) : level n e ∈ levels n := by
  rw [mem_space] at he
  rw [mem_levels]
  unfold level span
  omega

lemma mem_layer (hi : i ∈ levels n) :
    e ∈ layer n i ↔ e ∈ space n ∧ level n e = i := by
  rw [mem_levels] at hi
  rw [layer, mem_image, mem_space]
  unfold level span
  constructor
  · rintro ⟨j, hj, rfl⟩
    rw [mem_Icc] at hj
    dsimp
    omega
  · intro h
    refine ⟨e.1, mem_Icc.mpr (by omega), Prod.ext rfl ?_⟩
    dsimp
    omega

lemma layer_card (n i : ℕ) : (layer n i).card = i := by
  unfold layer
  rw [card_image_of_injective _ (by intro x y h; exact congrArg Prod.fst h), Nat.card_Icc]
  omega

lemma ends_sub (hi : i ∈ levels n) : ends n i ⊆ layer n i := by
  have h := mem_levels.mp hi
  intro e he
  rw [mem_layer hi, mem_space]
  simp only [ends, mem_insert, mem_singleton] at he
  unfold level span
  rcases he with rfl | rfl <;> dsimp <;> omega

lemma ends_card (hi : i ∈ levels n) : (ends n i).card = min 2 i := by
  have h := mem_levels.mp hi
  by_cases h1 : i = 1
  · subst i
    simp [ends, Nat.sub_add_cancel (show 1 ≤ n by omega)]
  · rw [ends, card_pair (by intro he; have := congrArg Prod.fst he; dsimp at this; omega)]
    omega

lemma tri_succ (i : ℕ) : tri (i+1) = tri i + (i+1) := by
  unfold tri
  rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

@[simp] lemma tri_zero : tri 0 = 0 := rfl

lemma rank_step (n i : ℕ) :
    rankAt n i ≤ rankAt n (i+1) ∧ rankAt n (i+1) ≤ rankAt n i + min 2 (i+1) := by
  unfold rankAt
  omega

lemma rank_tri (n i : ℕ) : rankAt n i ≤ tri i := by
  induction i with
  | zero => simp [rankAt]
  | succ i ih =>
    rw [tri_succ]
    have h := rank_step n i
    omega

lemma cap_form (hm : n-1 ≤ m) (hi : i ∈ levels n) :
    cap n m i = min (tri i) (rankAt n i + (m+1-n)) := by
  rw [mem_levels] at hi
  unfold cap rankAt
  omega

lemma cap_zero (n m : ℕ) : cap n m 0 = 0 := by simp [cap]

lemma cap_add (n m i : ℕ) :
    cap n m i + quota n m (i+1) = cap n m (i+1) := by
  simp only [quota, Nat.add_sub_cancel, cap, tri_succ]
  omega

lemma quota_bounds (hm : n-1 ≤ m) (hi : i ∈ levels n) :
    need n i ≤ quota n m i ∧ quota n m i ≤ i ∧ need n i ≤ min 2 i := by
  have h := mem_levels.mp hi
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show i ≠ 0 by omega)
  have hs := rank_step n j
  have ht := rank_tri n j
  simp only [need, quota, Nat.succ_eq_add_one, Nat.add_sub_cancel]
  rw [cap_form hm hi, tri_succ]
  by_cases hz : j = 0
  · subst j
    rw [cap_zero]
    simp [rankAt]
  · rw [cap_form hm (mem_levels.mpr (by omega))]
    simp only [Nat.succ_eq_add_one] at *
    omega

lemma cap_last (hn : 2 ≤ n) (hm : m ≤ n.choose 2) : cap n m (n-1) = m := by
  unfold cap tri
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  omega

lemma long_zero (hs : E ⊆ space n) : long n 0 E = ∅ := by
  ext e
  simp only [long, mem_filter, notMem_empty, iff_false]
  rintro ⟨he, hl⟩
  have := mem_levels.mp (level_mem (hs he))
  omega

lemma long_last (hs : E ⊆ space n) : long n (n-1) E = E := by
  apply filter_true_of_mem
  intro e he
  have := mem_levels.mp (level_mem (hs he))
  omega

lemma long_step (hs : E ⊆ space n) (hi : i+1 ∈ levels n) :
    (long n (i+1) E).card = (long n i E).card + (E ∩ layer n (i+1)).card := by
  have h : long n (i+1) E = long n i E ∪ (E ∩ layer n (i+1)) := by
    ext e
    simp only [long, mem_union, mem_inter, mem_filter, mem_layer hi]
    by_cases he : e ∈ E
    · simp only [he, hs he, true_and]
      omega
    · simp [he]
  rw [h, card_union_of_disjoint]
  rw [disjoint_left]
  intro e he he'
  simp only [long, mem_filter, mem_inter, mem_layer hi] at he he'
  omega

lemma long_space (hi : i < n) : (long n i (space n)).card = tri i := by
  induction i with
  | zero => rw [long_zero (Subset.rfl), card_empty, tri_zero]
  | succ i ih =>
    have h : i+1 ∈ levels n := mem_levels.mpr ⟨by omega, hi⟩
    have hsub : layer n (i+1) ⊆ space n := fun _ he ↦ ((mem_layer h).mp he).1
    rw [long_step Subset.rfl h, ih (by omega), inter_eq_right.mpr hsub, layer_card, tri_succ]

lemma weight_long (hs : E ⊆ space n) :
    weight E = ∑ i ∈ levels n, (long n i E).card := by
  simp only [long, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro e he
  have h := mem_levels.mp (level_mem (hs he))
  have hh : (levels n).filter (fun i ↦ level n e ≤ i) = Icc (level n e) (n-1) := by
    ext i
    simp only [mem_filter, mem_levels, mem_Icc]
    omega
  rw [← card_filter, hh, Nat.card_Icc]
  unfold level at *
  omega

end P71
