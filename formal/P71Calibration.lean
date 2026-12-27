import P71Domain

/-! Checks at the tree and one-extra-edge boundaries, derived from the same caps. -/

namespace P71
open Finset

variable {n i : ℕ}

lemma sum_odd (k : ℕ) : ∑ i ∈ Icc 1 k, (2*i-1) = k*k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [icc_step, sum_insert (by simp), ih]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

lemma tree_split (hn : 2 ≤ n) :
    value n (n-1) = n/2 * (n/2) + (n-1-n/2)*(n-1) := by
  have hor : levels n = Icc 1 (n/2) ∪ Icc (n/2+1) (n-1) := by
    ext x
    simp only [mem_levels, mem_union, mem_Icc]
    omega
  have hd : Disjoint (Icc 1 (n/2)) (Icc (n/2+1) (n-1)) := by
    simp only [disjoint_left, mem_Icc]
    omega
  unfold value
  rw [hor, sum_union hd]
  congr 1
  · rw [← sum_odd]
    apply sum_congr rfl
    intro i hi
    rw [mem_Icc] at hi
    rw [tree_cap, rankAt]
    omega
  · have hh (i : ℕ) (hi : i ∈ Icc (n/2+1) (n-1)) : cap n (n-1) i = n-1 := by
      rw [mem_Icc] at hi
      rw [tree_cap, rankAt]
      omega
    rw [sum_const_nat hh, Nat.card_Icc, show n-1+1-(n/2+1) = n-1-n/2 by omega]

theorem tree_value (hn : 2 ≤ n) :
    value n (n-1) = (3*(n-1)^2+1)/4 := by
  rw [tree_split hn, Nat.pow_two]
  by_cases hh : n%2 = 1
  · let a := n/2
    have h1 : n-1-n/2 = a := by omega
    have h2 : n-1 = a+a := by omega
    rw [h1, h2]
    change a*a+a*(a+a) = (3*((a+a)*(a+a))+1)/4
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  · let a := n/2-1
    have h1 : n-1-n/2 = a := by omega
    have h2 : n-1 = a+a+1 := by omega
    have h3 : n/2 = a+1 := by omega
    rw [h1, h2, h3]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul]
    omega

lemma tri_ge_twice (hi : 3 ≤ i) : 2*i ≤ tri i := by
  induction i, hi using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [tri_succ]; omega

lemma one_more_cap (hn : 5 ≤ n) (i : ℕ) :
    cap n n i = rankAt n i + if 3 ≤ i then 1 else 0 := by
  by_cases h : 3 ≤ i
  · have ht := tri_ge_twice h
    rw [if_pos h, cap, rankAt]
    omega
  · rw [if_neg h]
    have hc : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases hc with rfl | rfl | rfl <;> simp only [cap, rankAt, tri_eq] <;> omega

theorem one_more_value (hn : 5 ≤ n) :
    value n n = value n (n-1) + (n-3) := by
  have hI : (levels n).filter (fun i ↦ 3 ≤ i) = Icc 3 (n-1) := by
    ext i
    simp only [mem_filter, mem_levels, mem_Icc]
    omega
  simp only [value, one_more_cap hn, tree_cap, sum_add_distrib]
  rw [← card_filter, hI, Nat.card_Icc, show n-1+1-3 = n-3 by omega]

lemma one_more_quota (hn : 5 ≤ n) (i : ℕ) :
    quota n n i = need n i + if i = 3 then 1 else 0 := by
  simp only [quota, one_more_cap hn, need, rankAt]
  split_ifs <;> omega

theorem one_more_count (hn : 6 ≤ n) : count n n = count n (n-1) := by
  apply prod_congr rfl
  intro i hi
  by_cases h : i = 3
  · subst i
    have hh := tree_factor hi
    rw [hh, if_neg (by omega)]
    simp only [factor, one_more_quota (show 5 ≤ n by omega), need_outer hi (by omega)]
    decide
  · have he : quota n n i = quota n (n-1) i := by
      rw [one_more_quota (by omega), if_neg h, tree_quota, Nat.add_zero]
    simp only [factor, he]

theorem two_positions : value 2 1 = 1 ∧ count 2 1 = 1 := by decide

theorem five_positions : value 5 5 = 14 ∧ count 5 5 = 3 := by decide

end P71
