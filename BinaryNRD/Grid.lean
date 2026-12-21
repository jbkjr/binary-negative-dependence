module

public import BinaryNRD.Abstract
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! A signed sum on a small rectangular count grid.
A lower bound for arbitrary upper sets follows by inspecting the top of
the first row. Either the last column is full or the first row is empty. -/

@[expose] public section

namespace BinaryNRD
open Finset

abbrev Grid := ℕ → ℕ → ℤ

def series (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | n+1 => series f n + f n

def box (v : Grid) (n m : ℕ) : ℤ := series (fun j => series (fun i => v i j) n) m

/-- Starting at row a, take n rows and the first m columns. -/
def lower (v : Grid) : ℕ → ℕ → ℕ → ℤ
  | 0, _, _ => 0
  | n+1, a, m => Nat.rec 0 (fun j prev =>
      min (prev + series (fun i => v (a+i) j) (n+1)) (lower v n (a+1) (j+1))) m

def weighted (r s : ℕ) (p : Grid) : Grid :=
  fun i j => (r.choose i : ℤ) * (s.choose j : ℤ) * p i j

def volume (r s : ℕ) (p : Grid) : ℤ := box (weighted r s p) (r+1) (s+1)

def bump (a b : ℕ) : Grid := fun i j => if i = a then (if j = b then 1 else 0) else 0

/-- To test strictness, debit the top by one. It belongs to every nonempty
upper set. Credit the bottom by one so the full set can still pass. -/
def adjusted (r s : ℕ) (p q : Grid) (k : ℤ) : Grid :=
  let P := volume r s p
  let Q := volume r s q
  fun i j => P * weighted r s q i j - Q * weighted r s p i j +
    k * bump 0 0 i j - k * bump r s i j

def passes (r s : ℕ) (p q : Grid) (k : ℤ) : Bool :=
  decide (0 ≤ lower (adjusted r s p q k) (r+1) 0 (s+1))

theorem series_eq (f : ℕ → ℤ) (n : ℕ) : series f n = ∑ i ∈ range n, f i := by
  induction n with
  | zero => simp [series]
  | succ n ih => rw [series, ih, sum_range_succ]

theorem box_eq (v : Grid) (n m : ℕ) :
    box v n m = ∑ j ∈ range m, ∑ i ∈ range n, v i j := by simp [box,series_eq]

theorem lower_succ (v : Grid) (n a m : ℕ) :
    lower v (n+1) a (m+1) = min (lower v (n+1) a m +
      series (fun i => v (a+i) m) (n+1)) (lower v n (a+1) (m+1)) := by
  rfl

open scoped Classical
noncomputable def restrictGrid (v : Grid) (E : ℕ → ℕ → Prop) : Grid := fun i j => if E i j then v i j else 0

def Increasing (E : ℕ → ℕ → Prop) : Prop :=
  ∀ ⦃i j i' j'⦄, i ≤ i' → j ≤ j' → E i j → E i' j'

theorem lower_le (v : Grid) {E : ℕ → ℕ → Prop} (he : Increasing E) (n a m : ℕ) :
    lower v n a m ≤ ∑ j ∈ range m, ∑ i ∈ range n, restrictGrid v E (a+i) j := by
  classical
  induction n generalizing a m with
  | zero => simp [lower]
  | succ n ih =>
    induction m with
    | zero => simp [lower]
    | succ m im =>
      rw [lower_succ]
      by_cases ha : E a m
      · apply le_trans (min_le_left _ _)
        rw [sum_range_succ, series_eq]
        refine add_le_add im (le_of_eq (sum_congr rfl fun i _ => ?_))
        simp [restrictGrid, he (Nat.le_add_right a i) le_rfl ha]
      · apply le_trans (min_le_right _ _)
        apply le_trans (ih (a+1) (m+1))
        apply le_of_eq
        refine sum_congr rfl fun j hj => ?_
        have h : ¬E a j := fun h' => ha (he le_rfl (Nat.le_of_lt_succ (mem_range.mp hj)) h')
        rw [sum_range_succ' (fun i => restrictGrid v E (a+i) j)]
        simp only [show restrictGrid v E a j = 0 by simp [restrictGrid,h], add_zero]
        exact sum_congr rfl fun i _ => by rw [show a+1+i = a+(i+1) by omega]

theorem box_bump (n m a b : ℕ) {E : ℕ → ℕ → Prop} (ha : a < n) (hb : b < m) :
    box (restrictGrid (bump a b) E) n m = if E a b then 1 else 0 := by
  classical
  rw [box_eq]
  rw [sum_eq_single_of_mem b (mem_range.mpr hb)]
  · rw [sum_eq_single_of_mem a (mem_range.mpr ha)]
    · simp [restrictGrid,bump]
    · intro i _ hi
      simp [restrictGrid,bump,hi]
  · intro j _ hj
    exact sum_eq_zero fun i _ => by simp [restrictGrid,bump,hj]

theorem passed {r s : ℕ} {p q : Grid} {k : ℤ} (h : passes r s p q k = true)
    {E : ℕ → ℕ → Prop} (he : Increasing E) (h0 : ¬ E 0 0) (h1 : E r s) :
    k ≤ volume r s p * volume r s (restrictGrid q E) -
      volume r s q * volume r s (restrictGrid p E) := by
  classical
  have h' : 0 ≤ lower (adjusted r s p q k) (r+1) 0 (s+1) := of_decide_eq_true h
  have hn := h'.trans (lower_le _ he (r+1) 0 (s+1))
  have hb : 0 ≤ box (restrictGrid (adjusted r s p q k) E) (r+1) (s+1) := by
    simpa only [box_eq, Nat.zero_add] using hn
  have id : box (restrictGrid (adjusted r s p q k) E) (r+1) (s+1) =
      volume r s p * volume r s (restrictGrid q E) -
      volume r s q * volume r s (restrictGrid p E) +
      k * box (restrictGrid (bump 0 0) E) (r+1) (s+1) -
      k * box (restrictGrid (bump r s) E) (r+1) (s+1) := by
    simp only [volume, box_eq, mul_sum, ← sum_sub_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    by_cases hc : E i j <;> simp [hc, restrictGrid, adjusted, weighted, volume, box_eq]
  rw [id, box_bump _ _ _ _ (by omega) (by omega), box_bump _ _ _ _ (by omega) (by omega)] at hb
  simp only [h0,h1, ↓reduceIte, mul_zero, add_zero, mul_one] at hb
  exact sub_nonneg.mp hb

end BinaryNRD
