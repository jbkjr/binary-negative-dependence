module

public import BinaryNRD.Reduction
public import BinaryNRD.Tests

/-! Translate the executable checks back to all labelled faces. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace BinaryNRD

variable {ι : Type} [DecidableEq ι] [Fintype ι]
set_option linter.unusedSectionVars false

def localGrid (c : ι → Bool) (a : Word ι) (p : Grid) : Grid :=
  off p (count c a false) (count c a true)

variable {a S : Word ι} {i : ι} {c : ι → Bool} {p t : Grid} {U : ℤ}

theorem total_shift (ha : Disjoint a S) (c : ι → Bool) (v : Grid) :
    total S (shift a (liftGrid c v)) = total S (liftGrid c (localGrid c a v)) :=
  sum_congr rfl fun _ hx => shifted ha c v hx

theorem obs_shift (ha : Disjoint a S) (c : ι → Bool) (v : Grid) (E : Set (Word ι)) :
    obs S (shift a (liftGrid c v)) E = obs S (liftGrid c (localGrid c a v)) E := by
  refine sum_congr rfl fun x hx => ?_
  have h : shift a (liftGrid c v) x = liftGrid c (localGrid c a v) x := shifted ha c v hx
  rw [h]

theorem delta_shift (ha : Disjoint a S) (c : ι → Bool) (v w : Grid) (E : Set (Word ι)) :
    delta S (shift a (liftGrid c v)) (shift a (liftGrid c w)) E =
    delta S (liftGrid c (localGrid c a v)) (liftGrid c (localGrid c a w)) E := by
  simp only [delta, total_shift ha, obs_shift ha]

theorem top_iff (c : ι → Bool) (x : Word ι) :
    (count c x false = count c univ false ∧ count c x true = count c univ true) ↔
      x = univ := by
  constructor
  · rintro ⟨hf,ht⟩
    apply eq_of_subset_of_card_le (subset_univ _)
    rw [← count_sum c x, ← count_sum c univ, hf, ht]
  · intro h; simp [h]

theorem delta_raised (c : ι → Bool) (p t : Grid) (a S : Word ι) (U : ℤ)
    (E : Set (Word ι)) :
    delta S (shift a (liftGrid c p))
      (shift a (liftGrid c (raised t U (count c univ false) (count c univ true)))) E =
    2 * delta S (shift a (liftGrid c p)) (shift a (liftGrid c t)) E +
    3 * delta S (shift a (liftGrid c p)) (shift a (spike U)) E := by
  let v := shift a (liftGrid c t)
  let u := shift a (spike U)
  have eq : shift a (liftGrid c (raised t U (count c univ false) (count c univ true))) =
      fun x => 2 * v x + 3 * u x := by
    funext x
    simp only [shift,liftGrid,raised,top_iff,v,u,spike]
  have h₁ : total S (fun x => 2 * v x + 3 * u x) = 2 * total S v + 3 * total S u := by
    simp only [total, sum_add_distrib, mul_sum]
  have h₂ : obs S (fun x => 2 * v x + 3 * u x) E = 2 * obs S v E + 3 * obs S u E := by
    unfold obs
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => by by_cases hx : x ∈ E <;> simp [hx]
  unfold delta
  rw [eq,h₁,h₂]
  unfold v u
  ring

def Checked (c : ι → Bool) (p t : Grid) (U : ℤ) : Prop :=
  checks (count c univ false) (count c univ true) p t U = true

theorem face_checked (hk : Checked c p t U) (ha : Disjoint a S) :
    faceTest (count c univ false) (count c univ true) p t U
      (count c a false) (count c a true) (count c S false) (count c S true) = true := by
  apply face_ok hk <;> rw [← count_add c _ ha] <;> exact count_le _ _ (subset_univ _)

theorem bit_checked (hk : Checked c p t U) (ha : Disjoint a S) (hi : i ∉ a) (hs : i ∉ S) :
    bitTest (count c S false) (count c S true) (localGrid c a p) (localGrid c (insert i a) p)
      (localGrid c a t) (localGrid c (insert i a) t) = true := by
  have hb := face_checked hk ha
  have hlt : count c a (c i) + count c S (c i) < count c univ (c i) := by
    have hn : i ∉ a ∪ S := by simp [hi,hs]
    have hh := count_le c (c i) (subset_univ (insert i (a ∪ S)))
    rw [count_insert c _ hn, count_add c _ ha] at hh
    simpa only [↓reduceIte, Nat.succ_le_iff] using hh
  unfold faceTest at hb
  simp only [Bool.and_eq_true_iff] at hb
  cases he : c i with
  | false =>
    rw [he] at hlt
    simpa [localGrid,count_insert c _ hi,he,hlt] using hb.1.2
  | true =>
    rw [he] at hlt
    simpa [localGrid,count_insert c _ hi,he,hlt] using hb.2

theorem boost_checked (hk : Checked c p t U) (ha : Disjoint a S)
    {E : Set (Word ι)} (he : IsUpperSet E) (hp : Proper S E) :
    (if a ∪ S = univ then (1 : ℤ) else 0) ≤
    2 * delta S (shift a (liftGrid c p)) (shift a (liftGrid c t)) E +
    3 * delta S (shift a (liftGrid c p)) (shift a (spike U)) E := by
  have hb := face_checked hk ha
  unfold faceTest at hb
  simp only [Bool.and_eq_true_iff] at hb
  have h := hb.1.1
  simp only [← count_add c false ha, ← count_add c true ha, top_iff] at h
  rw [← delta_raised, delta_shift ha]
  exact grid_bound h he hp

/-- Tests on the four counts imply all three hypotheses on the labelled half. -/
theorem half_checked (hk : Checked c p t U) : Half (liftGrid c p) (liftGrid c t) U := by
  constructor
  · intro x
    have h := pin_ok hk (count_le c false (subset_univ x)) (count_le c true (subset_univ x))
    exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  · exact of_decide_eq_true (Bool.and_eq_true_iff.mp hk).1
  · intro a S i ha hi hs E he hp
    have h := (Bool.and_eq_true_iff.mp (bit_checked hk ha hi hs)).1
    have h' := grid_bound h he hp
    have hd := disjoint_insert_left.mpr ⟨hs,ha⟩
    unfold delta at h' ⊢
    simp only [obs_shift ha, obs_shift hd, total_shift ha, total_shift hd]
    exact h'
  · intro a S i ha hi hs
    have h := (Bool.and_eq_true_iff.mp (bit_checked hk ha hi hs)).2
    have hd := disjoint_insert_left.mpr ⟨hs,ha⟩
    simp only [total_shift ha, total_shift hd, total_grid]
    exact of_decide_eq_true h
  · intro a S ha E he hp
    have h := boost_checked hk ha he hp
    dsimp only
    by_cases htop : a ∪ S = univ
    · simp only [htop, ↓reduceIte] at h
      exact ⟨(show (0 : ℤ) ≤ 1 by decide).trans h, fun _ => h⟩
    · simp only [htop, ↓reduceIte] at h
      exact ⟨h,fun h' => (htop h').elim⟩

#print axioms BinaryNRD.half_checked

end BinaryNRD
