module

public import BinaryNRD.Definitions
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Sets
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.Tactic.Convert
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Integer determinants. We need the comparison for all sufficiently large
integers M. Finiteness will make the bound uniform over pinnings and events. -/

@[expose] public section

open Finset Filter
namespace BinaryNRD

def perturb (t u r v : ℤ) : ℤ := -2*t*v - 2*u*r - 3*u*v

def mix (m p t u q r v : ℤ) : ℤ := m*p*q + perturb t u r v

theorem mix_swap (m p t u q r v : ℤ) : mix m p t u q r v = mix m q r v p t u := by
  unfold mix perturb
  ring

theorem large_lin (a b : ℤ) (ha : 0 < a) : ∀ᶠ m : ℤ in atTop, 0 < m*a+b := by
  filter_upwards [eventually_gt_atTop (-b), eventually_gt_atTop (0 : ℤ)] with m hm hm'
  have h : 1 ≤ a := ha
  have := mul_le_mul_of_nonneg_left h hm'.le
  linarith

theorem large_quad (a b c : ℤ) (ha : 0 < a) :
    ∀ᶠ m : ℤ in atTop, 0 < m^2*a + m*b + c := by
  filter_upwards [large_lin a b ha, eventually_gt_atTop (-c),
    eventually_gt_atTop (0 : ℤ)] with m h hm hm'
  have h' : 1 ≤ m*a+b := h
  have := mul_le_mul_of_nonneg_left h' hm'.le
  linarith

/-- Rows 0 and 1 correspond to the two values of the new pinned bit.
Columns are the upper event and the whole second face. -/
def rect (m a b c d e f x y z X Y Z : ℤ) : ℤ :=
  mix m a b c x y z * mix m d e f X Y Z -
  mix m d e f x y z * mix m a b c X Y Z

theorem rect_expand (m a b c d e f x y z X Y Z : ℤ) :
    rect m a b c d e f x y z X Y Z =
    m * (2*(a*e-d*b)*(X*z-x*Z) + (a*f-d*c)*(2*(X*y-x*Y)+3*(X*z-x*Z))) +
      4*(c*e-b*f)*(Z*y-z*Y) := by
  unfold rect mix perturb
  ring

/-- If either top is absent, the constant coefficient vanishes.
If both are present, the second term of the linear coefficient is positive. -/
theorem rect_good (a b c d e f x y z X Y Z : ℤ)
    (ht : 0 ≤ a*e-d*b)
    (hu : (c = 0 ∧ f = 0) ∨ 0 < a*f-d*c)
    (hv : 0 ≤ 2*(X*y-x*Y)+3*(X*z-x*Z))
    (hz : (z = 0 ∧ Z = 0) ∨ (0 < X*z-x*Z ∧ 0 < 2*(X*y-x*Y)+3*(X*z-x*Z))) :
    ∀ᶠ m : ℤ in atTop, 0 ≤ rect m a b c d e f x y z X Y Z := by
  simp only [rect_expand]
  rcases hu with ⟨rfl, rfl⟩ | hu
  · have hz' : 0 ≤ X*z-x*Z := by
      rcases hz with ⟨rfl,rfl⟩ | h
      · simp
      · exact h.1.le
    filter_upwards [eventually_ge_atTop (0 : ℤ)] with m hm
    simpa using mul_nonneg hm (mul_nonneg (mul_nonneg (by decide : (0 : ℤ) ≤ 2) ht) hz')
  rcases hz with ⟨rfl,rfl⟩ | ⟨hz,hv'⟩
  · filter_upwards [eventually_ge_atTop (0 : ℤ)] with m hm
    simpa using mul_nonneg hm (mul_nonneg hu.le hv)
  exact (large_lin _ _ (add_pos_of_nonneg_of_pos
    (mul_nonneg (mul_nonneg (by decide : (0 : ℤ) ≤ 2) ht) hz.le)
    (mul_pos hu hv'))).mono fun _ h => h.le

/-- The same event on both halves has positive covariance when the
linear coefficient of the covariance numerator is positive. -/
theorem covariance_good (a b c x y z : ℤ)
    (h : 4*(a*y-x*b)*(a*z-x*c)+3*(a*z-x*c)^2 < 0) :
    ∀ᶠ m : ℤ in atTop,
      mix m x y z a b c * mix m a b c x y z <
      mix m x y z x y z * mix m a b c a b c := by
  filter_upwards [large_lin _ (-4*(c*y-b*z)*(c*y-z*b)) (neg_pos.mpr h)] with m hm
  apply sub_pos.mp
  convert hm using 1
  unfold mix perturb
  ring

end BinaryNRD
