module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.UpperLower.Basic

/-!
# Full binary negative regression does not imply negative association

The Boolean cube is ordered coordinatewise, with `false` below `true`.
We use unnormalized real weights. Strict positivity ensures positive mass
for every conditioning event that pins coordinates.
-/

@[expose] public section

noncomputable section
open scoped Classical
namespace BinaryNRD

/-- The set of binary configurations ordered coordinatewise, with false below true. -/
abbrev Cube (n : ℕ) := Fin n → Bool

variable {n : ℕ}

/-- The values off the named coordinates are irrelevant. -/
def DependsOn {β : Type} (A : Set (Fin n)) (f : Cube n → β) : Prop :=
  ∀ x y, (∀ i ∈ A, x i = y i) → f x = f y

/-- Weight of the part of E where the coordinates in J agree with s.
Only the restriction of s to J is used. -/
def mass (w : Cube n → ℝ) (J : Set (Fin n)) (s : Cube n) (E : Set (Cube n)) : ℝ :=
  ∑ x : Cube n, if (∀ i ∈ J, x i = s i) ∧ x ∈ E then w x else 0

/-- Conditional probabilities of all upper events on the remaining coordinates
decrease as the pinned bits increase. The denominators are cross-multiplied. -/
def FullNRD (w : Cube n → ℝ) : Prop :=
  ∀ (J : Set (Fin n)) (s t : Cube n), (∀ i ∈ J, s i ≤ t i) →
    ∀ E : Set (Cube n), IsUpperSet E → DependsOn Jᶜ (fun x => x ∈ E) →
      mass w J t E * mass w J s Set.univ ≤ mass w J s E * mass w J t Set.univ

/-- Negative association, with E[fg] ≤ E[f]E[g] cross-multiplied by
the square of the total mass. -/
def NA (w : Cube n → ℝ) : Prop :=
  ∀ (A B : Set (Fin n)), Disjoint A B →
    ∀ f g : Cube n → ℝ, Monotone f → Monotone g → DependsOn A f → DependsOn B g →
      (∑ x, w x * f x * g x) * (∑ x, w x) ≤ (∑ x, w x * f x) * (∑ x, w x * g x)

-- Comparator reads the theorem type in this standalone statement file. The proof
-- is in Solution.lean, which is built independently of this placeholder.
/-- A strictly positive fourteen-bit law with full negative regression and without
negative association. -/
theorem counterexample14 :
    ∃ w : Cube 14 → ℝ, (∀ x, 0 < w x) ∧ FullNRD w ∧ ¬ NA w := by
  sorry

end BinaryNRD
