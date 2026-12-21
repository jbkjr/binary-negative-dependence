module

public import BinaryNRD.Seven
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Counterexamples to negative regression implying negative association

The two test events each require at least one success in each of the two
blocks of their own half.
-/

public section

namespace BinaryNRD

/-- A strictly positive fourteen-bit law with full negative regression and without
negative association. -/
theorem counterexample14 :
    ∃ w : Cube 14 → ℝ, (∀ x, 0 < w x) ∧ FullNRD w ∧ ¬ NA w := by
  let e : Labels (Fin 7) 14 := finSumFinEquiv
  obtain ⟨m,hm⟩ := (two_factor e Seven.factor (hits_upper Seven.colour) Seven.gap).exists
  exact ⟨law e (joint (liftGrid Seven.colour Seven.p)
    (liftGrid Seven.colour Seven.t) Seven.U m), hm⟩

/-- A supplementary strictly positive counterexample on eighteen bits. -/
theorem counterexample18 :
    ∃ w : Cube 18 → ℝ, (∀ x, 0 < w x) ∧ FullNRD w ∧ ¬ NA w := by
  let e : Labels (Fin 9) 18 := finSumFinEquiv
  obtain ⟨m,hm⟩ := (two_factor e Nine.factor (hits_upper Nine.colour) Nine.gap).exists
  exact ⟨law e (joint (liftGrid Nine.colour Nine.p) (liftGrid Nine.colour Nine.t) Nine.U m), hm⟩

end BinaryNRD
