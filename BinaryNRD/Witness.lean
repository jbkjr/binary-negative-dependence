module

public import BinaryNRD.Lift
public import BinaryNRD.Nine

/-! The two copies of the upper event "both blocks contain a one". -/

@[expose] public section

noncomputable section
open Finset

namespace BinaryNRD

variable {ι : Type} [Fintype ι] [DecidableEq ι]
set_option linter.unusedSectionVars false

def hits (c : ι → Bool) : Set (Word ι) :=
  {x | 0 < count c x false ∧ 0 < count c x true}

theorem hits_upper (c : ι → Bool) : IsUpperSet (hits c) :=
  fun _ _ h hx => ⟨hx.1.trans_le (count_le c false h), hx.2.trans_le (count_le c true h)⟩

def interior (v : Grid) : Grid := fun i j => if 0 < i ∧ 0 < j then v i j else 0

theorem obs_hits (c : ι → Bool) (v : Grid) :
    obs univ (liftGrid c v) (hits c) =
      volume (count c univ false) (count c univ true) (interior v) := by
  rw [← total_grid]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : 0 < count c x false ∧ 0 < count c x true <;>
    simp [hits, liftGrid, interior, h]

theorem spike_hits (c : ι → Bool) (U : ℤ) (h : (univ : Word ι) ∈ hits c) :
    obs univ (spike U) (hits c) = U ∧ total (univ : Word ι) (spike U) = U := by
  have hd : Disjoint (∅ : Word ι) univ := by simp
  have he : (∅ : Word ι) ∪ univ = univ := by simp
  simpa only [shift_empty] using And.intro (spike_on U hd he h) (spike_total U hd he)

namespace Nine

/-- False marks the four low bits. True marks the five high bits. -/
def colour (i : Fin 9) : Bool := decide (4 ≤ i.val)
theorem low : count colour univ false = 4 := by decide +kernel
theorem high : count colour univ true = 5 := by decide +kernel

theorem factor : Half (liftGrid colour p) (liftGrid colour t) U := by
  apply half_checked
  unfold Checked
  rw [low,high]
  exact verified

/-- The coefficient of M in the negative of the covariance numerator. -/
theorem gap : Gap (liftGrid colour p) (liftGrid colour t) U (hits colour) := by
  have top : (univ : Word (Fin 9)) ∈ hits colour := by
    change 0 < count colour univ false ∧ 0 < count colour univ true
    rw [low,high]
    decide
  obtain ⟨ho,ht⟩ := spike_hits colour U top
  unfold Gap delta
  simp only [obs_hits, total_grid, low, high, ho, ht]
  decide +kernel

#print axioms factor
#print axioms gap

end Nine
end BinaryNRD
