module

public import BinaryNRD.Witness

/-! The 3+4 block factor for the fourteen-bit witness, with b = 1000.
The product lemma uses the arrays rescaled by 4 for p and 3 for t. -/

@[expose] public section

namespace BinaryNRD.Seven

def cost (i j : ℕ) : ℕ :=
  if i = 0 then
    if j = 0 then 100 else 30 + (4-j)^2
  else if j = 0 then 30 + (3-i)^2
  else (i+j-2)^2

def baseP (i j : ℕ) : ℤ := (1000 : ℤ)^(100 - cost i j)

def row (i : ℕ) : ℤ := series (fun j => (Nat.choose 4 j : ℤ) * baseP i j) 5
def col (j : ℕ) : ℤ := series (fun i => (Nat.choose 3 i : ℤ) * baseP i j) 4

def baseT (i j : ℕ) : ℤ :=
  (if i = 0 ∧ j = 0 then -max (28 * row 0) (28 * col 0) else 0) +
  (if i = 0 ∧ j = 4 then 38 * row 0 else 0) +
  (if i = 3 ∧ j = 0 then 43 * col 0 else 0) +
  (if 0 < i ∧ j = 4 then 10 * row i else 0) +
  (if 0 < j ∧ i = 3 then 15 * col j else 0)

def p (i j : ℕ) : ℤ := 4 * baseP i j
def t (i j : ℕ) : ℤ := 3 * baseT i j
def U : ℤ := volume 3 4 p

/-- False marks the first three bits. True marks the last four bits. -/
def colour (i : Fin 7) : Bool := decide (3 ≤ i.val)
theorem low : count colour Finset.univ false = 3 := by decide +kernel
theorem high : count colour Finset.univ true = 4 := by decide +kernel

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem verified : checks 3 4 p t U = true := by decide +kernel

theorem factor : Half (liftGrid colour p) (liftGrid colour t) U := by
  apply half_checked
  unfold Checked
  rw [low, high]
  exact verified

theorem gap : Gap (liftGrid colour p) (liftGrid colour t) U (hits colour) := by
  have top : (Finset.univ : Word (Fin 7)) ∈ hits colour := by
    change 0 < count colour Finset.univ false ∧ 0 < count colour Finset.univ true
    rw [low, high]
    decide
  obtain ⟨ho, ht⟩ := spike_hits colour U top
  unfold Gap delta
  simp only [obs_hits, total_grid, low, high, ho, ht]
  decide +kernel

#print axioms verified
#print axioms factor
#print axioms gap

end BinaryNRD.Seven
