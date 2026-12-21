module

public import BinaryNRD.Tests

/-! The 4+5 block factor for the eighteen-bit witness.
All constants, sums and inequalities are evaluated inside Lean. -/

@[expose] public section

namespace BinaryNRD.Nine

def raw (i j : ℕ) : ℕ :=
  if i*j = 0 then (85*i + 4*j) * 16^(i+j)
  else 30721 * (10-i-j) * 32^(9-i-j)

def scale : ℕ := 1 + 2 * raw 1 1 / (raw 1 0 * raw 0 1)

def p (i j : ℕ) : ℤ := if i+j = 0 then 1 else ↑(scale * raw i j)

def row (i : ℕ) : ℤ := series (fun j => (Nat.choose 5 j : ℤ) * p i j) 6
def col (j : ℕ) : ℤ := series (fun i => (Nat.choose 4 i : ℤ) * p i j) 5
def A : ℤ := 402 * row 0

def t (i j : ℕ) : ℤ :=
  (if i = 0 ∧ j = 0 then -A else 0) +
  (if i = 0 ∧ j = 5 then A else 0) +
  (if i = 4 ∧ j = 0 then A else 0) +
  (if 0 < i ∧ j = 5 then 89 * row i else 0) +
  (if 0 < j ∧ i = 4 then 111 * col j else 0)

def U : ℤ := volume 4 5 p

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem verified : checks 4 5 p t U = true := by decide +kernel

#print axioms verified

end BinaryNRD.Nine
