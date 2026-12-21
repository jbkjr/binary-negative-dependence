module

public import BinaryNRD.Grid

/-! Executable sufficient conditions on two blocks. Each face is described
by two counts of fixed ones (a,b) and two counts of free bits (r,s). -/

@[expose] public section

namespace BinaryNRD

def off (v : Grid) (a b : ℕ) : Grid := fun i j => v (a+i) (b+j)

def raised (t : Grid) (U : ℤ) (l h : ℕ) : Grid :=
  fun i j => 2 * t i j + 3 * (if i = l ∧ j = h then U else 0)

def bitTest (r s : ℕ) (p₀ p₁ t₀ t₁ : Grid) : Bool :=
  passes r s p₁ p₀ 1 &&
  decide (0 ≤ volume r s p₀ * volume r s t₁ - volume r s p₁ * volume r s t₀)

def faceTest (l h : ℕ) (p t : Grid) (U : ℤ) (a b r s : ℕ) : Bool :=
  let P := off p a b
  let T := off t a b
  let k := if a+r = l ∧ b+s = h then (1 : ℤ) else 0
  passes r s P (off (raised t U l h) a b) k &&
    (if a+r < l then bitTest r s P (off p (a+1) b) T (off t (a+1) b) else true) &&
    (if b+s < h then bitTest r s P (off p a (b+1)) T (off t a (b+1)) else true)

def upTo (n : ℕ) (f : ℕ → Bool) : Bool := (List.range (n+1)).all f

def checkPin (l h : ℕ) (p t : Grid) (U : ℤ) (a b : ℕ) : Bool :=
  decide (0 < p a b) && upTo (l-a) fun r => upTo (h-b) fun s => faceTest l h p t U a b r s

def checks (l h : ℕ) (p t : Grid) (U : ℤ) : Bool :=
  decide (0 < U) && upTo l fun a => upTo h fun b => checkPin l h p t U a b

theorem upTo_spec {n : ℕ} {f : ℕ → Bool} :
    upTo n f = true ↔ ∀ i ≤ n, f i = true := by
  simp [upTo, List.all_eq_true, Nat.lt_succ_iff]

theorem pin_ok {l h : ℕ} {p t : Grid} {U : ℤ} (hk : checks l h p t U = true)
    {a b : ℕ} (ha : a ≤ l) (hb : b ≤ h) : checkPin l h p t U a b = true :=
  upTo_spec.mp (upTo_spec.mp (Bool.and_eq_true_iff.mp hk).2 a ha) b hb

theorem face_ok {l h : ℕ} {p t : Grid} {U : ℤ} (hk : checks l h p t U = true)
    {a b r s : ℕ} (ha : a+r ≤ l) (hb : b+s ≤ h) : faceTest l h p t U a b r s = true := by
  have hp := pin_ok hk (a := a) (b := b) (by omega) (by omega)
  exact upTo_spec.mp (upTo_spec.mp (Bool.and_eq_true_iff.mp hp).2 r (by omega)) s (by omega)

end BinaryNRD
