module

public import BinaryNRD.Algebra
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Prod
public import Mathlib.Tactic.Convert

/-! Represent a half-word by its set of ones. The free coordinates form S,
the pinned ones form a, and a free word x ⊆ S stands for a ∪ x. -/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace BinaryNRD
variable {ι : Type} [DecidableEq ι]
set_option linter.unusedSectionVars false

abbrev Word (ι : Type) := Finset ι
abbrev Weights (ι : Type) := Word ι → ℤ
abbrev Pair (ι : Type) := Word ι × Word ι

def shift (a : Word ι) (p : Weights ι) : Weights ι := fun x => p (a ∪ x)

def total (S : Word ι) (p : Weights ι) : ℤ := ∑ x ∈ S.powerset, p x

def obs (S : Word ι) (p : Weights ι) (E : Set (Word ι)) : ℤ :=
  ∑ x ∈ S.powerset, if x ∈ E then p x else 0

def Proper (S : Word ι) (E : Set (Word ι)) : Prop := ∅ ∉ E ∧ S ∈ E

def delta (S : Word ι) (p v : Weights ι) (E : Set (Word ι)) : ℤ :=
  total S p * obs S v E - obs S p E * total S v

@[simp] theorem obs_univ (S : Word ι) (p : Weights ι) :
    obs S p Set.univ = total S p := by simp [obs, total]

theorem obs_const {S : Word ι} {E : Set (Word ι)}
    (h : ∀ x ⊆ S, x ∈ E ↔ ∅ ∈ E) (p : Weights ι) :
    obs S p E = if ∅ ∈ E then total S p else 0 := by
  unfold obs total
  rw [ite_sum_zero]
  exact sum_congr rfl fun x hx => if_congr (h x (mem_powerset.mp hx)) rfl rfl

theorem flat_section {S : Word ι} {E : Set (Word ι)}
    (h : IsUpperSet E) (hn : ¬Proper S E) : ∀ x ⊆ S, x ∈ E ↔ ∅ ∈ E := by
  intro x hx
  exact ⟨fun he => by_contra fun h0 => hn ⟨h0, h hx he⟩, h (empty_subset x)⟩

theorem total_pos (S : Word ι) {p : Weights ι} (hp : ∀ x, 0 < p x) :
    0 < total S p :=
  sum_pos (fun x _ => hp x) ⟨∅, mem_powerset.mpr (empty_subset _)⟩

theorem obs_lt {S : Word ι} {E : Set (Word ι)} (he : Proper S E)
    {p : Weights ι} (hp : ∀ x, 0 < p x) : obs S p E < total S p := by
  apply sum_lt_sum
  · intro x _
    split
    · exact le_rfl
    · exact (hp x).le
  · exact ⟨∅, mem_powerset.mpr (empty_subset _), by simpa [he.1] using hp ∅⟩

variable [Fintype ι]

/-- A single atom at the all-ones word. -/
def spike (U : ℤ) : Weights ι := fun x => if x = univ then U else 0

theorem spike_off (U : ℤ) {a S : Word ι} (ha : a ∪ S ≠ univ) :
    total S (shift a (spike U)) = 0 ∧ ∀ E, obs S (shift a (spike U)) E = 0 := by
  have h : ∀ x ∈ S.powerset, shift a (spike U) x = 0 := by
    intro x hx
    have hne : a ∪ x ≠ univ := by
      intro e
      apply ha
      exact Subset.antisymm (subset_univ _) (e ▸ Finset.union_subset_union (Subset.refl a) (mem_powerset.mp hx) :
        univ ⊆ a ∪ S)
    simp [shift, spike, hne]
  refine ⟨sum_eq_zero h, fun E => sum_eq_zero fun x hx => ?_⟩
  simp [h x hx]

theorem spike_on (U : ℤ) {a S : Word ι} (hd : Disjoint a S) (ha : a ∪ S = univ)
    {E : Set (Word ι)} (he : S ∈ E) : obs S (shift a (spike U)) E = U := by
  unfold obs
  rw [sum_eq_single_of_mem S (mem_powerset.mpr Subset.rfl)]
  · simp [he, shift, spike, ha]
  intro x hx hne
  have hn : a ∪ x ≠ univ := by
    intro h
    apply hne
    refine Subset.antisymm (mem_powerset.mp hx) fun i hi => ?_
    have hm : i ∈ a ∪ x := h.symm ▸ mem_univ i
    exact (mem_union.mp hm).resolve_left (disjoint_left.mp hd.symm hi)
  simp [shift, spike, hn]

theorem spike_total (U : ℤ) {a S : Word ι} (hd : Disjoint a S) (ha : a ∪ S = univ) :
    total S (shift a (spike U)) = U := by
  rw [← obs_univ]
  exact spike_on U hd ha (Set.mem_univ _)

/-- Finite tests on one factor. Property 3 is stated using linearity of
delta in its signed argument. -/
structure Half (p t : Weights ι) (U : ℤ) : Prop where
  pos : ∀ x, 0 < p x
  topPos : 0 < U
  strict : ∀ (a S : Word ι) (i : ι), Disjoint a S → i ∉ a → i ∉ S →
    ∀ E, IsUpperSet E → Proper S E →
    0 < delta S (shift (insert i a) p) (shift a p) E
  tilt : ∀ (a S : Word ι) (i : ι), Disjoint a S → i ∉ a → i ∉ S →
    0 ≤ total S (shift a p) * total S (shift (insert i a) t) -
      total S (shift (insert i a) p) * total S (shift a t)
  boost : ∀ (a S : Word ι), Disjoint a S → ∀ E, IsUpperSet E → Proper S E →
    let d := 2 * delta S (shift a p) (shift a t) E +
             3 * delta S (shift a p) (shift a (spike U)) E
    0 ≤ d ∧ (a ∪ S = univ → 0 < d)

variable {p t : Weights ι} {U : ℤ}

theorem spike_bit (h : Half p t U) {a S : Word ι} {i : ι}
    (hd : Disjoint a S) (hi : i ∉ a) (hs : i ∉ S) :
    (total S (shift a (spike U)) = 0 ∧ total S (shift (insert i a) (spike U)) = 0) ∨
    0 < total S (shift a p) * total S (shift (insert i a) (spike U)) -
      total S (shift (insert i a) p) * total S (shift a (spike U)) := by
  have ha : a ∪ S ≠ univ := fun e =>
    (show i ∉ a ∪ S by simp [hi, hs]) (e.symm ▸ mem_univ i)
  rw [(spike_off U ha).1]
  by_cases hb : insert i a ∪ S = univ
  · right
    rw [spike_total U (disjoint_insert_left.mpr ⟨hs,hd⟩) hb, mul_zero, sub_zero]
    exact mul_pos (total_pos _ fun _ => h.pos _) h.topPos
  · exact Or.inl ⟨rfl, (spike_off U hb).1⟩

theorem spike_event (h : Half p t U) {a S : Word ι} (hd : Disjoint a S)
    {E : Set (Word ι)} (he : Proper S E) (hm : IsUpperSet E) :
    (obs S (shift a (spike U)) E = 0 ∧ total S (shift a (spike U)) = 0) ∨
    (0 < delta S (shift a p) (shift a (spike U)) E ∧
     0 < 2 * delta S (shift a p) (shift a t) E +
       3 * delta S (shift a p) (shift a (spike U)) E) := by
  by_cases ha : a ∪ S = univ
  · refine Or.inr ⟨?_, (h.boost a S hd E hm he).2 ha⟩
    unfold delta
    rw [spike_on U hd ha he.2, spike_total U hd ha, ← sub_mul]
    exact mul_pos (sub_pos.mpr (obs_lt he fun _ => h.pos _)) h.topPos
  · exact Or.inl ⟨(spike_off U ha).2 E, (spike_off U ha).1⟩

end BinaryNRD
