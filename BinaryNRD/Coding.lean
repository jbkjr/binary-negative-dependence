module

public import BinaryNRD.Regression
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Tactic.NormNum

/-! The correspondence with the labelled Boolean cube. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace BinaryNRD
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
set_option linter.unusedSectionVars false

abbrev Labels (ι : Type) (n : ℕ) := (ι ⊕ ι) ≃ Fin n

def left (e : Labels ι n) (i : ι) := e (.inl i)
def right (e : Labels ι n) (i : ι) := e (.inr i)

theorem coord (e : Labels ι n) {P : Fin n → Prop} (l : ∀ i, P (left e i))
    (r : ∀ i, P (right e i)) : ∀ j, P j := by
  intro j
  obtain ⟨i,rfl⟩ := e.surjective j
  cases i with
  | inl i => exact l i
  | inr i => exact r i

def bits (f : ι → Fin n) (s : Cube n) : Word ι := univ.filter fun i => s (f i) = true

def decode (e : Labels ι n) (s : Cube n) : Pair ι := (bits (left e) s, bits (right e) s)

def encode (e : Labels ι n) (z : Pair ι) : Cube n :=
  fun j => Sum.elim (fun i => decide (i ∈ z.1)) (fun i => decide (i ∈ z.2)) (e.symm j)

@[simp] theorem encode_left (e : Labels ι n) (z : Pair ι) (i : ι) :
    encode e z (left e i) = decide (i ∈ z.1) := by simp [encode, left]
@[simp] theorem encode_right (e : Labels ι n) (z : Pair ι) (i : ι) :
    encode e z (right e i) = decide (i ∈ z.2) := by simp [encode, right]

@[simp] theorem decode_encode (e : Labels ι n) (z : Pair ι) : decode e (encode e z) = z := by
  apply Prod.ext <;> ext i <;> simp [decode, bits]

@[simp] theorem encode_decode (e : Labels ι n) (x : Cube n) : encode e (decode e x) = x := by
  funext j
  revert j
  refine coord e (P := fun j => encode e (decode e x) j = x j) ?_ ?_ <;> intro i <;> simp [decode,bits]

theorem bits_mono (f : ι → Fin n) : Monotone (bits f) := by
  intro x y h i hi
  simp only [bits, mem_filter, mem_univ, true_and] at hi ⊢
  have := h (f i)
  rw [hi] at this
  exact le_antisymm le_top this

theorem encode_mono (e : Labels ι n) : Monotone (encode e) := by
  intro x y h
  refine coord e (P := fun j => encode e x j ≤ encode e y j) ?_ ?_
  · intro i
    by_cases hi : i ∈ x.1
    · simp [hi, (show x.1 ⊆ y.1 from h.1) hi]
    · simp [hi]
  · intro i
    by_cases hi : i ∈ x.2
    · simp [hi, (show x.2 ⊆ y.2 from h.2) hi]
    · simp [hi]

def free (f : ι → Fin n) (J : Set (Fin n)) : Word ι := univ.filter fun i => f i ∉ J

def pinned (f : ι → Fin n) (J : Set (Fin n)) (s : Cube n) : Word ι :=
  univ.filter fun i => f i ∈ J ∧ s (f i) = true

theorem pins_disjoint (f : ι → Fin n) (J : Set (Fin n)) (s : Cube n) :
    Disjoint (pinned f J s) (free f J) := by
  exact disjoint_left.mpr fun _ hi hj => (mem_filter.mp hj).2 (mem_filter.mp hi).2.1

theorem pins_mono (f : ι → Fin n) {J : Set (Fin n)} {s t : Cube n}
    (h : ∀ i ∈ J, s i ≤ t i) : pinned f J s ⊆ pinned f J t := by
  intro i hi
  simp only [pinned, mem_filter, mem_univ, true_and] at hi ⊢
  refine ⟨hi.1, ?_⟩
  have ht := h (f i) hi.1
  rw [hi.2] at ht
  exact le_antisymm le_top ht

def fill (e : Labels ι n) (J : Set (Fin n)) (s : Cube n) (z : Pair ι) : Pair ι :=
  (pinned (left e) J s ∪ z.1, pinned (right e) J s ∪ z.2)

def cut (e : Labels ι n) (J : Set (Fin n)) (x : Cube n) : Pair ι :=
  (bits (left e) x ∩ free (left e) J, bits (right e) x ∩ free (right e) J)

def cells (e : Labels ι n) (J : Set (Fin n)) : Finset (Pair ι) :=
  (free (left e) J).powerset ×ˢ (free (right e) J).powerset

theorem fill_agrees (e : Labels ι n) (J : Set (Fin n)) (s : Cube n) {z : Pair ι}
    (hz : z ∈ cells e J) : ∀ i ∈ J, encode e (fill e J s z) i = s i := by
  obtain ⟨hl,hr⟩ := mem_product.mp hz
  have aux (f : ι → Fin n) {u : Word ι} (hu : u ∈ (free f J).powerset)
      (i : ι) (hi : f i ∈ J) : i ∉ u := by
    intro hx
    exact (mem_filter.mp (mem_powerset.mp hu hx)).2 hi
  refine coord e (P := fun j => j ∈ J → encode e (fill e J s z) j = s j) ?_ ?_
  · intro i hi
    simp [fill,pinned,hi,aux _ hl i hi]
  · intro i hi
    simp [fill,pinned,hi,aux _ hr i hi]

theorem fill_outside (e : Labels ι n) (J : Set (Fin n)) (s : Cube n) (z : Pair ι) :
    ∀ i ∈ Jᶜ, encode e (fill e J s z) i = encode e z i := by
  refine coord e (P := fun j => j ∈ Jᶜ → encode e (fill e J s z) j = encode e z j) ?_ ?_ <;> intro i hi <;> simp only [Set.mem_compl_iff] at hi <;>
    simp [fill,pinned,hi]

theorem cut_fill (e : Labels ι n) (J : Set (Fin n)) (s : Cube n) {z : Pair ι}
    (hz : z ∈ cells e J) : cut e J (encode e (fill e J s z)) = z := by
  have aux (f : ι → Fin n) {u : Word ι} (hu : u ∈ (free f J).powerset) :
      (pinned f J s ∪ u) ∩ free f J = u := by
    rw [union_inter_distrib_right, disjoint_iff_inter_eq_empty.mp (pins_disjoint f J s),
      empty_union, inter_eq_left.mpr (mem_powerset.mp hu)]
  have h := decode_encode e (fill e J s z)
  change ( (decode e _).1 ∩ _, (decode e _).2 ∩ _ ) = _
  rw [h]
  exact Prod.ext (aux _ (mem_product.mp hz).1) (aux _ (mem_product.mp hz).2)

theorem fill_cut (e : Labels ι n) (J : Set (Fin n)) {s x : Cube n}
    (hx : ∀ i ∈ J, x i = s i) : encode e (fill e J s (cut e J x)) = x := by
  have aux (f : ι → Fin n) :
      pinned f J s ∪ bits f x ∩ free f J = bits f x := by
    ext i
    by_cases hi : f i ∈ J
    · simp [pinned,bits,free,hi,hx _ hi]
    · simp [pinned,bits,free,hi]
  have h : fill e J s (cut e J x) = decode e x := Prod.ext (aux _) (aux _)
  rw [h, encode_decode]

def law (e : Labels ι n) (W : Pair ι → ℤ) (x : Cube n) : ℝ := W (decode e x)

theorem mass_eq (e : Labels ι n) (W : Pair ι → ℤ) (J : Set (Fin n)) (s : Cube n)
    (E : Set (Cube n)) (hd : DependsOn Jᶜ (fun x => x ∈ E)) :
    mass (law e W) J s E =
      (area (free (left e) J) (free (right e) J)
        (both (pinned (left e) J s) (pinned (right e) J s) W) (encode e ⁻¹' E) : ℝ) := by
  have hf : mass (law e W) J s E =
      ∑ x ∈ univ.filter (fun x : Cube n => ∀ i ∈ J, x i = s i),
        if x ∈ E then law e W x else 0 := by
    unfold mass
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [ite_and]
  rw [hf]
  unfold area
  rw [Int.cast_sum]
  symm
  refine sum_bij' (fun z _ => encode e (fill e J s z)) (fun x _ => cut e J x)
    (fun z hz => mem_filter.mpr ⟨mem_univ _,fill_agrees e J s hz⟩)
    (fun x _ => mem_product.mpr ⟨mem_powerset.mpr (inter_subset_right),
      mem_powerset.mpr (inter_subset_right)⟩)
    (fun z hz => cut_fill e J s hz)
    (fun x hx => fill_cut e J (mem_filter.mp hx).2) ?_
  intro z hz
  have h : encode e (fill e J s z) ∈ E ↔ encode e z ∈ E :=
    Iff.of_eq (hd _ _ (fill_outside e J s z))
  simp [law,h,both,← show fill e J s z =
    (pinned (left e) J s ∪ z.1, pinned (right e) J s ∪ z.2) from rfl]

theorem full (e : Labels ι n) {W : Pair ι → ℤ} (hw : Step W) (hp : ∀ z, 0 < W z)
    (hs : SymmetricLaw W) : FullNRD (law e W) := by
  intro J s t hst E he hd
  have h : IsUpperSet (encode e ⁻¹' E) := fun _ _ hxy => he (encode_mono e hxy)
  have hu : DependsOn Jᶜ (fun x : Cube n => x ∈ (Set.univ : Set (Cube n))) :=
    fun _ _ _ => rfl
  rw [mass_eq e W J t E hd, mass_eq e W J s Set.univ hu, mass_eq e W J s E hd,
    mass_eq e W J t Set.univ hu, Set.preimage_univ]
  have hh := regression hw hp hs h (pins_mono (left e) hst) (pins_mono (right e) hst)
    (pins_disjoint (left e) J t) (pins_disjoint (right e) J t)
  unfold Compare at hh
  exact_mod_cast hh

end BinaryNRD
