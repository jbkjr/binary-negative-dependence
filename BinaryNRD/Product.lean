module

public import BinaryNRD.Faces

/-! Product faces, and the case where at least one first-half section varies. -/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace BinaryNRD
variable {ι : Type} [DecidableEq ι]
set_option linter.unusedSectionVars false

def both (a b : Word ι) (W : Pair ι → ℤ) : Pair ι → ℤ :=
  fun z => W (a ∪ z.1, b ∪ z.2)

def area (S T : Word ι) (W : Pair ι → ℤ) (E : Set (Pair ι)) : ℤ :=
  ∑ z ∈ S.powerset ×ˢ T.powerset, if z ∈ E then W z else 0

def slice (E : Set (Pair ι)) (y : Word ι) : Set (Word ι) := {x | (x,y) ∈ E}

theorem slice_upper {E : Set (Pair ι)} (h : IsUpperSet E) (y : Word ι) :
    IsUpperSet (slice E y) := fun _ _ hxy => h (show (_,y) ≤ (_,y) from ⟨hxy,le_rfl⟩)

def tensor (p q : Weights ι) : Pair ι → ℤ := fun z => p z.1 * q z.2

theorem area_tensor (S T : Word ι) (p q : Weights ι) (E : Set (Pair ι)) :
    area S T (tensor p q) E = ∑ y ∈ T.powerset, obs S p (slice E y) * q y := by
  unfold area
  rw [sum_product_right]
  refine sum_congr rfl fun y _ => ?_
  unfold obs
  rw [sum_mul]
  exact sum_congr rfl fun x _ => by by_cases h : (x,y) ∈ E <;> simp [tensor, slice, h]

theorem area_all (S T : Word ι) (p q : Weights ι) :
    area S T (tensor p q) Set.univ = total S p * total T q := by
  rw [area_tensor]
  unfold total
  rw [mul_sum]
  exact sum_congr rfl fun y _ => by rw [show slice (Set.univ : Set (Pair ι)) y = Set.univ from rfl, obs_univ]; rfl

theorem section_delta {S : Word ι} {p q : Weights ι} {E : Set (Word ι)}
    (h : IsUpperSet E) (hn : ¬Proper S E) : delta S p q E = 0 := by
  unfold delta
  rw [obs_const (flat_section h hn) q, obs_const (flat_section h hn) p]
  split <;> ring

theorem base_strict {S T : Word ι} {p₀ p₁ q : Weights ι}
    (hq : ∀ y, 0 < q y)
    (hd : ∀ E, IsUpperSet E → Proper S E → 0 < delta S p₁ p₀ E)
    {E : Set (Pair ι)} (he : IsUpperSet E)
    (hn : ∃ y ∈ T.powerset, Proper S (slice E y)) :
    0 < area S T (tensor p₀ q) E * area S T (tensor p₁ q) Set.univ -
        area S T (tensor p₁ q) E * area S T (tensor p₀ q) Set.univ := by
  have hp : 0 < ∑ y ∈ T.powerset, delta S p₁ p₀ (slice E y) * q y := by
    apply sum_pos'
    · intro y _
      by_cases hy : Proper S (slice E y)
      · exact (mul_pos (hd _ (slice_upper he y) hy) (hq y)).le
      · rw [section_delta (slice_upper he y) hy, zero_mul]
    · obtain ⟨y,hy,h'⟩ := hn
      exact ⟨y,hy,mul_pos (hd _ (slice_upper he y) h') (hq y)⟩
  rw [area_all, area_all, area_tensor, area_tensor]
  have ht := mul_pos hp (total_pos T hq)
  apply lt_of_lt_of_eq ht
  simp only [sum_mul, ← sum_sub_distrib]
  apply sum_congr rfl
  intro y _
  unfold delta
  ring

theorem area_affine (S T : Word ι) (P K : Pair ι → ℤ) (E : Set (Pair ι)) (m : ℤ) :
    area S T (fun z => m * P z + K z) E = m * area S T P E + area S T K E := by
  unfold area
  rw [mul_sum, ← sum_add_distrib]
  exact sum_congr rfl fun z _ => by by_cases h : z ∈ E <;> simp [h]

theorem affine_good (S T : Word ι) (P Q K L : Pair ι → ℤ) (E : Set (Pair ι))
    (h : 0 < area S T P E * area S T Q Set.univ - area S T Q E * area S T P Set.univ) :
    ∀ᶠ m : ℤ in atTop,
      area S T (fun z => m*Q z + L z) E * area S T (fun z => m*P z + K z) Set.univ ≤
      area S T (fun z => m*P z + K z) E * area S T (fun z => m*Q z + L z) Set.univ := by
  filter_upwards [large_quad _
    (area S T P E * area S T L Set.univ + area S T K E * area S T Q Set.univ -
     area S T Q E * area S T K Set.univ - area S T L E * area S T P Set.univ)
    (area S T K E * area S T L Set.univ - area S T L E * area S T K Set.univ) h] with m hm
  simp only [area_affine]
  apply sub_nonneg.mp
  apply le_of_lt
  convert hm using 1
  ring

variable [Fintype ι]

def joint (p t : Weights ι) (U m : ℤ) : Pair ι → ℤ :=
  fun z => mix m (p z.1) (t z.1) (spike U z.1) (p z.2) (t z.2) (spike U z.2)

theorem joint_affine (p t : Weights ι) (U m : ℤ) (a b : Word ι) :
    both a b (joint p t U m) =
      fun z => m * tensor (shift a p) (shift b p) z + both a b (joint p t U 0) z := by
  funext z
  simp [joint, both, tensor, shift, mix, mul_assoc]

theorem area_rect (p t : Weights ι) (U m : ℤ) (a b S T : Word ι)
    (E F : Set (Word ι)) :
    area S T (both a b (joint p t U m)) (E ×ˢ F) =
      mix m (obs S (shift a p) E) (obs S (shift a t) E) (obs S (shift a (spike U)) E)
        (obs T (shift b p) F) (obs T (shift b t) F) (obs T (shift b (spike U)) F) := by
  unfold area obs
  rw [sum_product_right]
  simp only [mix, perturb, mul_sum, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  by_cases hx : x ∈ E <;> by_cases hy : y ∈ F <;>
    simp [hx,hy,both,joint,mix,perturb,shift]

theorem area_joint_all (p t : Weights ι) (U m : ℤ) (a b S T : Word ι) :
    area S T (both a b (joint p t U m)) Set.univ =
      mix m (total S (shift a p)) (total S (shift a t)) (total S (shift a (spike U)))
        (total T (shift b p)) (total T (shift b t)) (total T (shift b (spike U))) := by
  simpa using area_rect p t U m a b S T Set.univ Set.univ

end BinaryNRD
