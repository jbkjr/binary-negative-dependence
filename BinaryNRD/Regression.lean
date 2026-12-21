module

public import BinaryNRD.Product
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Finset.SDiff

/-! One-bit comparisons, then arbitrary increases of the conditioning.
All comparisons are on the same set of free coordinates. -/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace BinaryNRD
variable {ι : Type} [DecidableEq ι]
set_option linter.unusedSectionVars false

def Compare (W : Pair ι → ℤ) (S T : Word ι) (E : Set (Pair ι)) (a b c d : Word ι) : Prop :=
  area S T (both c d W) E * area S T (both a b W) Set.univ ≤
    area S T (both a b W) E * area S T (both c d W) Set.univ

def Step (W : Pair ι → ℤ) : Prop :=
  ∀ (a b S T : Word ι) (i : ι) (E : Set (Pair ι)), Disjoint a S → Disjoint b T →
    i ∉ a → i ∉ S → IsUpperSet E → Compare W S T E a b (insert i a) b

theorem area_flat (S T : Word ι) (W : Pair ι → ℤ) {E : Set (Pair ι)}
    (he : IsUpperSet E) (hn : ¬ ∃ y ∈ T.powerset, Proper S (slice E y)) :
    area S T W E = area S T W (Set.univ ×ˢ slice (Prod.swap ⁻¹' E) ∅) := by
  refine sum_congr rfl fun z hz => ?_
  obtain ⟨x,y⟩ := z
  obtain ⟨hx,hy⟩ := mem_product.mp hz
  have h : (x,y) ∈ E ↔ (∅,y) ∈ E :=
    flat_section (slice_upper he y) (fun h => hn ⟨y,hy,h⟩) x (mem_powerset.mp hx)
  simp [slice,h]

variable [Fintype ι] {p t : Weights ι} {U : ℤ}

theorem single (h : Half p t U) (a b S T : Word ι) (i : ι) (E : Set (Pair ι))
    (ha : Disjoint a S) (hb : Disjoint b T) (hi : i ∉ a) (hs : i ∉ S) (he : IsUpperSet E) :
    ∀ᶠ m : ℤ in atTop, Compare (joint p t U m) S T E a b (insert i a) b := by
  by_cases hn : ∃ y ∈ T.powerset, Proper S (slice E y)
  · have hd := base_strict (S := S) (T := T) (q := shift b p)
      (fun _ => h.pos _) (h.strict a S i ha hi hs) he hn
    filter_upwards [affine_good S T _ _ (both a b (joint p t U 0))
      (both (insert i a) b (joint p t U 0)) E hd] with m hm
    unfold Compare
    rw [joint_affine p t U m a b, joint_affine p t U m (insert i a) b]
    exact hm
  let F := slice (Prod.swap ⁻¹' E) ∅
  have hf : IsUpperSet F := fun _ _ hxy => he (show (∅,_) ≤ (∅,_) from ⟨le_rfl,hxy⟩)
  have hred : ∀ W : Pair ι → ℤ, area S T W E = area S T W (Set.univ ×ˢ F) :=
    fun W => area_flat S T W he hn
  by_cases hF : Proper T F
  · have hv := (h.boost b T hb F hf hF).1
    have hz := spike_event h hb hF hf
    have hr := rect_good _ _ _ _ _ _ _ _ _ _ _ _ (h.tilt a S i ha hi hs)
      (spike_bit h ha hi hs) hv hz
    filter_upwards [hr] with m hm
    unfold Compare
    rw [hred, hred, area_rect, area_rect, area_joint_all, area_joint_all]
    simp only [obs_univ]
    exact sub_nonneg.mp hm
  apply Eventually.of_forall
  intro m
  have heq (W : Pair ι → ℤ) :
      area S T W E = if ∅ ∈ F then area S T W Set.univ else 0 := by
    rw [hred]
    unfold area
    by_cases h0 : ∅ ∈ F
    · simp only [h0, ↓reduceIte]
      refine sum_congr rfl fun z _ => ?_
      simp [hf (empty_subset z.2) h0]
    · simp only [h0, ↓reduceIte]
      refine sum_eq_zero fun z hz => ?_
      have hz' := (flat_section hf hF _ (mem_powerset.mp (mem_product.mp hz).2)).not.mpr h0
      simp [hz']
  unfold Compare
  rw [heq, heq]
  split <;> simp [mul_comm]

theorem steps (h : Half p t U) : ∀ᶠ m : ℤ in atTop, Step (joint p t U m) := by
  unfold Step
  exact eventually_all.mpr fun a => eventually_all.mpr fun b =>
    eventually_all.mpr fun S => eventually_all.mpr fun T =>
    eventually_all.mpr fun i => eventually_all.mpr fun E =>
    eventually_all.mpr fun ha => eventually_all.mpr fun hb =>
    eventually_all.mpr fun hi => eventually_all.mpr fun hs =>
    eventually_all.mpr fun he => single h a b S T i E ha hb hi hs he

theorem positive (h : Half p t U) : ∀ᶠ m : ℤ in atTop, ∀ z, 0 < joint p t U m z := by
  apply eventually_all.mpr
  intro z
  simp only [joint, mix, mul_assoc]
  exact large_lin _ _ (mul_pos (h.pos _) (h.pos _))

def SymmetricLaw (W : Pair ι → ℤ) : Prop := ∀ x y, W (x,y) = W (y,x)

theorem symm_joint (p t : Weights ι) (U m : ℤ) : SymmetricLaw (joint p t U m) :=
  fun _ _ => mix_swap ..

variable {W : Pair ι → ℤ} {a b c d e f S T : Word ι} {E : Set (Pair ι)}

theorem Compare.trans (h₁ : Compare W S T E a b c d) (h₂ : Compare W S T E c d e f)
    (hp : ∀ z, 0 < W z) : Compare W S T E a b e f := by
  have h (u v : Word ι) : 0 < area S T (both u v W) Set.univ := by
    simp only [area, Set.mem_univ, ↓reduceIte]
    exact sum_pos (fun _ _ => hp _) ⟨(∅,∅), by simp⟩
  unfold Compare at *
  apply le_of_mul_le_mul_right _ (h c d)
  calc
    _ = (area S T (both e f W) E * area S T (both c d W) Set.univ) *
        area S T (both a b W) Set.univ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₂ (h a b).le
    _ = (area S T (both c d W) E * area S T (both a b W) Set.univ) *
        area S T (both e f W) Set.univ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h₁ (h e f).le
    _ = _ := by ring

theorem chain_left (hw : Step W) (hp : ∀ z, 0 < W z) (he : IsUpperSet E)
    (hac : a ⊆ c) (hc : Disjoint c S) (hb : Disjoint b T) :
    Compare W S T E a b c b := by
  obtain ⟨u,hu,rfl⟩ : ∃ u, Disjoint a u ∧ a ∪ u = c :=
    ⟨c \ a, disjoint_sdiff_self_right, union_sdiff_of_subset hac⟩
  clear hac
  induction u using Finset.induction_on with
  | empty =>
    rw [union_empty]
    exact le_rfl
  | @insert i s hi ih =>
    rw [union_insert] at hc ⊢
    obtain ⟨hiS,hs⟩ := disjoint_insert_left.mp hc
    obtain ⟨hia,has⟩ := disjoint_insert_right.mp hu
    exact (ih has hs).trans (hw (a ∪ s) b S T i E hs hb (by simp [hia,hi]) hiS he) hp

theorem area_swap (hw : SymmetricLaw W) (a b S T : Word ι) (E : Set (Pair ι)) :
    area T S (both b a W) (Prod.swap ⁻¹' E) = area S T (both a b W) E := by
  unfold area
  rw [sum_product, sum_product_right S.powerset T.powerset]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ =>
    by simp [both, hw (b ∪ y) (a ∪ x)]

theorem regression (hw : Step W) (hp : ∀ z, 0 < W z) (hs : SymmetricLaw W)
    (he : IsUpperSet E) (hac : a ⊆ c) (hbd : b ⊆ d) (hc : Disjoint c S)
    (hd : Disjoint d T) : Compare W S T E a b c d := by
  have h₁ := chain_left hw hp he hac hc (Disjoint.mono_left hbd hd)
  refine h₁.trans ?_ hp
  have h' : IsUpperSet (Prod.swap ⁻¹' E) := fun x y hxy => he (show x.swap ≤ y.swap from
    ⟨hxy.2,hxy.1⟩)
  have h₂ := chain_left hw hp h' hbd hd hc
  unfold Compare at *
  have hall (x y : Word ι) :
      area T S (both y x W) Set.univ = area S T (both x y W) Set.univ :=
    area_swap hs x y S T Set.univ
  rwa [area_swap hs, area_swap hs, hall, hall] at h₂

end BinaryNRD
