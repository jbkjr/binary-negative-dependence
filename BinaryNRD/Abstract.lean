module

public import BinaryNRD.Coding

/-! The two-factor lemma. No numerical instance is used in this file. -/

@[expose] public section

noncomputable section
open Finset Filter
open scoped Classical
namespace BinaryNRD
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ}
set_option linter.unusedSectionVars false

def flag (E : Set (Word ι)) (x : Word ι) : ℝ := if x ∈ E then 1 else 0

theorem flag_upper {E : Set (Word ι)} (h : IsUpperSet E) : Monotone (flag E) := by
  intro x y hxy
  by_cases hx : x ∈ E
  · simp [flag,hx,h hxy hx]
  · by_cases hy : y ∈ E <;> simp [flag,hx,hy]

theorem flag_dep (E : Set (Word ι)) (f : ι → Fin n) :
    DependsOn (Set.range f) (fun x => flag E (bits f x)) := by
  intro x y h
  have he : bits f x = bits f y := by
    ext i
    simp [bits,h (f i) ⟨i,rfl⟩]
  exact congrArg (flag E) he

theorem rectangle_sum (e : Labels ι n) (W : Pair ι → ℤ) (D G : Set (Word ι)) :
    (∑ x, law e W x * flag D (bits (left e) x) * flag G (bits (right e) x)) =
    (area univ univ (both ∅ ∅ W) (D ×ˢ G) : ℝ) := by
  let E : Set (Cube n) := decode e ⁻¹' (D ×ˢ G)
  have hd : DependsOn (∅ : Set (Fin n))ᶜ (fun x : Cube n => x ∈ E) := by
    intro x y h
    rw [show x = y from funext fun i => h i (by simp)]
  have h := mass_eq e W ∅ (fun _ => false) E hd
  have eq : encode e ⁻¹' E = D ×ˢ G := by ext z; simp [E]
  rw [eq] at h
  simp only [free, pinned, Set.notMem_empty, not_false_eq_true, false_and,
    filter_true, filter_false] at h
  rw [← h]
  unfold mass
  refine sum_congr rfl fun x _ => ?_
  by_cases hl : bits (left e) x ∈ D <;> by_cases hr : bits (right e) x ∈ G <;>
    simp [flag, E, decode, hl, hr]

theorem na_bound (e : Labels ι n) {W : Pair ι → ℤ} (hna : NA (law e W))
    {D : Set (Word ι)} (hd : IsUpperSet D) :
    area univ univ (both ∅ ∅ W) (D ×ˢ D) * area univ univ (both ∅ ∅ W) Set.univ ≤
    area univ univ (both ∅ ∅ W) (D ×ˢ Set.univ) *
    area univ univ (both ∅ ∅ W) (Set.univ ×ˢ D) := by
  have h : Disjoint (Set.range (left e)) (Set.range (right e)) := by
    rw [Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨j,hj⟩
    exact Sum.inr_ne_inl (e.injective hj)
  have H := hna _ _ h _ _ ((flag_upper hd).comp (bits_mono (left e)))
    ((flag_upper hd).comp (bits_mono (right e))) (flag_dep D _) (flag_dep D _)
  have one : flag (Set.univ : Set (Word ι)) = fun _ => 1 := by funext x; simp [flag]
  have h₀ := rectangle_sum e W Set.univ Set.univ
  have h₁ := rectangle_sum e W D Set.univ
  have h₂ := rectangle_sum e W Set.univ D
  simp only [one, mul_one, Set.univ_prod_univ] at h₀ h₁ h₂
  change (∑ x, law e W x * flag D (bits (left e) x) * flag D (bits (right e) x)) *
    (∑ x, law e W x) ≤ (∑ x, law e W x * flag D (bits (left e) x)) *
    (∑ x, law e W x * flag D (bits (right e) x)) at H
  rw [rectangle_sum, h₀, h₁, h₂] at H
  exact_mod_cast H

def Gap (p t : Weights ι) (U : ℤ) (D : Set (Word ι)) : Prop :=
  4 * delta univ p t D * delta univ p (spike U) D + 3 * (delta univ p (spike U) D)^2 < 0

@[simp] theorem shift_empty (p : Weights ι) : shift ∅ p = p := by funext x; simp [shift]

theorem violates (e : Labels ι n) {p t : Weights ι} {U : ℤ} {D : Set (Word ι)}
    (hd : IsUpperSet D) (hg : Gap p t U D) :
    ∀ᶠ m : ℤ in atTop, ¬NA (law e (joint p t U m)) := by
  unfold Gap delta at hg
  filter_upwards [covariance_good _ _ _ _ _ _ hg] with m hm
  intro hna
  have H := na_bound e hna hd
  rw [area_rect, area_joint_all, area_rect, area_rect] at H
  simp only [shift_empty, obs_univ] at H
  exact hm.not_ge H

/-- For any labelling and all sufficiently large integer M the specified
law is strictly positive, full NRD and violates negative association. -/
theorem two_factor (e : Labels ι n) {p t : Weights ι} {U : ℤ} {D : Set (Word ι)}
    (h : Half p t U) (hd : IsUpperSet D) (hg : Gap p t U D) :
    ∀ᶠ m : ℤ in atTop, (∀ x, 0 < law e (joint p t U m) x) ∧
      FullNRD (law e (joint p t U m)) ∧ ¬NA (law e (joint p t U m)) := by
  filter_upwards [positive h, steps h, violates e hd hg] with m hp hw hn
  refine ⟨fun x => ?_, full e hw hp (symm_joint p t U m), hn⟩
  unfold law
  exact_mod_cast hp (decode e x)

theorem of_half {p t : Weights ι} {U : ℤ} {D : Set (Word ι)}
    (h : Half p t U) (hd : IsUpperSet D) (hg : Gap p t U D) :
    ∃ (n : ℕ) (w : Cube n → ℝ), (∀ x, 0 < w x) ∧ FullNRD w ∧ ¬ NA w := by
  let e := Fintype.equivFin (ι ⊕ ι)
  obtain ⟨m,hm⟩ := (two_factor e h hd hg).exists
  exact ⟨_, law e (joint p t U m), hm⟩

#print axioms BinaryNRD.two_factor
#print axioms BinaryNRD.of_half

end BinaryNRD
