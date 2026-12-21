module

public import BinaryNRD.Counts

/-! Exact count multiplicities and the general reduction from labelled
upper events to the grid tests. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace BinaryNRD

variable {ι : Type} [DecidableEq ι] [Fintype ι]
set_option linter.unusedSectionVars false

theorem sum_size (S : Word ι) (f : ℕ → ℤ) :
    (∑ x ∈ S.powerset, f x.card) =
    ∑ i ∈ range (S.card+1), (S.card.choose i : ℤ) * f i := by
  rw [sum_powerset]
  exact sum_congr rfl fun i _ => by rw [sum_powersetCard, nsmul_eq_mul]

theorem sum_grid (A B : Word ι) (v : Grid) :
    (∑ z ∈ A.powerset ×ˢ B.powerset, v z.1.card z.2.card) =
      volume A.card B.card v := by
  rw [sum_product_right, volume, box_eq]
  rw [sum_size B (fun j => ∑ x ∈ A.powerset, v x.card j)]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_size A (fun i => v i j), mul_sum]
  exact sum_congr rfl fun i _ => by unfold weighted; ring

variable {S x y : Word ι} {c : ι → Bool}

theorem join_blocks (hx : x ⊆ block c S false) (hy : y ⊆ block c S true) :
    (block c (x ∪ y) false, block c (x ∪ y) true) = (x,y) := by
  have h₁ {i} (h : i ∈ x) := (mem_block.mp (hx h)).2
  have h₂ {i} (h : i ∈ y) := (mem_block.mp (hy h)).2
  apply Prod.ext <;> ext i <;>
    simp only [mem_block,mem_union] <;> grind

theorem total_grid (c : ι → Bool) (S : Word ι) (v : Grid) :
    total S (liftGrid c v) = volume (count c S false) (count c S true) v := by
  unfold count
  rw [← sum_grid]
  refine sum_bij' (fun x _ => (block c x false, block c x true)) (fun z _ => z.1 ∪ z.2)
    ?_ ?_ (fun x _ => block_split c x) ?_ (fun x _ => rfl)
  · intro x hx
    apply mem_product.mpr
    have aux (b : Bool) : block c x b ⊆ block c S b := fun _ hi =>
      mem_block.mpr ⟨mem_powerset.mp hx (mem_block.mp hi).1, (mem_block.mp hi).2⟩
    exact ⟨mem_powerset.mpr (aux _),mem_powerset.mpr (aux _)⟩
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp hz
    exact mem_powerset.mpr (union_subset
      ((mem_powerset.mp hx).trans (filter_subset _ _))
      ((mem_powerset.mp hy).trans (filter_subset _ _)))
  · intro z hz
    exact join_blocks (mem_powerset.mp (mem_product.mp hz).1)
      (mem_powerset.mp (mem_product.mp hz).2)

theorem obs_grid {E : Set (Word ι)} {v : Grid}
    (he : Best S (liftGrid c v) E) (hmax : ∀ F, Best S (liftGrid c v) F → F ⊆ E)
    (p : Grid) :
    obs S (liftGrid c p) E =
      volume (count c S false) (count c S true) (restrictGrid p (envelope c S E)) := by
  rw [← total_grid]
  refine sum_congr rfl fun y hy => ?_
  simp only [liftGrid, restrictGrid, envelope_iff he hmax (mem_powerset.mp hy)]

theorem linear_obs (S : Word ι) (E : Set (Word ι)) (c : ι → Bool) (p q : Grid) (P Q : ℤ) :
    obs S (liftGrid c (fun i j => P * q i j - Q * p i j)) E =
      P * obs S (liftGrid c q) E - Q * obs S (liftGrid c p) E := by
  unfold obs
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : x ∈ E <;> simp [liftGrid,h]

/-- The numerical lower bound holds for every labelled upper event. -/
theorem grid_bound {p q : Grid} {k : ℤ}
    (hk : passes (count c S false) (count c S true) p q k = true)
    {D : Set (Word ι)} (hd : IsUpperSet D) (hp : Proper S D) :
    k ≤ delta S (liftGrid c p) (liftGrid c q) D := by
  let P := volume (count c S false) (count c S true) p
  let Q := volume (count c S false) (count c S true) q
  let v : Grid := fun i j => P * q i j - Q * p i j
  obtain ⟨E,he,hmax⟩ := largest_best (liftGrid c v) hd hp
  have h0 : ¬envelope c S E 0 0 := by
    simpa using (envelope_iff he hmax (empty_subset S)).not.mpr he.2.1.1
  have h1 := (envelope_iff he hmax (Subset.refl S)).mpr he.2.1.2
  have h := passed hk (envelope_mono c S E) h0 h1
  rw [← obs_grid he hmax, ← obs_grid he hmax, ← linear_obs] at h
  apply le_trans (h.trans (he.2.2 D hd hp))
  unfold v P Q delta
  rw [linear_obs,total_grid,total_grid,mul_comm (volume _ _ q)]

theorem shifted {a : Word ι} (ha : Disjoint a S) (c : ι → Bool) (v : Grid)
    {x : Word ι} (hx : x ∈ S.powerset) :
    shift a (liftGrid c v) x = v (count c a false + count c x false)
      (count c a true + count c x true) := by
  have h := ha.mono_right (mem_powerset.mp hx)
  simp [shift,liftGrid,count_add c _ h]

end BinaryNRD
