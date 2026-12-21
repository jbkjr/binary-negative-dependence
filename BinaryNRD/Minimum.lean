module

public import BinaryNRD.Grid
public import Mathlib.Data.Finset.Max

/-!
# Reduction to invariant upper sets

For arbitrary signed word weights, the union and intersection of two
minimizing proper upper sets are again minimizers. Thus the largest minimizer
is invariant under any permutation of the free bits preserving the weights.
No averaging of functions or probability measures is needed.
-/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace BinaryNRD

variable {ι : Type} [DecidableEq ι] [Fintype ι]
set_option linter.unusedSectionVars false

theorem modular (S : Word ι) (v : Weights ι) (E F : Set (Word ι)) :
    obs S v (E ∪ F) + obs S v (E ∩ F) = obs S v E + obs S v F := by
  unfold obs
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  by_cases e : x ∈ E <;> by_cases f : x ∈ F <;> simp [e,f]

def Best (S : Word ι) (v : Weights ι) (E : Set (Word ι)) : Prop :=
  IsUpperSet E ∧ Proper S E ∧
  ∀ F, IsUpperSet F → Proper S F → obs S v E ≤ obs S v F

theorem Best.union {S : Word ι} {v : Weights ι} {E F : Set (Word ι)}
    (he : Best S v E) (hf : Best S v F) : Best S v (E ∪ F) := by
  have hi : Proper S (E ∩ F) := ⟨fun h => he.2.1.1 h.1, he.2.1.2, hf.2.1.2⟩
  refine ⟨he.1.union hf.1, ⟨fun h => h.elim he.2.1.1 hf.2.1.1, Or.inl he.2.1.2⟩, ?_⟩
  intro G hm hp
  have h₁ := hf.2.2 _ (he.1.inter hf.1) hi
  have h₂ := he.2.2 G hm hp
  linarith only [modular S v E F, h₁, h₂]

theorem largest_best {S : Word ι} (v : Weights ι) {D : Set (Word ι)}
    (hd : IsUpperSet D) (hp : Proper S D) :
    ∃ E, Best S v E ∧ ∀ F, Best S v F → F ⊆ E := by
  let family := univ.filter (fun F : Set (Word ι) => IsUpperSet F ∧ Proper S F)
  have hfamily (F : Set (Word ι)) : F ∈ family ↔ IsUpperSet F ∧ Proper S F := by
    simp [family]
  obtain ⟨F,hf,hmin⟩ := exists_min_image family (obs S v) ⟨D,(hfamily D).mpr ⟨hd,hp⟩⟩
  have hb : Best S v F := ⟨((hfamily F).mp hf).1, ((hfamily F).mp hf).2,
    fun G hm hn => hmin G ((hfamily G).mpr ⟨hm,hn⟩)⟩
  let best := univ.filter (Best S v)
  have hbest (G) : G ∈ best ↔ Best S v G := by simp [best]
  obtain ⟨E,he,hmax⟩ := exists_max_image best (fun G => G.toFinset.card)
    ⟨F,(hbest F).mpr hb⟩
  have he' := (hbest E).mp he
  refine ⟨E, he', ?_⟩
  intro G hg
  have hu := hmax (E ∪ G) ((hbest _).mpr (he'.union hg))
  have aux (A B : Set (Word ι)) (h₁ : A ⊆ B) (h₂ : B.toFinset.card ≤ A.toFinset.card) :
      B ⊆ A := by
    have eq := eq_of_subset_of_card_le (Set.toFinset_subset_toFinset.mpr h₁) h₂
    exact Set.toFinset_subset_toFinset.mp eq.ge
  exact Set.subset_union_right.trans (aux E (E ∪ G) Set.subset_union_left hu)

/-- Exchange two coordinates of a word. -/
def exchange (i j : ι) (x : Word ι) : Word ι := x.map (Equiv.swap i j).toEmbedding

@[simp] theorem mem_exchange {x : Word ι} {i j k : ι} :
    k ∈ exchange i j x ↔ Equiv.swap i j k ∈ x := mem_map_equiv

@[simp] theorem exchange_twice (i j : ι) (x : Word ι) :
    exchange i j (exchange i j x) = x := by ext; simp [Equiv.swap_apply_self]

theorem exchange_mono (i j : ι) : Monotone (exchange i j) :=
  fun _ _ h _ hk => mem_exchange.mpr (h (mem_exchange.mp hk))

theorem exchange_same {S : Word ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S) :
    exchange i j S = S := by
  ext k
  rw [mem_exchange, Equiv.swap_apply_def]
  split
  · subst k; simp [hi,hj]
  split
  · subst k; simp [hi,hj]
  · rfl

theorem exchange_sub {S : Word ι} {i j : ι} (hi : i ∈ S) (hj : j ∈ S)
    {x : Word ι} (hx : x ⊆ S) : exchange i j x ⊆ S :=
  (exchange_mono i j hx).trans_eq (exchange_same hi hj)

theorem invariant {S : Word ι} {v : Weights ι} {E : Set (Word ι)}
    (he : Best S v E) (hmax : ∀ F, Best S v F → F ⊆ E)
    {i j : ι} (hi : i ∈ S) (hj : j ∈ S) (hv : ∀ x, v (exchange i j x) = v x)
    {x : Word ι} (hx : x ∈ E) : exchange i j x ∈ E := by
  let F := exchange i j ⁻¹' E
  have hm : IsUpperSet F := fun _ _ h => he.1 (exchange_mono i j h)
  have hp : Proper S F := by
    have h0 : exchange i j ∅ = ∅ := by simp [exchange]
    simpa only [Proper,F,Set.mem_preimage,h0,exchange_same hi hj] using he.2.1
  have hobs : obs S v F = obs S v E := by
    refine sum_bij' (fun z _ => exchange i j z) (fun z _ => exchange i j z)
      (fun _ hz => mem_powerset.mpr (exchange_sub hi hj (mem_powerset.mp hz)))
      (fun _ hz => mem_powerset.mpr (exchange_sub hi hj (mem_powerset.mp hz)))
      (fun z _ => exchange_twice i j z) (fun z _ => exchange_twice i j z) ?_
    intro z _
    simp only [F,Set.mem_preimage,hv]
  have hf : Best S v F := ⟨hm,hp,fun G hu hg => hobs.trans_le (he.2.2 G hu hg)⟩
  apply hmax F hf
  show exchange i j (exchange i j x) ∈ E
  rwa [exchange_twice]

end BinaryNRD
