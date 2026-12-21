module

public import BinaryNRD.Minimum

/-! Two colours of coordinates. Invariance under same-colour exchanges
turns inclusion monotonicity on words into monotonicity of the two counts. -/

@[expose] public section

noncomputable section
open Finset
open scoped Classical
namespace BinaryNRD

variable {ι : Type} [DecidableEq ι]
set_option linter.unusedSectionVars false

def block (c : ι → Bool) (x : Word ι) (b : Bool) : Word ι := x.filter (fun i => c i = b)
def count (c : ι → Bool) (x : Word ι) (b : Bool) : ℕ := (block c x b).card
def liftGrid (c : ι → Bool) (v : Grid) : Weights ι :=
  fun x => v (count c x false) (count c x true)

variable {c : ι → Bool} {x y S : Word ι} {i j : ι}

@[simp] theorem mem_block {b : Bool} : i ∈ block c x b ↔ i ∈ x ∧ c i = b := mem_filter
@[simp] theorem count_empty (c : ι → Bool) (b : Bool) : count c ∅ b = 0 := by simp [count,block]

theorem count_le (c : ι → Bool) (b : Bool) (h : x ⊆ y) : count c x b ≤ count c y b :=
  card_le_card fun _ hi => mem_block.mpr ⟨h (mem_block.mp hi).1,(mem_block.mp hi).2⟩

theorem count_add (c : ι → Bool) (b : Bool) (h : Disjoint x y) :
    count c (x ∪ y) b = count c x b + count c y b := by
  unfold count block
  rw [filter_union, card_union_of_disjoint]
  exact h.mono (filter_subset _ _) (filter_subset _ _)

theorem count_insert (c : ι → Bool) (b : Bool) (h : i ∉ x) :
    count c (insert i x) b = count c x b + if c i = b then 1 else 0 := by
  unfold count block
  rw [filter_insert]
  by_cases e : c i = b <;> simp [e, h]

theorem block_split (c : ι → Bool) (x : Word ι) : block c x false ∪ block c x true = x := by
  ext i
  cases h : c i <;> simp [h]

theorem count_sum (c : ι → Bool) (x : Word ι) : count c x false + count c x true = x.card := by
  unfold count
  rw [← card_union_of_disjoint, block_split]
  exact disjoint_left.mpr fun _ h₁ h₂ => Bool.false_ne_true
    ((mem_block.mp h₁).2.symm.trans (mem_block.mp h₂).2)

theorem count_exchange (h : c i = c j) (x : Word ι) (b : Bool) :
    count c (exchange i j x) b = count c x b := by
  have he (k : ι) : c (Equiv.swap i j k) = c k := by
    rw [Equiv.swap_apply_def]
    split
    · subst k; exact h.symm
    split
    · subst k; exact h
    · rfl
  unfold count block exchange
  rw [filter_map, card_map]
  simp [he]

theorem find_match (hc : ∀ b, count c x b ≤ count c y b)
    (hi : i ∈ x) (hn : i ∉ y) : ∃ j ∈ y, j ∉ x ∧ c i = c j := by
  by_contra h
  have hs : block c y (c i) ⊆ block c x (c i) := by
    intro j hj
    obtain ⟨hj,hc'⟩ := mem_block.mp hj
    exact mem_block.mpr ⟨by_contra fun hj' => h ⟨j,hj,hj',hc'.symm⟩,hc'⟩
  have e := eq_of_subset_of_card_le hs (hc (c i))
  have h' : i ∈ block c y (c i) := e.symm ▸ mem_block.mpr ⟨hi,rfl⟩
  exact hn (mem_block.mp h').1

theorem closer [Fintype ι] (hi : i ∈ x) (hn : i ∉ y) (hj : j ∈ y) (hjx : j ∉ x) :
    (exchange i j x \ y).card < (x \ y).card := by
  apply card_lt_card
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨hx,hy⟩ := mem_sdiff.mp hk
    refine mem_sdiff.mpr ⟨?_, hy⟩
    by_cases h : k = i
    · rwa [h]
    have h' : k ≠ j := fun e => hy (e.symm ▸ hj)
    simpa only [Equiv.swap_apply_of_ne_of_ne h h'] using (mem_exchange.mp hx)
  · intro h
    have hx := (mem_sdiff.mp (h (mem_sdiff.mpr ⟨hi,hn⟩))).1
    have hj' : j ∈ x := by simpa using (mem_exchange.mp hx)
    exact hjx hj'

variable [Fintype ι]

theorem transfer {x : Word ι} {E : Set (Word ι)} {v : Grid}
    (he : Best S (liftGrid c v) E) (hmax : ∀ F, Best S (liftGrid c v) F → F ⊆ E)
    (hx : x ⊆ S) (hy : y ⊆ S) (hc : ∀ b, count c x b ≤ count c y b)
    (h : x ∈ E) : y ∈ E := by
  by_cases hxy : x ⊆ y
  · exact he.1 hxy h
  obtain ⟨i,hi,hn⟩ := not_subset.mp hxy
  obtain ⟨j,hj,hj',heq⟩ := find_match hc hi hn
  have hv : ∀ z, liftGrid c v (exchange i j z) = liftGrid c v z :=
    fun z => by simp [liftGrid,count_exchange heq]
  have ht := invariant he hmax (hx hi) (hy hj) hv h
  exact transfer (x := exchange i j x) he hmax (exchange_sub (hx hi) (hy hj) hx) hy
    (fun b => (count_exchange heq x b).trans_le (hc b)) ht
termination_by (x \ y).card
decreasing_by exact closer hi hn hj hj'

def envelope (c : ι → Bool) (S : Word ι) (E : Set (Word ι)) (i j : ℕ) : Prop :=
  ∃ x ⊆ S, x ∈ E ∧ count c x false ≤ i ∧ count c x true ≤ j

theorem envelope_mono (c : ι → Bool) (S : Word ι) (E : Set (Word ι)) :
    Increasing (envelope c S E) := by
  rintro _ _ _ _ h₁ h₂ ⟨x,hx,he,hf,ht⟩
  exact ⟨x,hx,he,hf.trans h₁,ht.trans h₂⟩

theorem envelope_iff {E : Set (Word ι)} {v : Grid}
    (he : Best S (liftGrid c v) E) (hmax : ∀ F, Best S (liftGrid c v) F → F ⊆ E)
    (hy : y ⊆ S) :
    envelope c S E (count c y false) (count c y true) ↔ y ∈ E := by
  constructor
  · rintro ⟨x,hx,h,hf,ht⟩
    exact transfer he hmax hx hy (by rintro (_|_) <;> assumption) h
  · intro h
    exact ⟨y,hy,h,le_rfl,le_rfl⟩

end BinaryNRD
