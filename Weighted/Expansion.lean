module
public import Weighted.Dominance

/-! Replace an independent family of leaves by pairwise separated
independent sets of the prescribed sizes. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*} {G : Graph V} {S A B D L : Finset V} {a b v x y : V}

/-- Inside S the closed neighborhood of x is contained in that of a. -/
structure Below (G : Graph V) (S : Finset V) (x a : V) : Prop where
  mem : x ∈ S
  root : a ∈ S
  rel : x = a ∨ G.Adj a x ∧ ¬Step G S x a

lemma Below.apart (h : Below G S x a) (e : Apart G a y) (m : y ∈ S) : Apart G x y := by
  rcases h.rel with rfl|⟨f,k⟩
  · exact e
  · exact excluded k h.mem h.root f m e

lemma Below.separate (p : Below G S x a) (q : Below G S y b) (e : Apart G a b) :
    Apart G x y := (q.apart (p.apart e q.root).flip p.mem).flip

lemma Below.lift (p : Below G S x a) (e : Step G S v a) (n : ¬Step G S a v) :
    G.Adj v x := by
  rcases p.rel with rfl|⟨f,k⟩
  · exact e.edge
  · exact follows n p.root e.here e.edge p.mem f (by rintro rfl;exact k e)

lemma expand_one (h : Clean G S) (m : a ∈ S) :
    ∃ L, Free G L ∧ L.card = canonical G S a ∧ ∀ x ∈ L, Below G S x a := by
  by_cases gt : 1 < canonical G S a
  · obtain ⟨D,f,e⟩ := canonical_large gt
    refine ⟨D,f.free,e,?_⟩
    intro x j
    exact ⟨f.sub j,m,.inr ⟨f.adj _ j,f.dominated h (by omega) j⟩⟩
  · refine ⟨{a},single G _,?_,?_⟩
    · rw [card_singleton]
      exact le_antisymm (canonical_one _ _ _) (le_of_not_gt gt)
    · intro x j
      rw [mem_singleton.mp j]
      exact ⟨m,m,Or.inl rfl⟩

lemma expand (h : Clean G S) (s : A ⊆ S) (p : Free G A) :
    ∃ L, Free G L ∧ L.card = ∑ a ∈ A, canonical G S a ∧
      ∀ x ∈ L, ∃ a ∈ A, Below G S x a := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨∅,by simp [Free],by simp,by simp⟩
  | @insert a A n ih =>
    have t : A ⊆ insert a A := subset_insert _ _
    obtain ⟨B,f,k,u⟩ := ih (t.trans s) (p.sub t)
    obtain ⟨D,g,l,z⟩ := expand_one h (s (mem_insert_self a A))
    have apart : ∀ x ∈ D, ∀ y ∈ B, Apart G x y := by
      intro x i y j
      obtain ⟨b,r,w⟩ := u _ j
      exact (z _ i).separate w ⟨by rintro rfl;exact n r,p (mem_insert_self _ _) (t r)⟩
    have dis : Disjoint D B := disjoint_left.mpr fun x i j => (apart x i x j).1 rfl
    refine ⟨D ∪ B,g.union f (fun _ i _ j => (apart _ i _ j).2),?_,?_⟩
    · rw [card_union_of_disjoint dis,l,k,sum_insert n]
    · intro x j
      rcases mem_union.mp j with m|m
      · exact ⟨a,mem_insert_self _ _,z _ m⟩
      · obtain ⟨b,r,w⟩ := u _ m
        exact ⟨b,t r,w⟩

theorem canonical_budget (h : Clean G S) (f : Fan G S v D) :
    ∑ a ∈ D, canonical G S a ≤ canonical G S v := by
  classical
  by_cases m : 2 ≤ D.card
  · obtain ⟨L,g,r,k⟩ := expand h f.sub f.free
    obtain ⟨y,j,n,e,q⟩ := f.extra
    have out : ∀ x ∈ L, Apart G x y := by
      intro x l
      obtain ⟨a,i,w⟩ := k x l
      exact w.apart ⟨fun t => n (t ▸ i),fun p => q _ i (G.symm p)⟩ j
    have z : Fan G S v L := by
      refine ⟨f.center,?_,g,?_,y,j,fun i => (out _ i).1 rfl,e,fun _ l => (out _ l).flip.2⟩
      · intro x l
        obtain ⟨a,i,w⟩ := k x l
        exact w.mem
      · intro x l
        obtain ⟨a,i,w⟩ := k x l
        exact w.lift (f.step i) (f.dominated h m i)
    rw [← r]
    exact z.bound
  · rcases D.eq_empty_or_nonempty with rfl|p
    · simp
    obtain ⟨a,i⟩ := p
    have u := (f.step i).canonical_le h
    have z : D = {a} := Subset.antisymm
      (fun b j => mem_singleton.mpr (card_le_one.mp (by omega : D.card ≤ 1) b j a i))
      (singleton_subset_iff.mpr i)
    rw [z,sum_singleton]
    exact u

end Weighted
