module
public import Weighted.Degree

/-! Domination relative to a fixed claw center. When x has a neighbor
outside the closed neighborhood of v, it sees at least two leaves of
every claw at v. Those two leaves are dominated by x as well as by v. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*} {G : Graph V} {S : Finset V} {v a b c x y z : V}

/-- Across an edge, absence of a step means closed-neighborhood inclusion. -/
lemma follows (n : ¬Step G S a x) (i : a ∈ S) (j : x ∈ S) (e : G.Adj x a)
    (k : y ∈ S) (f : G.Adj a y) (d : x ≠ y) : G.Adj x y := by
  by_contra miss
  exact n ⟨i,j,G.symm e,y,k,f,d,miss⟩

lemma excluded (n : ¬Step G S a x) (i : a ∈ S) (j : x ∈ S) (e : G.Adj x a)
    (k : y ∈ S) (d : Apart G x y) : Apart G a y :=
  ⟨by rintro rfl;exact d.2 e,fun f => d.2 (follows n i j e k f d.1)⟩

lemma Step.hits (u : Step G S x v) (h : Clean G S)
    (k : Claw G S v a b c) : G.Adj x a ∨ G.Adj x b := by
  by_cases xa : G.Adj x a
  · exact .inl xa
  by_cases xb : G.Adj x b
  · exact .inr xb
  have na : x ≠ a := by rintro rfl; exact h _ _ _ _ k u
  have nb : x ≠ b := by rintro rfl; exact h _ _ _ _ k.swap u
  exact (h _ _ _ _ ⟨k.root,u.here,k.first,k.second,G.symm u.edge,k.va,k.vb,
    ⟨na,xa⟩,⟨nb,xb⟩,k.ab⟩ u).elim

/-- Three or more pairwise nonadjacent neighbors. -/
structure Leaves (G : Graph V) (S : Finset V) (v : V) (L : Finset V) : Prop where
  root : v ∈ S
  sub : L ⊆ S
  free : Free G L
  adj : ∀ a ∈ L, G.Adj v a
  size : 3 ≤ L.card

variable {L D : Finset V}

lemma Leaves.triple (f : Leaves G S v L) (i : a ∈ L) (j : b ∈ L) (n : a ≠ b) :
    ∃ c, Claw G S v a b c := by
  classical
  obtain ⟨c,k,d,e⟩ : ∃ c ∈ L, a ≠ c ∧ b ≠ c := by
    by_contra no
    have m : L ⊆ {a,b} := by
      intro t u
      by_cases r : a = t
      · simp [r]
      have g : b = t := Classical.byContradiction fun z => no ⟨t,u,r,z⟩
      simp [g]
    have p := card_le_card m
    rw [card_insert_of_notMem (by simp [n]),card_singleton] at p
    have := f.size
    omega
  exact ⟨c,f.root,f.sub i,f.sub j,f.sub k,f.adj _ i,f.adj _ j,f.adj _ k,
    ⟨n,f.free i j⟩,⟨d,f.free i k⟩,⟨e,f.free j k⟩⟩

lemma Leaves.low (f : Leaves G S v L) (h : Clean G S) (i : a ∈ L) : ¬Step G S a v := by
  classical
  obtain ⟨b,j,n⟩ : ∃ b ∈ L, a ≠ b := by
    by_contra! no
    have m := card_le_card (show L ⊆ {a} from fun _ k => mem_singleton.mpr (no _ k).symm)
    rw [card_singleton] at m
    have := f.size
    omega
  obtain ⟨c,k⟩ := f.triple i j n
  exact h _ _ _ _ k

lemma Fan.augment (f : Fan G S v D) (m : 2 ≤ D.card) :
    ∃ L, Leaves G S v L ∧ L.card = D.card + 1 := by
  classical
  obtain ⟨y,j,n,e,k⟩ := f.extra
  have z := card_insert_of_notMem n
  refine ⟨insert y D,⟨f.center,insert_subset j f.sub,f.free.insert k,?_,by omega⟩,z⟩
  intro a i
  rcases mem_insert.mp i with rfl|u
  · exact e
  · exact f.adj _ u

/-- On an induced two-edge path the center has at least the weight
of each endpoint. At most one leaf of a maximum star is lost in the
transfer, and the opposite endpoint replaces it. -/
lemma Step.canonical_le (e : Step G S x v) (h : Clean G S) :
    canonical G S v ≤ canonical G S x := by
  classical
  by_cases gt : 1 < canonical G S v
  · obtain ⟨D,f,r⟩ := canonical_large gt
    obtain ⟨L,l,m⟩ := f.augment (by omega)
    let B := L.filter (G.Adj x)
    have bl : B ⊆ L := filter_subset _ _
    have k : (L \ B).card ≤ 1 := by
      apply card_le_one.mpr
      intro a i b j
      obtain ⟨u,g⟩ := mem_sdiff.mp i
      obtain ⟨w,t⟩ := mem_sdiff.mp j
      by_contra n
      obtain ⟨c,cl⟩ := l.triple u w n
      exact (e.hits h cl).elim (fun z => g (mem_filter.mpr ⟨u,z⟩))
        (fun z => t (mem_filter.mpr ⟨w,z⟩))
    obtain ⟨y,j,q,d⟩ := e.witness
    have yb : y ∉ B := fun i => d.2 (l.adj y (bl i))
    have fan : Fan G S x B := by
      refine ⟨e.here,bl.trans l.sub,l.free.sub bl,fun _ i => (mem_filter.mp i).2,
        y,j,yb,q,?_⟩
      intro a i
      exact (excluded (l.low h (bl i)) (l.sub (bl i)) l.root (l.adj _ (bl i)) j d).flip.2
    have := card_sdiff_add_card_eq_card bl
    have := fan.bound
    omega
  · exact (le_of_not_gt gt).trans (canonical_one _ _ _)

end Weighted
