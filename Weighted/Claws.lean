module
public import Weighted.Test

/-! A five-vertex obstruction. Step x y records an induced two-edge
path centered at x with y as one endpoint. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*}

def Apart (G : Graph V) (a b : V) := a ≠ b ∧ ¬G.Adj a b

structure Step (G : Graph V) (S : Finset V) (x y : V) : Prop where
  here : x ∈ S
  there : y ∈ S
  edge : G.Adj x y
  witness : ∃ t ∈ S, G.Adj x t ∧ Apart G y t

structure Claw (G : Graph V) (S : Finset V) (v a b c : V) : Prop where
  root : v ∈ S
  first : a ∈ S
  second : b ∈ S
  third : c ∈ S
  va : G.Adj v a
  vb : G.Adj v b
  vc : G.Adj v c
  ab : Apart G a b
  ac : Apart G a c
  bc : Apart G b c

/-- No center with three independent neighbors admits a fifth
vertex that misses the center and hits at least one of those neighbors.
According to whether it hits one, two or three, these are precisely the
chair (fork), the banner, and K_{2,3}. -/
def Clean (G : Graph V) (S : Finset V) : Prop :=
  ∀ v a b c, Claw G S v a b c → ¬Step G S a v

variable {G : Graph V} {S D : Finset V} {x y v a b c : V} {w : V → ℝ}

lemma Apart.flip (h : Apart G x y) : Apart G y x := ⟨h.1.symm,fun e => h.2 (G.symm e)⟩

lemma Claw.swap (h : Claw G S v a b c) : Claw G S v b a c :=
  ⟨h.root,h.second,h.first,h.third,h.vb,h.va,h.vc,h.ab.flip,h.bc,h.ac⟩

lemma Claw.turn (h : Claw G S v a b c) : Claw G S v c a b :=
  ⟨h.root,h.third,h.first,h.second,h.vc,h.va,h.vb,h.ac.flip,h.bc.flip,h.ab⟩

/-- A pair of independent leaves forces a weak price inequality. -/
lemma Step.le (m : Step G S x y) (l : Local G w w S) : w y ≤ w x := by
  obtain ⟨t,j,e,f⟩ := m.witness
  have r : Fan G S x {y} :=
    ⟨m.here,singleton_subset_iff.mpr m.there,single G y,
      by simpa using m.edge,t,j,by simpa using f.1.symm,e,by simpa using f.flip.2⟩
  simpa [mass] using l _ _ r

/-- On a claw the inequality is strict for every leaf. -/
lemma Claw.lt (h : Claw G S v a b c) (p : Positive w S) (l : Local G w w S) :
    w a < w v := by
  classical
  have d : Fan G S v {a,b} := by
    refine ⟨h.root,insert_subset h.first (singleton_subset_iff.mpr h.second),
      (single G b).insert (by simpa using h.ab.2),?_,c,h.third,?_,h.vc,?_⟩
    · simp [h.va,h.vb]
    · simp [h.ac.1.symm,h.bc.1.symm]
    · simp [h.ac.flip.2,h.bc.flip.2]
  have g := l _ _ d
  simp [mass,h.ab.1] at g
  linarith [p b h.second]

lemma must_be_clean (p : Positive w S) (l : Local G w w S) : Clean G S := by
  intro v a b c h k
  exact (h.lt p l).not_ge (k.le l)

lemma Fan.step (f : Fan G S v D) (u : a ∈ D) : Step G S v a := by
  obtain ⟨y,j,n,e,g⟩ := f.extra
  exact ⟨f.center,f.sub u,f.adj _ u,y,j,e,fun k => n (k ▸ u),fun l => g _ u (G.symm l)⟩

lemma Fan.claw (f : Fan G S v D) (u : a ∈ D) (k : b ∈ D) (e : a ≠ b) :
    ∃ y, Claw G S v a b y := by
  obtain ⟨y,j,n,i,g⟩ := f.extra
  exact ⟨y,f.center,f.sub u,f.sub k,j,f.adj _ u,f.adj _ k,i,⟨e,f.free u k⟩,
    ⟨fun t => n (t ▸ u),fun l => g _ u (G.symm l)⟩,
    ⟨fun t => n (t ▸ k),fun l => g _ k (G.symm l)⟩⟩

end Weighted
