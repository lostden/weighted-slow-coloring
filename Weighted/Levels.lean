module
public import Weighted.Exchange

/-! Translate a two-level exchange into a response to one mark. -/
@[expose] public section
namespace Weighted
open Finset
variable {V : Type*} [DecidableEq V] {G : Graph V} {S T A B M I : Finset V}
  {w d : V → ℝ} {c : V → ℕ}

/-- Put S \ T in the first class and shift the classes on T up by one. -/
def raise (T : Finset V) (c : V → ℕ) (x : V) := if x ∈ T then c x+1 else 0

lemma raise_proper (f : Free G (S \ T)) (k : Proper G T c) :
    Proper G S (raise T c) := by
  intro x a y b e
  unfold raise
  split <;> split
  · rename_i l m
    exact fun h => k l m e (Nat.succ.inj h)
  · exact Nat.succ_ne_zero _
  · exact Ne.symm (Nat.succ_ne_zero _)
  · rename_i l m
    exact (f (mem_sdiff.mpr ⟨a,l⟩) (mem_sdiff.mpr ⟨b,m⟩) e).elim

lemma cost_raise (d : V → ℝ) (s : T ⊆ S) (c : V → ℕ) :
    cost d S (raise T c) = cost d T c + mass d T := by
  unfold cost mass
  rw [← sum_subset s (f := fun i => raise T c i • d i) (by
        intro i _ n; simp [raise,n]), ← sum_add_distrib]
  exact sum_congr rfl (fun i m => by simp [raise,m,add_mul])

def lower (c : V → ℕ) (i : V) := c i - 1
def tail (S : Finset V) (c : V → ℕ) := S.filter (fun i => 0 < c i)

omit [DecidableEq V] in
lemma tail_sub : tail S c ⊆ S := filter_subset _ _

omit [DecidableEq V] in
lemma Proper.tail (k : Proper G S c) : Proper G (Weighted.tail S c) (lower c) := by
  intro x a y b e
  obtain ⟨s,p⟩ := mem_filter.mp a
  obtain ⟨t,q⟩ := mem_filter.mp b
  have := k s t e
  unfold lower
  omega

lemma Proper.first (k : Proper G S c) : Free G (S \ Weighted.tail S c) := by
  intro x a y b e
  obtain ⟨s,p⟩ := mem_sdiff.mp a
  obtain ⟨t,q⟩ := mem_sdiff.mp b
  simp only [Weighted.tail,mem_filter,s,t,true_and] at p q
  have := k s t e
  omega

lemma cost_lower (d : V → ℝ) (S : Finset V) (c : V → ℕ) :
    cost d S c = cost d (tail S c) (lower c) + mass d (tail S c) := by
  rw [← cost_raise d tail_sub]
  apply sum_congr rfl
  intro i hi
  have val : raise (tail S c) (lower c) i = c i := by
    simp only [raise,tail,mem_filter,hi,true_and,lower]
    split <;> omega
  rw [val]

/-- A legal response when M is nonempty, with a certificate of payment
by the decrease in the (zero-based) coloring cost. Empty M is useful
in the recursive call on the later color classes. -/
structure Reply (G : Graph V) (w d : V → ℝ) (S M I : Finset V) (c : V → ℕ) : Prop where
  sub : I ⊆ M
  pos : M.Nonempty → I.Nonempty
  free : Free G I
  paid : ∃ c', Proper G (S \ I) c' ∧ mass w (M \ I) + cost d (S \ I) c' ≤ cost d S c

lemma one_round (h : Budget G w d S) (k : Proper G S c) (m : M ⊆ S) :
    ∃ I, Reply G w d S M I c := by
  obtain ⟨L,b⟩ : ∃ L : ℕ, ∀ i ∈ S, c i ≤ L :=
    ⟨S.sup c, fun i u => le_sup u⟩
  induction L generalizing S c M with
  | zero =>
    have f : Free G S := by
      intro x u y v e
      have l := b x u
      have z := b y v
      exact k u v e (by omega)
    refine ⟨M,by rfl,id,f.sub m,fun _ => 0,?_,?_⟩
    · intro x u y v e
      exact (f (mem_sdiff.mp u).1 (mem_sdiff.mp v).1 e).elim
    · have z : cost d S c = 0 := sum_eq_zero fun i a => by
        rw [Nat.eq_zero_of_le_zero (b _ a),zero_smul]
      simp [cost,mass] at z ⊢
      exact le_of_eq z.symm
  | succ L ih =>
    let T := tail S c
    let B := S \ T
    let Mt := M ∩ T
    let N := M \ Mt
    have ts : T ⊆ S := tail_sub
    have mt : Mt ⊆ T := inter_subset_right
    have mm : Mt ⊆ M := inter_subset_left
    have ns : N ⊆ B := by
      intro i hi
      obtain ⟨u,v⟩ := mem_sdiff.mp hi
      exact mem_sdiff.mpr ⟨m u,fun w => v (mem_inter.mpr ⟨u,w⟩)⟩
    have dL : ∀ i ∈ T, lower c i ≤ L := by
      intro i l
      have := b i (ts l)
      unfold lower
      omega
    obtain ⟨A,r⟩ := ih (h.sub ts) k.tail mt dL
    have at' := r.sub.trans mt
    have dis : Disjoint A B := disjoint_left.mpr fun _ i j => (mem_sdiff.mp j).2 (at' i)
    obtain ⟨I,e⟩ := exchange h (at'.trans ts) sdiff_subset r.free k.first dis ns
    have isub : I ⊆ M := e.sub.trans (union_subset (r.sub.trans mm) sdiff_subset)
    obtain ⟨q,p,z⟩ := r.paid
    have cut : T \ A ⊆ S \ I := by
      intro i j
      obtain ⟨a,v⟩ := mem_sdiff.mp j
      refine mem_sdiff.mpr ⟨ts a,fun l => ?_⟩
      exact (mem_union.mp (e.sub l)).elim v (fun u => (mem_sdiff.mp (ns u)).2 a)
    refine ⟨I,isub,?_,e.next,raise (T \ A) q,raise_proper (e.stay.sub ?_) p,?_⟩
    · rintro ⟨i,u⟩
      apply e.pos
      by_cases v : i ∈ Mt
      · exact Or.inl (r.pos ⟨i,v⟩)
      · exact Or.inr ⟨i,mem_sdiff.mpr ⟨u,v⟩⟩
    · intro i j
      obtain ⟨l,v⟩ := mem_sdiff.mp j
      obtain ⟨s,n⟩ := mem_sdiff.mp l
      apply mem_sdiff.mpr
      refine ⟨mem_union.mpr ?_,n⟩
      by_cases a : i ∈ T
      · exact Or.inl (Classical.byContradiction fun r => v (mem_sdiff.mpr ⟨a,r⟩))
      · exact Or.inr (mem_sdiff.mpr ⟨s,a⟩)
    · have l : mass w N + mass w Mt = mass w M := mass_sdiff w mm
      have a := mass_sdiff w r.sub
      have i := mass_sdiff w isub
      have g := mass_sdiff d at'
      have j : cost d S c = cost d T (lower c) + mass d T := cost_lower _ _ _
      rw [cost_raise d cut,j]
      linarith [e.pay]

end Weighted
