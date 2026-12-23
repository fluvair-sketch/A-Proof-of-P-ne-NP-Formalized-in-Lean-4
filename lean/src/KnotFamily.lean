import KnotPivots

/-!
Correct replies can be joined pointwise by the larger witness.
An obstruction to a whole finite family can therefore be triangular
on one common list of predecessor pairs, on the very same input.
-/
namespace KnotRoundTrip.Menu
open VerifierLift VerifierLift.Known
open KnotRoundTrip.Pivots
open Complexity BarrierRoundTrip
open Source (Word)
open scoped Classical
noncomputable section

abbrev Program := Word → Word
def valid (f : Program) := f ∈ FP ∧ correct f
def dominates (f g : Program) := ∀ y a, eligible y a → g (pair y a) ≤ f (pair y a)

def join (f g : Program) (z : Word) := if Thread.leading (f z) (g z) then g z else f z

theorem join_ok {f g : Program} (p : valid f) (q : valid g) :
    valid (join f g) ∧ dominates (join f g) f ∧ dominates (join f g) g := by
  have order (y a) (h : eligible y a) :
      Thread.leading (f (pair y a)) (g (pair y a)) ↔ f (pair y a)<g (pair y a) :=
    Thread.leading_iff _ _ (((p.2 _ _ h).2.1.1.1).trans (q.2 _ _ h).2.1.1.1.symm)
  refine ⟨⟨(Thread.leading_fp p.1 q.1).ite_mem_FP q.1 p.1,?_⟩,?_,?_⟩
  · intro y a h
    unfold join; split
    · exact q.2 _ _ h
    · exact p.2 _ _ h
  · intro y a h
    unfold join;split
    · next e => exact ((order _ _ h).mp e).le
    · exact le_rfl
  · intro y a h
    unfold join;split
    · exact le_rfl
    · next e => exact le_of_not_gt (mt (order _ _ h).mpr e)

theorem envelope (S : Finset Program) (good : ∀ g ∈ S, valid g) :
    ∃ f, valid f ∧ ∀ g ∈ S, dominates f g := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨reply,⟨public_fp,fun y a h => (answer y a h).1⟩,by simp⟩
  | @insert g S _ ih =>
    obtain ⟨f,hf,all⟩ := ih (fun a ha => good _ (Finset.mem_insert_of_mem ha))
    obtain ⟨ok,l,r⟩ := join_ok hf (good _ (Finset.mem_insert_self _ _))
    refine ⟨join f g,ok,fun a ha => ?_⟩
    rcases Finset.mem_insert.mp ha with e|k
    · rw [e];exact r
    exact fun y b h => (all a k y b h).trans (l y b h)

theorem monotone {f g : Program} (hf : correct f) (h : dominates f g) (y : Word) :
    missed f y ⊆ missed g y := by
  intro a m
  obtain ⟨e,ne⟩ := Pivots.mem.mp m
  have lt := lt_of_le_of_ne (Pivots.earlier hf e).2.2 ne
  exact Pivots.mem.mpr ⟨e,(lt_of_le_of_lt (h y a e) lt).ne⟩

def Common : Prop := ∀ S : Finset Program, (∀ f ∈ S, valid f) →
  ∀ p : Polynomial ℕ, ∀ N : ℕ, ∃ y : Word, y ∈ Anchor.visible ∧ N ≤ y.length ∧
  ∃ T : Finset Word, p.eval y.length < T.card ∧
  ∀ f ∈ S, T ⊆ missed f y ∧ (minor f y T).rank=T.card ∧
    (∀ a ∈ T, restricted f y (Loop.name y a) (Loop.name y (Loop.perm y a))= -1) ∧
    2*T.card ≤ (Link.pairing (restricted f y)).rank

theorem together : Common ↔ P≠NP := by
  constructor
  · intro force eq
    obtain ⟨f,hf,ok,zero⟩ := successful eq
    obtain ⟨y,_,_,T,big,all⟩ := force {f} (by simpa [valid] using And.intro hf ok) 0 0
    have pos := Finset.card_le_card (all f (Finset.mem_singleton_self _)).1
    rw [← price ok,zero] at pos
    omega
  · intro sep S good p N
    obtain ⟨f,ok,dom⟩ := envelope S good
    obtain ⟨x,_,_,size,vis,lo,_⟩ := large sep f ok.1 p N
    let y := expand x
    have lower := lo _ (values f y).2.1.1
    have size' : p.eval y.length < debt f y := Nat.lt_of_add_lt_add_left lower
    refine ⟨y,vis,size,missed f y,by rw [← price ok.2];exact size',fun g hg => ?_⟩
    have sub := monotone ok.2 (dom g hg) y
    have q := (good g hg).2
    refine ⟨sub,independent q sub,fun _ h => diagonal q (sub h),?_⟩
    rw [(linking q y).1]
    exact Nat.mul_le_mul_left _ (Finset.card_le_card sub)

theorem r1 : PNP.ArithmeticTransfer.SourceTransfer ↔ Common :=
  Positive.Lap.r1_strength.trans together.symm

/-- Even when every proposal has to be correct globally, any
finite observation of a globally correct function can be matched in FP. -/
theorem density (f : Program) (ok : correct f) (S : Finset Word) :
    ∃ g, valid g ∧ ∀ z ∈ S, g z = f z := by
  let L := S.sup List.length
  let g := fun z : Word => if z.length ≤ L then f (z.take L) else reply z
  have part := mem_FP_of_bounded_key (take_mem_FP id_mem_FP (UnaryFn.const L))
    (L:=L) (fun _ => List.length_take_le _ _) f
  have fp : g ∈ FP := (FPPred.le (UnaryFn.length id_mem_FP) (UnaryFn.const L)).ite_mem_FP
    part public_fp
  have inside (z : Word) (h : z.length ≤ L) : g z=f z := by
    unfold g
    rw [ite_eq_left h,List.take_of_length_le h]
  refine ⟨g,⟨fp,?_⟩,fun z hz => inside z (Finset.le_sup hz)⟩
  intro y a h
  by_cases small : (pair y a).length≤L
  · rw [inside _ small];exact ok _ _ h
  · unfold g
    rw [ite_eq_right small]
    exact (answer y a h).1

theorem observation {B : Type*} (F : Program → B) (f : Program) (ok : correct f)
    (finite : ∃ S : Finset Word, ∀ g, (∀ z ∈ S, g z=f z) → F g=F f) :
    ∃ g, valid g ∧ F g=F f := by
  obtain ⟨S,h⟩ := finite
  obtain ⟨g,v,e⟩ := density f ok S
  exact ⟨g,v,h _ e⟩

end
end KnotRoundTrip.Menu
