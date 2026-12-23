import OwnCubeOriginPairs

/-! An injective prefix is necessary and sufficient to answer a
later index without revisiting that prefix. The present answers of
one and the same correct program need not be injective. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Feedback.Native (pack chooses)
open FinalWeave.Cube (Core)
open Bundle (pad stride padded)
namespace Pairs
variable {p : Bits} {n : ℕ} {T : Finset Bits} {F : Bits → Bits} {Y : Type}
    (P : Pairs p n)

def Can (T : Finset Bits) (view : Input n → Y) :=
  ∃ read : Y → Fin n → Bits, ∀ x i, read (view x) i∈cover p (P.full x i T).toFinset

theorem only_index (core : Core p T) (view : Input n → Y) :
    P.Can T view ↔ Function.Injective view := by
  constructor
  · rintro ⟨read,ok⟩ x y eq
    funext i
    by_contra diff
    have a := ok x i
    rw [eq] at a
    exact Set.disjoint_left.mp (P.incompatible x y i core diff) a (ok y i)
  intro inj
  have legal (x i) : ∃ c, c∈cover p (P.full x i T).toFinset := by
    have f := P.facet x i core
    obtain ⟨c,ok⟩ := core.face _ (Finset.erase_ssubset f.absent)
    refine ⟨c,Observation.restriction ?_ (covers.mpr ok)⟩
    intro z m
    exact Finset.mem_erase.mpr ((f.exactSet _).mp (List.mem_toFinset.mp m)).symm
  choose get works using legal
  refine ⟨Function.extend view get (fun _ _ => []),fun x i => ?_⟩
  rw [inj.extend_apply]
  exact works x i

theorem bits_iff (core : Core p T) (k : ℕ) :
    (∃ view : Input n → Fin k → Bool, P.Can T view) ↔ n≤k := by
  have eq : Fintype.card (Input n)≤Fintype.card (Fin k → Bool) ↔ n≤k := by
    simp only [Input,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    exact Nat.pow_le_pow_iff_right (by decide : 1<2)
  rw [←eq]
  constructor
  · rintro ⟨view,ok⟩
    exact Fintype.card_le_of_injective _ ((P.only_index core view).mp ok)
  intro size
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le size
  exact ⟨e,(P.only_index core e).mpr e.injective⟩

def now (F : Bits → Bits) (x : Input n) := Feedback.Native.print F p (P.first x)
def later (F : Bits → Bits) (T : Finset Bits) (x : Input n) (i : Fin n) :=
  Feedback.Native.print F p (P.full x i T)

theorem predict (core : Core p T) (choice : chooses F) (view : Input n → Y) :
    (∃ f : Y → Fin n → Bits, ∀ x i, f (view x) i=P.later F T x i) ↔
      Function.Injective view := by
  constructor
  · rintro ⟨f,law⟩
    exact (P.only_index core view).mp ⟨f,fun x i => by rw [law];exact P.winner x i core choice⟩
  intro one
  exact ⟨Function.extend view (P.later F T) (fun _ _ => []),fun x i => by rw [one.extend_apply]⟩

theorem bounded {view : Input n → Bits} (fee : ∀ x, (view x).length≤p.length^3)
    (small : stride p < n) : ¬Function.Injective view := by
  let code (x) := Feedback.Native.take (stride p) (pad p (view x))
  have read (x) : pairFst (Feedback.Native.word (code x))=view x := by
    rw [show Feedback.Native.word (code x)=pad p (view x) from
      Feedback.Native.raw (padded (fee x)),pad,pairFst_pair]
  intro inj
  have one : Function.Injective code := by
    intro x y eq
    apply inj
    rw [←read x,eq,read y]
  have le := Fintype.card_le_of_injective _ one
  change Fintype.card (Fin n → Bool)≤Fintype.card (Fin (stride p) → Bool) at le
  simp only [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at le
  exact small.not_ge ((Nat.pow_le_pow_iff_right (by decide : 1<2)).mp le)

def Break (F : Bits → Bits) (T : Finset Bits) :=
  ∃ x y : Input n, ∃ i : Fin n,
    x i≠y i ∧ (P.first x).toFinset≠(P.first y).toFinset ∧
    (pack p (P.first x)).length=(pack p (P.first y)).length ∧
    P.now F x=P.now F y ∧
    P.now F x∈cover p ((P.first x).toFinset ∪ (P.first y).toFinset) ∧
    Disjoint (cover p (P.full x i T).toFinset) (cover p (P.full y i T).toFinset) ∧
    P.later F T x i∈cover p (P.full x i T).toFinset ∧
    P.later F T y i∈cover p (P.full y i T).toFinset ∧
    P.later F T x i≠P.later F T y i

theorem split (core : Core p T) (choice : chooses F) (small : stride p<n) :
    P.Break F T := by
  let q : Fin n := ⟨0,(Nat.zero_le _).trans_lt small⟩
  have no := bounded (p:=p) (view:=P.now F) (fun x => (P.on_input x core choice q).1) small
  unfold Function.Injective at no
  push Not at no
  obtain ⟨x,y,same,diff⟩ := no
  have varies : ∃ i, x i≠y i := Classical.byContradiction fun all =>
    diff (funext fun i => Classical.byContradiction fun ne => all ⟨i,ne⟩)
  obtain ⟨i,ne⟩ := varies
  have first : P.now F x∈cover p (P.first x).toFinset := P.on_input x core choice q
  have second : P.now F y∈cover p (P.first y).toFinset := P.on_input y core choice q
  rw [←same] at second
  have bad := P.incompatible x y i core ne
  have px : P.later F T x i∈cover p (P.full x i T).toFinset := P.winner x i core choice
  have py : P.later F T y i∈cover p (P.full y i T).toFinset := P.winner y i core choice
  refine ⟨x,y,i,ne,fun eq => diff (P.sets x y eq),
    (P.initial_size x).trans (P.initial_size y).symm,same,⟨first.1,fun r m =>
      (Finset.mem_union.mp m).elim (first.2 r) (second.2 r)⟩,bad,px,py,?_⟩
  intro eq
  exact Set.disjoint_left.mp bad px (eq.symm ▸ py)

end Pairs

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.only_index
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.bits_iff
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.predict
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.split
