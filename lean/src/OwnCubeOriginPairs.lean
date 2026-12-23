import OwnCubeOriginSix

/-! An index request on a fixed native page. Take one row of
each pair in the prefix. A single common continuation exposes
any chosen coordinate. Completing either input is feasible,
but no short answer can solve both when that coordinate differs. -/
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

open Feedback.Native (widthOK pack chooses)
open FinalWeave.Cube (fits)
variable {p c : Bits} {n : ℕ} {T : Finset Bits} {F : Bits → Bits}

structure Pairs (p : Bits) (n : ℕ) where
  row : Fin n → Bool → Bits
  required : ∀ i b, row i b∈forcedSet p
  different : ∀ i a j b, row i a=row j b → i=j ∧ a=b

theorem pairs (capacity : 2*n≤(forcedSet p).card) : Nonempty (Pairs p n) := by
  have cap : Fintype.card (Fin n × Bool) ≤ Fintype.card ↥(forcedSet p) := by
    rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool,Fintype.card_coe,Nat.mul_comm]
    exact capacity
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le cap
  refine ⟨⟨fun i b => (f (i,b)).val,fun i b => (f (i,b)).property,fun i a j b eq => ?_⟩⟩
  exact Prod.mk.inj (f.injective (Subtype.ext eq))

namespace Pairs
abbrev Input (n : ℕ) := Fin n → Bool
variable (P : Pairs p n) (x y : Input n) (i : Fin n)

def first := List.ofFn fun i => P.row i (x i)
def rest (T : Finset Bits) := ((T.erase (P.row i false)).erase (P.row i true)).toList
def full (T : Finset Bits) := P.first x ++ P.rest i T

theorem size : (P.first x).length=n := List.length_ofFn

theorem atRow : P.row i (x i)∈P.first x :=
  List.mem_ofFn.mpr ⟨i,rfl⟩

theorem missing : P.row i (!(x i))∉P.first x := by
  intro m
  obtain ⟨j,e⟩ := List.mem_ofFn.mp m
  obtain ⟨rfl,h⟩ := P.different _ _ _ _ e
  cases val : x j <;> simp [val] at h

theorem sets (e : (P.first x).toFinset=(P.first y).toFinset) : x=y := by
  funext i
  have mem := List.mem_toFinset.mpr (P.atRow x i)
  rw [e,List.mem_toFinset] at mem
  obtain ⟨j,h⟩ := List.mem_ofFn.mp mem
  obtain ⟨rfl,b⟩ := P.different _ _ _ _ h
  exact b.symm

theorem contains : (P.first x).toFinset⊆forcedSet p := by
  intro z m
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp (List.mem_toFinset.mp m)
  exact P.required j _

theorem typed : widthOK p (P.first x) :=
  fun _ m => (member.mp (P.contains x (List.mem_toFinset.mpr m))).1

theorem initial_size :
    (pack p (P.first x)).length=2*p.length+4+(Shore.width p+2)*n := by
  rw [Inspect.size (P.typed x),P.size]

theorem facet (core : Core p T) :
    Inspect.Facet p T (P.row i (!(x i))) (P.full x i T) := by
  refine ⟨core,all_cores core (P.required _ _),fun z => ?_⟩
  rw [full,List.mem_append,rest,Finset.mem_toList,Finset.mem_erase,Finset.mem_erase]
  constructor
  · rintro (old|⟨b,a,r⟩)
    · exact ⟨all_cores core (P.contains x (List.mem_toFinset.mpr old)),
        fun e => P.missing x i (e ▸ old)⟩
    exact ⟨r,by cases x i <;> simp [b,a]⟩
  rintro ⟨inT,away⟩
  by_cases already : z=P.row i (x i)
  · exact .inl (already.symm ▸ P.atRow x i)
  right
  cases h : x i <;> simp only [h,Bool.not_false,Bool.not_true] at away already <;>
    exact ⟨by assumption,by assumption,inT⟩

theorem base (core : Core p T) (i : Fin n) : fits p (P.first x).toFinset := by
  apply core.face
  exact ⟨(P.contains x).trans (all_cores core),fun back => P.missing x i
    (List.mem_toFinset.mp (back (all_cores core (P.required _ _))))⟩

theorem on_input (core : Core p T) (choice : chooses F) (i : Fin n) :
    Feedback.Native.print F p (P.first x)∈cover p (P.first x).toFinset := by
  obtain ⟨d,h⟩ := P.base x core i
  exact from_list.mpr (choice _ _ (P.typed x) ⟨d,from_list.mp (covers.mpr h)⟩)

theorem winner (core : Core p T) (choice : chooses F) :
    Feedback.Native.print F p (P.full x i T)∈cover p (P.full x i T).toFinset :=
  from_list.mpr ((P.facet x i core).success choice).1

theorem unused (core : Core p T) (fit : c∈cover p (P.full x i T).toFinset) :
    ¬demand p c (P.row i (!(x i))) := by
  intro yes
  refine core.whole ⟨c,fit.1,fun r m => ?_⟩
  by_cases e : r=P.row i (!(x i))
  · exact e.symm ▸ yes
  exact fit.2 r (List.mem_toFinset.mpr (((P.facet x i core).exactSet r).mpr
    ⟨Finset.mem_toList.mp m,e⟩))

theorem incompatible (core : Core p T) (diff : x i≠y i) :
    Disjoint (cover p (P.full x i T).toFinset) (cover p (P.full y i T).toFinset) := by
  refine Set.disjoint_left.mpr (fun d a b => P.unused x i core a ?_)
  have bit : (!(x i))=y i := (by decide : ∀ q r : Bool, q≠r → (!q)=r) _ _ diff
  rw [bit]
  exact b.2 _ (List.mem_toFinset.mpr (List.mem_append_left _ (P.atRow y i)))

end Pairs

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.facet
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.incompatible
#print axioms CoastlineQ.Own.Cube.OriginCut.Pairs.winner
