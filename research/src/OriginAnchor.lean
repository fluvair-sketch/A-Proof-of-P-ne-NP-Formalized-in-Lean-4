import OriginRepair
import OwnFieldsRaw

/-! A deterministic two-cell snapshot can be read from the star at an arbitrary public address on the opposite tape. The auxiliary symbol is quantified independently on the two queries. Determinism, not a guessed join rule, identifies their configurations. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

open Bus (Reading panel)
variable {D : TMDesc} {w b : ℕ} {C : RawCircuit}
def mate (b : ℕ) : Writable → Writable
  | .work _ => .out b
  | .out _ => .work b
def pairAt {α : Type} (u v : α) : Fin 2 → α := fun i => if i=0 then u else v
def arm (b : ℕ) (a : Writable) := pairAt a (mate b a)
theorem different (b : ℕ) (a : Writable) : Function.Injective (arm b a) := by
  intro i j
  fin_cases i <;> fin_cases j <;> cases a <;> simp [arm,pairAt,mate]
theorem arm_level (b : ℕ) (a : Writable) : Own.index (arm b a 1)=b := by cases a <;> rfl

def star (b : ℕ) (i : Fin 2) (l : Γ) (x : Reading D w) : Bits :=
  query D w x.t x.m (arm b (x.a i)) (pairAt (x.v i) l)
theorem arm_fits (x : Reading D w) (i : Fin 2) (a : b<2^w) :
    NativeFits w x.t x.m (arm b (x.a i)) := by
  obtain ⟨j,g,l,u,s⟩ := x.bound
  refine ⟨j,g,l,u,fun k => ?_⟩
  fin_cases k
  · exact s i
  change addressAtMost _ (mate b (x.a i))
  cases x.a i <;> exact Nat.le_sub_one_of_lt a

def seen (P : Packet) (b : ℕ) (i : Fin 2) (l : Γ) (x : Reading P.D P.w) :=
  ActualTraceInv P.D.toTM P.cfg x.t x.m (arm b (x.a i)) (pairAt (x.v i) l)
def atPair (P : Packet) (x : Reading P.D P.w) :=
  ActualTraceInv P.D.toTM P.cfg x.t x.m x.a x.v

theorem common (P : Packet) (b : ℕ) (x : Reading P.D P.w) :
    atPair P x ↔ (∃ l, seen P b 0 l x) ∧ (∃ l, seen P b 1 l x) := by
  constructor
  · rintro ⟨c,h,u,p⟩
    have side (i : Fin 2) : ∃ l, seen P b i l x := by
      refine ⟨viewCell c (mate b (x.a i)),c,h,u,fun k => ?_⟩
      fin_cases k
      · exact p i
      rfl
    exact ⟨side _,side _⟩
  rintro ⟨⟨_,c,f,m,v⟩,⟨_,d,g,_,u⟩⟩
  have e : d=c := Option.some.inj (g.symm.trans f)
  subst d
  refine ⟨c,f,m,fun i => ?_⟩
  fin_cases i
  · exact v 0
  exact u 0

def sliceWords (P : Packet) (b : ℕ) (z : Bits) :=
  ∃ (x : Reading P.D P.w) (i : Fin 2) (l : Γ), star b i l x=z
def truth (P : Packet) (z : Bits) :=
  ∃ x : Reading P.D P.w, (Bus.panel P.D P.w).bits x=z ∧ atPair P x
theorem truthful (s : P.D.w<P.w) (x : Reading P.D P.w) :
    truth P ((Bus.panel P.D P.w).bits x) ↔ atPair P x := by
  refine ⟨fun ⟨y,g,h⟩ => ?_,fun h => ⟨x,rfl,h⟩⟩
  obtain ⟨t,m,a,v⟩ := KnotRoundTrip.Next.Coast.Native.injective s y.bound x.bound g
  unfold atPair at *
  rw [←t,←m,←a,←v]
  exact h
theorem truth_star (s : P.D.w<P.w) (u : b<2^P.w)
    (x : Reading P.D P.w) (i : Fin 2) (l : Γ) :
    truth P (star b i l x) ↔ seen P b i l x :=
  truthful s ⟨x.t,x.m,_,pairAt (x.v i) l,arm_fits x i u⟩

theorem shape_of_slice (a : b<2^P.w) (v : sliceWords P b z) :
    ∃ x : Reading P.D P.w, (Bus.panel P.D P.w).bits x=z ∧ Function.Injective x.a ∧
      Own.index (x.a 1)=b ∧ x.a 1=mate b (x.a 0) := by
  obtain ⟨x,i,l,rfl⟩ := v
  exact ⟨⟨x.t,x.m,_,pairAt (x.v i) l,arm_fits x i a⟩,rfl,different _ _,arm_level _ _,rfl⟩
theorem slice_unique {b' : ℕ} (s : P.D.w<P.w) (a : b<2^P.w) (a' : b'<2^P.w)
    (v : sliceWords P b z) (v' : sliceWords P b' z) : b=b' := by
  obtain ⟨x,g,_,h,_⟩ := shape_of_slice a v
  obtain ⟨y,q,_,u,_⟩ := shape_of_slice a' v'
  have e := (KnotRoundTrip.Next.Coast.Native.injective s x.bound y.bound (g.trans q.symm)).2.2.1
  rw [←h,←u,e]

def badAt (P : Packet) (b : ℕ) (C : RawCircuit) :=
  (words (width P.w)).filter (fun z => sliceWords P b z ∧ ¬(z∈allowed C ↔ truth P z))
theorem bad_iff : z∈badAt P b C ↔ sliceWords P b z ∧ ¬(z∈allowed C ↔ truth P z) := by
  rw [badAt,Finset.mem_filter]
  refine and_iff_right_of_imp (fun h => (words_iff _ _).mpr ?_)
  obtain ⟨x,i,l,rfl⟩ := h.1
  exact KnotRoundTrip.Next.Coast.Native.fixed _ _ _

def anchorExact (P : Packet) (b : ℕ) (C : RawCircuit) :=
  ∀ x : Reading P.D P.w, ∀ i l, star b i l x∈allowed C ↔ seen P b i l x
theorem correct_star (s : P.D.w<P.w) (u : b<2^P.w) (wf : C.WellFormed (width P.w)) :
    ∃ R : RawCircuit, R.WellFormed (width P.w) ∧
      R.length≤fixCost (width P.w) (baseCost C) (badAt P b C).card ∧ anchorExact P b R := by
  let V := badAt P b C
  let D := V.filter (truth P)
  let E := V.filter (fun z => ¬truth P z)
  have f (z) (h : z∈V) : z.length=width P.w :=
    (words_iff _ _).mp (Finset.mem_filter.mp h).1
  obtain ⟨R,w,g,k⟩ := patch (by unfold width;omega : 0<width P.w) wf
    (D:=D) (E:=E) (fun _ v => f _ (Finset.mem_filter.mp v).1)
    (fun _ v => f _ (Finset.mem_filter.mp v).1)
  have total : D.card+E.card=V.card := Finset.card_filter_add_card_filter_not (truth P)
  rw [total] at g
  refine ⟨R,w,g,fun x i l => ?_⟩
  have a : sliceWords P b (star b i l x) := ⟨x,i,l,rfl⟩
  rw [k (star b i l x) (KnotRoundTrip.Next.Coast.Native.fixed _ _ _),←truth_star s u]
  simp only [D,E,V,Finset.mem_filter,bad_iff,a,true_and]
  tauto

end
end CoastlineQ.Own.Origin
