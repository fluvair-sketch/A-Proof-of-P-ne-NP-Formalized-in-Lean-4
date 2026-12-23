import OwnCubeContextSignal

/-! If a word-dependent rule succeeds on a family of earlier
single-fault records, then repeating ONE later record in all the
positions is enough for the very same rule. Only its two constant
input sections are used. Their implementation still has to be paid. -/
namespace CoastlineQ.Own.Cube.Context
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Coast.Native Feedback.Native
open Pinned (GoodAt)
open Quant
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {ι : Type} {f : Rule ι} {P : Packet} {n t k l : ℕ} {A : TM k}
    {C : ι → RawCircuit} {clock : ι → ℕ} {line : ι → Bits}
    {r : Bits} {T : Finset Bits} {D G : RawCircuit}

def diagonal (P : Packet) (f : Rule ι) (D : RawCircuit) := mix P f (fun _ => D)

theorem sections (P : Packet) (f : Rule ι) (D : RawCircuit) (t : ℕ)
    (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink) :
    diagonal P f D t m a v =
      if inv P D t m a v then sectionAt P f (fun _ => true) t m a v
      else sectionAt P f (zero ι) t m a v := by
  rw [diagonal,mix]
  cases inv P D t m a v <;> rfl

theorem full (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (core : Core (Shore.page A l) T)
    (paid : Paid (Select.packet A l) (Shore.page A l).length C)
    (one : ∀ i, Fault (Shore.page A l) (C i).encode (line i))
    (repair : ∀ r∈T, GoodAt (Select.packet A l) (mix (Select.packet A l) f C) r) :
    ∀ r, GoodAt (Select.packet A l) (mix (Select.packet A l) f C) r := by
  intro r
  by_cases m : r∈T
  · exact repair r m
  have valid : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  apply law C paid
  intro i
  exact (Block.worker A l _ _).mp (((one i).pass valid r).mpr
    (fun e => m (e.symm ▸ (compulsory (one i)).2 _ core)))

theorem at_later (big : 4096≤(Shore.page A l).length)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (real : ∀ i, Bare.RealAt A l (clock i) (line i))
    (one : ∀ i, Fault (Shore.page A l) (C i).encode (line i))
    (all : ∀ r, GoodAt (Select.packet A l) (mix (Select.packet A l) f C) r)
    (later : Bare.RealAt A l t r) (single : Fault (Shore.page A l) D.encode r)
    (order : ∀ i, clock i<t) :
    GoodAt (Select.packet A l) (diagonal (Select.packet A l) f D) r := by
  let P := Select.packet A l
  have bad := Chrono.miss later single
  obtain ⟨z,y,path,step,row⟩ := later
  have label : decodeTrialBits (k:=2) P.w P.state r =
      some (.closure t (viewMeta z) (Slice.heads (viewMeta y)) (Slice.fields z y)) := row
  obtain ⟨_,_,off⟩ := bad.at_time _ _ _ label
  have late := empty (P:=P) (Shore.time_level A l) big (Select.codec A l) (Select.space A l)
    law all (fun i => Chrono.miss (real i) (one i)) (vanishing real one)
    (P.D.toTM.reachesIn_snoc path step) bad.time (fun i => Nat.succ_lt_succ (order i))
  have inj : Function.Injective (Slice.heads (viewMeta y)) := by
    intro i j e
    fin_cases i <;> fin_cases j <;> first | rfl | cases e
  have accepts := late _ inj (Stop.closureBound label)
  obtain ⟨_,state,letters⟩ := exactLocalStep step (TM.input_cells_eq_of_reachesIn path)
  have pos : Staged.after P (viewMeta z) (Slice.fields z y)=viewMeta y := state.symm
  have contents : Staged.contents P (viewMeta z) (Slice.heads (viewMeta y)) (Slice.fields z y)=
      fun i => viewCell y (Slice.heads (viewMeta y) i) := funext fun i => (letters _).symm
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ label,Stop.transition]
  intro _ _
  rw [sections,off,ite_eq_right Bool.false_ne_true,pos,contents]
  exact accepts

theorem replace (big : 4096≤(Shore.page A l).length)
    (law : Reliable (Select.packet A l) (Shore.page A l).length f)
    (real : ∀ i, Bare.RealAt A l (clock i) (line i))
    (one : ∀ i, Fault (Shore.page A l) (C i).encode (line i))
    (all : ∀ r, GoodAt (Select.packet A l) (mix (Select.packet A l) f C) r)
    (later : Bare.RealAt A l t r) (single : Fault (Shore.page A l) D.encode r)
    (formed : D.WellFormed (width (Select.packet A l).w))
    (order : ∀ i, clock i<t) :
    ∀ z, GoodAt (Select.packet A l) (diagonal (Select.packet A l) f D) z := by
  intro z
  by_cases e : z=r
  · subst z
    exact at_later big law real one all later single order
  exact law (fun _ => D) (fun _ => ⟨formed,single.1⟩) z
    (fun _ => (Chrono.miss later single).others _ e)

theorem price (real : Shore.real A l)
    (solves : ∀ z, GoodAt (Select.packet A l) (diagonal (Select.packet A l) f D) z)
    (implements : inv (Select.packet A l) G=diagonal (Select.packet A l) f D) :
    (Shore.page A l).length^3<G.encode.length := by
  by_contra! fee
  apply Shore.no real
  have dom : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  apply (Shore.original _).mpr
  refine ⟨dom,_,fee,fun z _ => (Block.worker _ _ _ z).mpr ?_⟩
  rw [implements]
  exact solves z

end
end CoastlineQ.Own.Cube.Context
#print axioms CoastlineQ.Own.Cube.Context.full
#print axioms CoastlineQ.Own.Cube.Context.replace
#print axioms CoastlineQ.Own.Cube.Context.price
