import OracleWorlds
import ScreenResult

/-! Use the actual two availability questions on the source.
All later expansion, verification and obstruction queries consume
the public word only. No call returns to an earlier source. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open Spot.Ordered (obstruction shrinks)
open Elevator.Middle (board possibilities compress)
open PNP.PrefixLanguage (Live)

def turn (b : Bool) (x : W) :=
  pair (pairFst (pairFst x)) (pairSnd (pairFst x)++[b])
def branchSet (b : Bool) : Language := {x | Elevator.Middle.branch (pairFst x) b}

theorem turn_fp (b : Bool) : turn b∈FP :=
  mem_FP_pair (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (Cobham.appendFn_mem_FP (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
      (constFn_mem_FP [b]))

theorem key (b : Bool) (x : W) :
    turn b x∈PNP.PrefixLanguage.language ↔ Elevator.Middle.branch (pairFst x) b := mem_pairLang_pair _ _ _

def generate (A : BooleanOracle) (f : W → W) (x : W) :=
  board (A (f (turn false x)),A (f (turn true x))) (pairSnd x)

theorem mask_exact {A : BooleanOracle} {f : W → W}
    (h : ∀ x, A (f x)=true ↔ x∈PNP.PrefixLanguage.language) : generate A f=compress := by
  funext x
  have p (b) : A (f (turn b x))=decide (Elevator.Middle.branch (pairFst x) b) :=
    Bool.eq_iff_iff.mpr (((h _).trans (key _ _)).trans decide_eq_true_iff.symm)
  rw [generate,p,p,compress,possibilities]

structure BoardAgreement (A B : BooleanOracle) (f g : W → W) : Prop where
  fastPrefix : f∈FP
  fastObstruction : g∈FP
  mask : generate A f=compress ∧ generate B f=compress
  questions : ∀ b, (f ∘ turn b)∈FP ∧ sameTrace A B (branchSet b) (f ∘ turn b)
  newOnly : ∀ z, A (g z)=B (g z) ∧ (A (g z)=true ↔ ¬shrinks false z)
  boolean : sameTrace A B obstruction g
  raw : sameTrace A B PNP.PrefixLanguage.language f

theorem realize {U C A B : BooleanOracle} (p : Worlds U C A B) :
    ∃ f g, BoardAgreement A B f g := by
  obtain ⟨f,h,r,t,c⟩ := ordinary p _ PNP.PrefixLanguage.mem_NP
  obtain ⟨g,u,s,v,k⟩ := ordinary p _ Spot.Ordered.complete_problem.2.1.1
  have tb (x) : B (f x)=true ↔ x∈PNP.PrefixLanguage.language := by rw [←r];exact t x
  refine ⟨f,g,h,u,⟨mask_exact t,mask_exact tb⟩,fun b => ?_,fun z => ⟨s z,v z⟩,k,c⟩
  have q : (f ∘ turn b)∈FP := mem_FP_comp (turn_fp b) h
  exact ⟨q,shared q (fun x => (t _).trans (key b x)) (fun x => (tb _).trans (key b x))⟩

theorem timed {A B : BooleanOracle} {L : Language} {f : W → W} (p : sameTrace A B L f) :
    L∈det A ∧ L∈det B := by
  obtain ⟨n,d,N,T,c,u,v,_⟩ := p
  exact ⟨⟨n,d,N,T,c,u⟩,⟨n,d,N,T,c,v⟩⟩

theorem obstruction_contrast {A B : BooleanOracle} {f g : W → W} (p : BoardAgreement A B f g) :
    obstruction∈det A ∧ obstruction∈det B ∧
    (∀ b, branchSet b∈det A ∧ branchSet b∈det B) ∧
    (∀ w : W, let z := Spot.Free.board w
              A (g z)=true ∧ B (g z)=true ∧ ¬shrinks false z ∧ shrinks true z) := by
  refine ⟨(timed p.boolean).1,(timed p.boolean).2,fun b => timed (p.questions b).2,fun w => ?_⟩
  have x := (Spot.Ordered.two_returns w).2
  have a := p.newOnly (Spot.Free.board w)
  have v := a.2.mpr x.1
  exact ⟨v,a.1.symm.trans v,x⟩

theorem common_turns (U : BooleanOracle) :
    ∃ C A B f g, Worlds U C A B ∧ BoardAgreement A B f g ∧
      (∀ L∈NP, common A B L) ∧
      (∀ z, A (false::false::z)=U z ∧ B (false::false::z)=U z) ∧
      (det A=nondet A ∧ det B≠nondet B) ∧
      (∀ d, Spot.Ordered.code d∈FP ∧ Spot.Ordered.solve d∈FP ∧ Spot.Ordered.clocked d∈FP) ∧
      (∀ w : W, let z := Spot.Free.board w
                A (g z)=true ∧ B (g z)=true ∧ ¬shrinks false z ∧ shrinks true z) := by
  obtain ⟨C,A,B,p⟩ := worlds U
  obtain ⟨f,g,h⟩ := realize p
  exact ⟨C,A,B,f,g,p,h,ordinary p,same_public p,⟨p.plus,p.minus⟩,
    fun d => ⟨Spot.Ordered.quick d,(Spot.Ordered.given d).2,Spot.Ordered.polynomial d⟩,
    (obstruction_contrast h).2.2.2⟩

end
end KnotRoundTrip.Next.OracleControl
