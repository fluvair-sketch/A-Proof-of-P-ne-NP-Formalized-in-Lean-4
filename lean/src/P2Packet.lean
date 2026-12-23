import IContrast
import PositiveInvariant

/-! Direct return, with the observation loss on the SECOND leg only.
The P-side support is the set of genuine candidate addresses marked
by the gate. The first projection onto that support has a uniform
section. The second fibre contains ALL actual valid packets, with
the public tags of the original positive problem. -/
namespace KnotRoundTrip.Next.Reverse
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Built Public candidate best ports allowed)
open Plain (sound price discarded)
open BarrierRoundTrip.Positive (validPacket listed self pack)
open Register (Gate)
open scoped Classical
noncomputable section
variable {x y a h w : W} {D : Gate}

def selected (D : Gate) (x a : W) := D x a=true ∧ candidate x a
def packet (D : Gate) (x a w : W) := selected D x a ∧ validPacket x a w
def track (D : Gate) (x a : W) (s t : Bool) :=
  ∃ w, packet D x a w ∧ listed a w s t
def missing (D : Gate) (x a : W) :=
  track D x a false true ∧ ¬track D x a true true
def returned (D : Gate) (x a : W) := track D x a true true
def norm (D : Gate) : Gate := fun x a => decide (selected D x a)

theorem public_selection (d : Public D) :
    FPPred (fun z => selected D (pairFst z) (pairSnd z)) :=
  d.and (Thread.candidate_fp pairFst_mem_FP pairSnd_mem_FP)
theorem fast (d : Public D) : Public (norm D) :=
  (public_selection d).of_iff fun _ => decide_eq_true_iff.symm
theorem normalized (d : Gate) (x a : W) :
    norm d x a=true ↔ selected d x a := decide_eq_true_iff

/-- First transfer. Any actual selected positive applicant projects
to its address, with a canonical section computable in FP. -/
theorem first (D : Gate) (x a : W) :
    ((∃ w, packet D x a w) ↔ selected D x a) ∧
    (selected D x a ↔ packet D x a (self (pair x a))) ∧
    pairFst (self (pair x a))=a := by
  have self_ok : selected D x a → packet D x a (self (pair x a)) :=
    fun t => ⟨t,(Positive.self_test _ _).mpr t.2⟩
  exact ⟨⟨fun ⟨_,h⟩ => h.1,fun t => ⟨_,self_ok t⟩⟩,⟨self_ok,And.left⟩,
    by rw [self,pairSnd_pair,(Positive.code _ _).1]⟩

theorem verify (d : Public D) {x a w : W → W} (u : x∈FP) (v : a∈FP) (r : w∈FP) :
    FPPred (fun z => packet D (x z) (a z) (w z)) := by
  have t := (public_selection d).comp (mem_FP_pair u v)
  exact (t.and (Positive.valid_fp u v r)).of_iff (by intro z;simp [packet])

theorem retains (D : Gate) (x a : W) :
    (∃ w, packet D x a w) ↔ ∃ w, packet D x a w ∧ listed a w true false :=
  ⟨fun ⟨w,p⟩ => ⟨w,p,(Positive.mandatory p.2).2.2.1⟩,fun ⟨w,p,_⟩ => ⟨w,p⟩⟩

theorem yes01 (D : Gate) (x a : W) :
    track D x a false true ↔ selected D x a := by
  refine ⟨fun ⟨_,p,_⟩ => p.1,fun m => ?_⟩
  have s := (first D x a).2.1.mp m
  exact ⟨_,s,(Positive.mandatory s.2).2.1⟩

theorem yes11 (D : Gate) (x a : W) :
    returned D x a ↔ selected D x a ∧ ∃ b, candidate x b ∧ a<b := by
  constructor
  · rintro ⟨w,p,t⟩
    exact ⟨p.1,_,p.2.1.2.1,(Positive.mandatory p.2).2.2.2.mp t⟩
  rintro ⟨m,b,c,l⟩
  have q := (Positive.packed x a b).mpr ⟨m.2.1,c,l.le⟩
  exact ⟨_,⟨m,q⟩,(Positive.mandatory q).2.2.2.mpr (by rw [(Positive.code _ _).1];exact l)⟩

theorem active (D : Gate) (x a : W) :
    returned D x a ↔ selected D x a ∧ ¬best x a := by
  rw [yes11]
  apply and_congr_right
  intro m
  constructor
  · rintro ⟨b,c,l⟩ h;exact not_lt_of_ge (h.2 _ c) l
  intro bad
  by_contra! none
  exact bad ⟨m.2,none⟩

theorem recognized : missing D x a ↔ D x a=true ∧ best x a := by
  change track D x a false true ∧ ¬returned D x a ↔ _
  rw [yes01,active]
  constructor
  · rintro ⟨p,n⟩
    exact ⟨p.1,Classical.byContradiction fun e => n ⟨p,e⟩⟩
  exact fun ⟨m,b⟩ => ⟨⟨m,b.1⟩,fun p => p.2 b⟩

theorem obligatory (b : Built x y) (s : sound x y (D x)) :
    missing D x a ↔ best x a :=
  recognized.trans ⟨And.right,fun top =>
    ⟨Plain.says_no b ((Thread.missing b _).mpr top) _ s,top⟩⟩

/-- All observations use the same physical ticket. At the sole
exception, every valid packet prints 01 and 10, but none prints 11. -/
theorem second (b : Built x y) (s : sound x y (D x)) :
    (∃! a, missing D x a) ∧
    ∀ a, missing D x a →
    (∃! w, packet D x a w) ∧
    (∀ w, packet D x a w →
       Positive.exhaustive x a w ∧ listed a w false true ∧ listed a w true false ∧
       ¬listed a w true true ∧ Positive.sent a w false=2 ∧ Positive.sent a w true=1) := by
  refine ⟨by simpa only [obligatory b s] using Thread.max_unique x,fun a e => ?_⟩
  have top := (obligatory b s).mp e
  have m := (yes01 D x a).mp e.1
  obtain ⟨w,q,unique⟩ := (Positive.terminal_packet top).2
  refine ⟨⟨w,⟨m,q⟩,fun v t => unique v t.2⟩,fun v t => ?_⟩
  have yes := Positive.mandatory t.2
  exact ⟨(Positive.characterized t.2).mpr (.inr top),yes.2.1,yes.2.2.1,
    fun r => e.2 ⟨v,t,r⟩,Positive.actual_count top t.2⟩

theorem at_original (b : Built x y) (s : sound x y (D x)) (a : W) :
    missing D x a ↔ Shores.hole y a :=
  (obligatory b s).trans (Thread.missing b _).symm

end
end KnotRoundTrip.Next.Reverse
