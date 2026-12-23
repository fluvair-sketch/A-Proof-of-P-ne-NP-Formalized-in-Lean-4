import OwnSweepClock
import OwnSweepQuery

/-! The interval is quantified over positions of one sweep, with
a binary clock. Both addressed cells are the genuine tape markers.
A different controller still gives a different raw query. -/
namespace CoastlineQ.Own.Sweep
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native (Bits viewMeta viewCell query addressAtMost NativeFits ActualTraceInv)
open Quant
open scoped Classical
noncomputable section

theorem distinct : Function.Injective addr := by
  intro i j e
  fin_cases i <;> fin_cases j <;> first | rfl | cases e

theorem limit (w : ℕ) (i : Fin 2) : addressAtMost (2^w-1) (addr i) := by
  fin_cases i <;> exact Nat.zero_le _

variable {j d u t Z H B : ℕ} (A : TM j) (q : (machine A).toTM.Q)

def key (n t u : ℕ) := query (machine A) (2*n+3) t (metaAt A q u) addr ink

def Track (d Z H : ℕ) :=
  ∀ u≤H, ∃ z, (machine A).toTM.reachesIn (Z-u) (Finish.checkpoint A d) z ∧
    viewMeta z=metaAt A q u

def Covers (sign : Bool) :=
  ∀ (d t : ℕ), 0<d → 0<t → ∀ f, A.reachesIn t (A.initCfg (Shore.page A d)) f →
    A.halted f → f.output.cells 1=Γ.ofBool sign →
      Track A q d (RealAuthor.whenAt A d t - (3*j+2)) (span j t)

theorem markers {z : Cfg 1 (machine A).toTM.Q}
    (run : (machine A).toTM.reachesIn t (Finish.checkpoint A d) z) :
    (fun i => viewCell z (addr i))=ink := by
  have start := reachesIn_startInvariant (rawCompiler_checkpoint_run A (Shore.suffix d))
    (Tape.StartInvariant.init_ofBool _) (fun _ => Tape.StartInvariant.init_nil)
    Tape.StartInvariant.init_nil
  have ok := reachesIn_startInvariant run start.1 start.2.1 start.2.2
  funext i
  fin_cases i
  · exact (ok.2.1 0).1
  exact ok.2.2.1

theorem recorded {C : RawCircuit} (route : Track A q d Z H)
    (pass : Contest.passes (Shore.page A d) C.encode)
    (deadline : Z≤(Select.packet A d).d) (small : u≤H) :
    Binary.observe C (key A q (Shore.page A d).length (Z-u) u)=true := by
  obtain ⟨z,path,m⟩ := route u small
  have v := markers A path
  have r := Select.terminal A d pass path ((Nat.sub_le Z u).trans deadline)
    _ distinct (limit _)
  erw [m,v] at r
  change Binary.observe C (query (machine A) (Shore.span A d) (Z-u) (metaAt A q u) addr ink)=true at r
  rw [Shore.time_level] at r
  exact r

def Allowed (d Z H B : ℕ) :=
  ∀ C : RawCircuit, C.encode.length≤B → Contest.passes (Shore.page A d) C.encode →
    ∀ u≤H, Binary.observe C (key A q (Shore.page A d).length (Z-u) u)=true

theorem force (go : q≠(machine A).toTM.qhalt) (admit : Allowed A q d Z H B)
    (C : RawCircuit) (ok : candidate (Select.packet A d) C)
    (bill : Contest.penalty (Shore.page A d).length C.encode.length≤B) :
    ∀ u≤H, Binary.observe C (key A q (Shore.page A d).length (Z-u) u)=true := by
  obtain ⟨G,cost,pass,eq⟩ := Select.lift A d C ok
  intro u small
  have y := eq (Z-u) (metaAt A q u) addr ink go
  change Binary.observe G (query (machine A) (Shore.span A d) (Z-u) (metaAt A q u) addr ink) =
    Binary.observe C (query (machine A) (Shore.span A d) (Z-u) (metaAt A q u) addr ink) at y
  rw [Shore.time_level] at y
  exact y.symm.trans (admit G (cost.trans bill) pass u small)

variable (v : (machine A).toTM.Q) (x : Qualified A)

theorem false_at (track : Track A v x.val Z H) (ne : v≠q) (small : u≤H)
    (a : Coast.Native.Addr) (w : Coast.Native.Ink) :
    ¬ActualTraceInv (machine A).toTM (packet A x).cfg (Z-u) (metaAt A q u) a w := by
  obtain ⟨z,p,eq⟩ := track u small
  rintro ⟨y,r,m,_⟩
  have same := TM.reachesIn_right_unique p ((Coast.Native.probeExact_iff _ _ _ _).mp r)
  exact ne (congrArg Coast.Native.Meta.state
    (eq.symm.trans ((congrArg viewMeta same).trans m.symm)))

theorem true_at (track : Track A v x.val Z H) (go : v≠(machine A).toTM.qhalt)
    (deadline : Z≤(packet A x).d) (small : u≤H)
    (C : RawCircuit) (ok : candidate (packet A x) C) :
    Binary.observe C (key A v (length A x) (Z-u) u)=true := by
  obtain ⟨z,p,eq⟩ := track u small
  have live : z.state≠(machine A).toTM.qhalt :=
    fun stop => go ((congrArg Coast.Native.Meta.state eq).symm.trans stop)
  have g := Own.legal A x
  have old := Reach.must g.1 g.2 ok p ((Nat.sub_le Z u).trans deadline) live
    addr distinct (limit _)
  have values := markers A p
  erw [eq,values] at old
  exact old

theorem fits (wide : Time.ready j A≤length A x) (time : Z<(packet A x).d)
    (small : u≤Z) : NativeFits (packet A x).w (Z-u) (metaAt A q u) addr := by
  have w := Time.fits A x wide Z time
  exact ⟨(Nat.sub_le _ _).trans_lt w.1,w.2.1,small.trans_lt w.1,w.2.2.2.1,limit _⟩

theorem different (ne : v≠q) (wide : Time.ready j A≤length A x)
    (time : Z<(packet A x).d) (small : u≤Z) :
    key A v (length A x) (Z-u) u≠key A q (length A x) (Z-u) u := by
  intro same
  have m := (Coast.Native.injective (raw:=machine A) (Own.legal A x).1.fit
    (fits A v x wide time small) (fits A q x wide time small) same).2.1
  exact ne (congrArg Coast.Native.Meta.state m)

end
end CoastlineQ.Own.Sweep
#print axioms CoastlineQ.Own.Sweep.recorded
#print axioms CoastlineQ.Own.Sweep.force
#print axioms CoastlineQ.Own.Sweep.false_at
#print axioms CoastlineQ.Own.Sweep.true_at
