import OwnCubeBlock
import OwnReach

/-! Restrict only the checking horizon. All other fields, the
physical configuration, the binary clock width, and the circuit
are identical. This lets a single failed KEEP give an exact
prefix statement for the ordinary checker. -/
namespace CoastlineQ.Own.Cube.Chrono
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open Quant
open Pinned (GoodAt)
open scoped Classical
noncomputable section

variable {P : Packet} {H : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}
    {t b : ℕ} {r s : Bits}

def cut (P : Packet) (b : ℕ) := {P with d:=b}

theorem shorter (bound : b≤P.d) (ok : GoodAt P H r) :
    GoodAt (cut P b) H r := by
  change testTrialBits P.D.toTM P.cfg b P.w P.state H r=true
  unfold GoodAt at ok
  unfold testTrialBits at ok ⊢
  cases dec : decodeTrialBits (k:=2) P.w P.state r with
  | none => rfl
  | some z =>
    rw [dec] at ok
    cases z with
    | initial => exact ok
    | closure u m a v =>
      by_cases small : u<b
      · have big := small.trans_le bound
        simpa only [testTrial,small,big,true_and] using ok
      simp only [testTrial,small,false_and,ite_false]
    | forbid u m a v =>
      by_cases small : u≤b
      · have big := small.trans bound
        simpa only [testTrial,small,big,true_and] using ok
      simp only [testTrial,small,false_and,ite_false]

structure Miss (P : Packet) (H : BoolInv 2 P.D.toTM.Q) (s : Bits) (b : ℕ) : Prop where
  label : Slice.Decoded P b s
  rejects : ¬GoodAt P H s
  others : ∀ z, z≠s → GoodAt P H z

theorem Miss.at_time (one : Miss P H s b) :
    ∀ m a v, decodeTrialBits (k:=2) P.w P.state s=some (.closure b m a v) →
      Staged.active P b m a v ∧ NativeJoin.prior H b m a v=true ∧
      H (b+1) (Staged.after P m v) a (Staged.contents P m a v)=false := by
  intro m a v dec
  have bad := one.rejects
  rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,Stop.transition] at bad
  push Not at bad
  exact ⟨bad.1,bad.2.1,Bool.eq_false_iff.mpr bad.2.2⟩

theorem Miss.time (one : Miss P H s b) : b<P.d := by
  obtain ⟨m,a,v,d⟩ := one.label
  exact (one.at_time _ _ _ d).1.1

theorem Miss.earlier (one : Miss P H s b) : closed (cut P b) H := by
  intro z _
  by_cases eq : z=s
  · subst z
    obtain ⟨m,a,v,dec⟩ := one.label
    change testTrialBits P.D.toTM P.cfg b P.w P.state H s=true
    rw [testTrialBits_valid _ _ _ _ _ _ _ _ dec]
    simp only [testTrial,lt_self_iff_false,false_and,ite_false]
  exact shorter one.time.le (one.others z eq)

theorem Miss.history (one : Miss P H s b) (codec : Stop.Codec P)
    (room : ∃ n, metaAtMost n (viewMeta P.cfg) ∧ n+P.d<2^P.w)
    {z : Cfg 1 P.D.toTM.Q} (path : P.D.toTM.reachesIn t P.cfg z)
    (time : t≤b) (go : z.state≠P.D.toTM.qhalt) (a : Addr)
    (inj : Function.Injective a) (fit : ∀ i, addressAtMost (2^P.w-1) (a i)) :
    H t (viewMeta z) a (fun i => viewCell z (a i))=true := by
  obtain ⟨n,large,h⟩ := room
  have access : Stop.Codec (cut P b) := ⟨codec.fit,codec.round⟩
  exact Reach.forced (P:=cut P b) access
    ⟨n,large,(Nat.add_le_add_left one.time.le _).trans_lt h⟩
    one.earlier path time go a inj fit

theorem Miss.required (one : Miss P H s b) (codec : Stop.Codec P)
    (room : ∃ n, metaAtMost n (viewMeta P.cfg) ∧ n+P.d<2^P.w)
    {z y : Cfg 1 P.D.toTM.Q} (path : P.D.toTM.reachesIn t P.cfg z)
    (step : P.D.toTM.step z=some y)
    (dec : Slice.At P t z y r) (time : t≤b) :
    NativeJoin.prior H t (viewMeta z) (Slice.heads (viewMeta y)) (Slice.fields z y)=true := by
  obtain ⟨loc,head⟩ := Early.oldFits (P:=P) dec
  have fits (u : Fin 2 ⊕ Bool) :
      addressAtMost (2^P.w-1) (extendAddr (viewMeta z) (Slice.heads (viewMeta y)) u) := by
    rcases u with v|(_|_)
    · exact loc.2.2.2.2 _
    · exact head.2.2.2.2 0
    exact head.2.2.2.2 1
  apply (testAllKeep_iff _).mpr
  intro f _
  dsimp only
  split
  · rename_i test
    exact one.history codec room path time (P.D.toTM.state_ne_qhalt_of_step step)
      _ ((distinctB_correct _).mp test) (fun _ => fits _)
  rfl

theorem Miss.strict (one : Miss P (inv P C) s b) (codec : Stop.Codec P)
    (room : ∃ n, metaAtMost n (viewMeta P.cfg) ∧ n+P.d<2^P.w)
    {z y : Cfg 1 P.D.toTM.Q} (path : P.D.toTM.reachesIn t P.cfg z)
    (step : P.D.toTM.step z=some y) (dec : Slice.At P t z y r)
    (stopped : Block.Stops P C r) : b<t := by
  by_contra! order
  obtain ⟨u,m,a,v,d,no⟩ := stopped
  have eq := Option.some.inj (d.symm.trans dec)
  cases eq
  exact Bool.false_ne_true (no.symm.trans (one.required codec room path step dec order))

end
end CoastlineQ.Own.Cube.Chrono
#print axioms CoastlineQ.Own.Cube.Chrono.Miss.history
#print axioms CoastlineQ.Own.Cube.Chrono.Miss.strict
