import FWThreeFresh
import OwnCubeClockLoss

/-! What is visible in a *particular* substitute code?  Test its actual
    membership bit at the missing successor and an explicit forbidden word.
    For two outputs, derive the entire truth table without any assumption
    of monotonicity or preservation on unrelated circuits. -/
namespace FinalWeave.Borrow
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Coast.Native
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own Quant
open CoastlineQ.Own.Cube (Fault)
open Cube.Pinned (GoodAt)
open ShoreGuard
open Backward (view see)
open scoped Classical
noncomputable section
variable {j l t : ℕ} {A : TM j} {C D : RawCircuit} {x y c : Bits} {P : Packet}

def required (P : Packet) (w : Bits) :=
  w.length=width P.w ∧ ∀ U, baseSafe P U → w∈U

theorem missing (real : Bare.RealAt A l t x) (one : Fault (Shore.page A l) C.encode x) :
    ∃ w, required (Select.packet A l) w ∧ Binary.observe C w=false := by
  let P := Select.packet A l
  have miss := Cube.Chrono.miss real one
  obtain ⟨z,y,path,step,dec⟩ := real
  let m := viewMeta z
  let a := Slice.heads (viewMeta y)
  let v := Slice.fields z y
  have lab : decodeTrialBits (k:=2) P.w P.state x=some (.closure t m a v) := dec
  obtain ⟨active,_,off⟩ := miss.at_time _ _ _ lab
  let w := query P.D P.w (t+1) (Staged.after P m v) a (Staged.contents P m a v)
  refine ⟨w,⟨KnotRoundTrip.Next.Coast.Native.fixed ..,?_⟩,off⟩
  intro U safe
  have live : x ∈ rows P := one.2.1.trans (Shore.packet_length A l)
  have all := (check_rows P U).mpr safe
  have prev : NativeJoin.prior (view P U) t m a v=true := by
    obtain ⟨loc,head⟩ := Early.oldFits (P:=P) dec
    have fits (u : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr m a u) := by
      rcases u with i|(_|_)
      · exact loc.2.2.2.2 _
      · exact head.2.2.2.2 0
      exact head.2.2.2.2 1
    apply (testAllKeep_iff _).mpr
    intro O _
    dsimp only
    split
    · rename_i distinct
      exact Reach.forced (P:=P) (A:=view P U) (Select.codec A l) (Select.space A l)
        (fun r h => all r h.1) path active.1.le (P.D.toTM.state_ne_qhalt_of_step step)
        _ ((distinctB_correct _).mp distinct) (fun _ => fits _)
    rfl
  exact safe.1 (Generated.step x t m a v live lab active prev)

/-- A single substitute cannot destroy all ban anchors. Use two different
    terminal time stamps, keeping the same meta, addresses and ink. -/
theorem opposite (real : Bare.RealAt A l t x) (one : Fault (Shore.page A l) C.encode x)
    (other : Fault (Shore.page A l) D.encode y) :
    let P := Select.packet A l
    ∃ w, w∈banned P ∧ Binary.observe C w=false ∧ Binary.observe D w=false := by
  intro P
  have miss := Cube.Chrono.miss real one
  let a : Addr := Tickets.two (.work 0) (.out 1)
  let m : Meta P.D.toTM.Q := ⟨P.D.toTM.qhalt,0,0,0⟩
  let v : Ink := fun _ => Γ.one
  have codec : Stop.Codec P := Select.codec A l
  have little : 1<2^P.w := Nat.one_lt_two_pow ((Nat.zero_le _).trans_lt codec.fit).ne'
  have bound : ∀ i, addressAtMost (2^P.w-1) (a i) := by
    intro i
    fin_cases i
    · exact Nat.zero_le _
    exact Nat.le_sub_one_of_lt little
  have pick : ∃ u ≤ P.d, ∃ r∈rows P, r≠y ∧
      decodeTrialBits (k:=2) P.w P.state r=some (.forbid u (Stop.project P.w m) a v) := by
    obtain ⟨r,mr,d0⟩ := Stop.spelling codec 0 m a v bound
    obtain ⟨s,ms,d1⟩ := Stop.spelling codec 1 m a v bound
    rw [Park.clip little] at d1
    rw [Park.clip (by omega : 0<2^P.w)] at d0
    by_cases eq : r=y
    · refine ⟨1,(show 0<P.d from (Nat.zero_le t).trans_lt miss.time),s,ms,?_,d1⟩
      intro same
      rw [eq,←same,d1] at d0
      cases Option.some.inj d0
    exact ⟨0,Nat.zero_le _,r,mr,eq,d0⟩
  obtain ⟨u,time,r,mem,ne,dec⟩ := pick
  have act : u≤P.d ∧ (Stop.project P.w m).state=P.D.toTM.qhalt ∧
      distinctB a=true ∧ dangerB a v=true :=
    ⟨time,rfl,(distinctB_correct _).mpr (by
      intro i k e;fin_cases i <;> fin_cases k <;> first | rfl | cases e),
      (dangerB_correct _ _).mpr ⟨1,rfl,rfl⟩⟩
  have read (G : RawCircuit) (ok : GoodAt P (inv P G) r) :
      Binary.observe G (query P.D P.w u (Stop.project P.w m) a v)=false := by
    rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,testTrial,ite_eq_left act,
      Bool.not_eq_true'] at ok
    exact ok
  have valid : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  refine ⟨_,⟨r,mem,u,_,a,v,dec,act,rfl⟩,read _ ?_,read _
    ((Cube.Block.worker A l D r).mp ((other.pass valid r).mpr ne))⟩
  apply Cube.Mix.only_closure miss
  rintro ⟨_,_,_,_,h⟩
  rw [dec] at h
  cases Option.some.inj h

theorem single_collision (real : Bare.RealAt A l t x) (one : Fault (Shore.page A l) C.encode x) :
    let P := Select.packet A l
    ∃ h b, required P h ∧ b∈banned P ∧ Binary.observe C h=false ∧
      Binary.observe C b=false ∧ ¬safe P {(h,b)} := by
  intro P
  obtain ⟨h,m,no⟩ := missing real one
  obtain ⟨b,ban,off,_⟩ := opposite real one one
  refine ⟨h,b,m,ban,no,off,?_⟩
  intro good
  obtain ⟨U,ok,same,avoid⟩ := feasible.mp good
  exact Set.disjoint_left.mp avoid ((same (h,b) (Finset.mem_singleton_self _)).mp
    (m.2 U ⟨ok,avoid⟩)) ban

private theorem common_start (real : Bare.RealAt A l t x) (one : Fault (Shore.page A l) C.encode x)
    (other : Fault (Shore.page A l) D.encode y) :
    let P := Select.packet A l
    ∃ w, required P w ∧ Binary.observe C w=true ∧ Binary.observe D w=true := by
  intro P
  have miss := Cube.Chrono.miss real one
  have codec : Stop.Codec P := Select.codec A l
  have little : 1<2^P.w := Nat.one_lt_two_pow ((Nat.zero_le _).trans_lt codec.fit).ne'
  obtain ⟨B,_,level,encode⟩ := Reach.capacity codec (Select.space A l)
  let a (i : ℕ) : Addr := Tickets.two (.work i) (.out 0)
  have bound (i : ℕ) (le : i≤1) : ∀ k, addressAtMost (B+P.d) (a i k) := by
    intro k
    fin_cases k
    · exact show i≤B+P.d by omega
    exact Nat.zero_le _
  obtain ⟨r,mr,d0⟩ := encode (.initial (a 0)) (bound 0 (by decide))
  obtain ⟨s,ms,d1⟩ := encode (.initial (a 1)) (bound 1 le_rfl)
  have pick : ∃ i, ∃ z∈rows P, z≠y ∧
      decodeTrialBits (k:=2) P.w P.state z=some (.initial (a i)) := by
    by_cases eq : r=y
    · refine ⟨1,s,ms,?_,d1⟩
      intro same
      rw [eq,←same,d1] at d0
      have bad := congrFun (Trial.initial.inj (Option.some.inj d0)) 0
      exact (by decide : Writable.work 1 ≠ Writable.work 0) bad
    exact ⟨0,r,mr,eq,d0⟩
  obtain ⟨i,z,m,ne,dec⟩ := pick
  have dist : distinctB (a i)=true := by
    rw [distinctB_correct]
    intro u k e
    fin_cases u <;> fin_cases k <;> first | rfl | cases e
  have read (G : RawCircuit) (ok : GoodAt P (inv P G) z) :
      Binary.observe G (query P.D P.w 0 (viewMeta P.cfg) (a i) (Staged.initial P (a i)))=true := by
    rw [GoodAt,testTrialBits_valid _ _ _ _ _ _ _ _ dec,testTrial,ite_eq_left dist] at ok
    exact ok
  have valid : Shore.page A l∈Shore.dom := NativeSafety.uniformCompactDomain_own A l
  refine ⟨_,⟨KnotRoundTrip.Next.Coast.Native.fixed ..,fun _ h =>
    h.1 (Generated.seed z _ m dec dist)⟩,read _ ?_,read _
    ((Cube.Block.worker A l D z).mp ((other.pass valid z).mpr ne))⟩
  apply Cube.Mix.only_closure miss
  rintro ⟨_,_,_,_,h⟩
  rw [dec] at h
  cases Option.some.inj h

abbrev Decoder := Bool → Bool → Bool
def output (C D : RawCircuit) (f : Decoder) : Set Bits :=
  {z | f (Binary.observe C z) (Binary.observe D z) = true}

/-- The new code need not fail a KEEP. A single failed check of any
    kind suffices. No size estimate or P-vs-NP premise is used. -/
theorem only_or (real : Bare.RealAt A l t x) (one : Fault (Shore.page A l) C.encode x)
    (other : Fault (Shore.page A l) D.encode y)
    {f : Decoder} (ok : baseSafe (Select.packet A l) (output C D f)) :
    f=Bool.or := by
  let P := Select.packet A l
  obtain ⟨a,init,ac,ad⟩ := common_start real one other
  obtain ⟨b,ban,bc,bd⟩ := opposite real one other
  obtain ⟨w,req,off⟩ := missing real one
  have yes : f true true=true := by
    simpa only [output,Set.mem_setOf_eq,ac,ad] using init.2 _ ok
  have no : f false false=false := by
    apply Bool.eq_false_iff.mpr
    intro bad
    exact Set.disjoint_left.mp ok.2 (show b∈output C D f by
      simp only [output,Set.mem_setOf_eq,bc,bd,bad]) ban
  have cross : f false true=true := by
    have forced := req.2 _ ok
    change f (Binary.observe C w) (Binary.observe D w)=true at forced
    rw [off] at forced
    cases v : Binary.observe D w <;> rw [v] at forced
    · exact (Bool.false_ne_true (no.symm.trans forced)).elim
    exact forced
  have reverse : f true false=true := by
    by_contra n
    have fail := Bool.eq_false_iff.mpr n
    have eq : f=fun _ b => b := by
      funext i k
      cases i <;> cases k <;> assumption
    have same : output C D f=Backward.allowed D := by rw [eq];rfl
    rw [same] at ok
    have all := (check_rows P _).mpr ok
    rw [Backward.encoded] at all
    exact ((other.2.2 y other.2.1).mpr rfl)
      ((Cube.Block.worker A l D y).mpr (all y (other.2.1.trans (Shore.packet_length A l))))
  funext i k
  cases i <;> cases k <;> assumption

end
end FinalWeave.Borrow
#print axioms FinalWeave.Borrow.missing
#print axioms FinalWeave.Borrow.opposite
#print axioms FinalWeave.Borrow.single_collision
#print axioms FinalWeave.Borrow.only_or
