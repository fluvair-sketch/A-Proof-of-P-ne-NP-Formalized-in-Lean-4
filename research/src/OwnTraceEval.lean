import OwnTraceEvalFields

/-! Exact membership on every representable native query of an own
packet. The first halting frame is valid; later requests cannot match
the timestamp of the frozen table. No certificate or qualification is
assumed, and the two observed addresses may coincide. -/
namespace CoastlineQ.Own.TraceEval
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (slotSlice)
open ControlLang (Bits snapshot desc total base)
open KnotRoundTrip.Next
open Coast.Native (Meta Addr Ink query NativeFits ActualTraceInv viewMeta viewCell)
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (pad : ℕ)
  {x : Bits} {s t : ℕ} {m : Meta (machine A).toTM.Q} {a : Addr} {v : Ink}

private theorem wide : (machine A).w < Shore.span A pad := by
  have bound := Coast.Native.room (machine A)
  rw [Shore.time_level,ControlLang.page,pair_length]
  unfold desc
  omega

private theorem fit (p : packetOf x = Shore.page A pad) {c : Cfg 1 (machine A).toTM.Q}
    (path : (machine A).toTM.reachesIn s (base A pad) c) (le : s≤x.length) :
    ControlLang.Fits (machine A) (room x) s c := by
  have i := (machine A).toTM.input_head_reachesIn_bound path
  have w := (machine A).toTM.work_head_reachesIn_bound path 0
  have o := (machine A).toTM.output_head_reachesIn_bound path
  change c.input.head ≤ (desc A).length+1+s at i
  change (c.work 0).head ≤ (total A pad).length+1+s at w
  change c.output.head ≤ (Shore.page A pad).length+1+s at o
  have size : (Shore.page A pad).length = 2*(desc A).length+2+(total A pad).length :=
    pair_length _ _
  have small : (machine A).w ≤ (desc A).length := Coast.Native.room _
  rw [room,p]
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem synchronize (p : packetOf x = Shore.page A pad) (n : ℕ) (cap : n≤x.length) :
    ∃ s≤n, ∃ c, (machine A).toTM.reachesIn s (base A pad) c ∧
      (s=n ∨ (machine A).toTM.halted c) ∧
      step^[n] (boot x) = pair x (snapshot (machine A) (room x) s c) := by
  have fst : pairFst (packetOf x) = desc A := by rw [p];exact pairFst_pair _ _
  have snd : pairSnd (packetOf x) = total A pad := by rw [p];exact pairSnd_pair _ _
  have wf : (machine A).WF := TM.descOfTM_wf _
  induction n with
  | zero =>
    refine ⟨0,le_rfl,_,.zero,.inl rfl,?_⟩
    have bound := (fit A pad p (c:=base A pad) (s:=0) .zero cap).wide
    change boot x = pair x (snapshot (machine A) (room x) 0 (base A pad))
    simp only [boot,fst,snd,ControlLang.start_exact A pad (room x) bound]
    exact congrArg (pair x) (List.take_of_length_le
      (ControlLang.snapshot_len (machine A) (room x) 0 (base A pad)).le)
  | succ n ih =>
    obtain ⟨u,le,c,path,atTime,rep⟩ := ih (by omega)
    have bounded := fit A pad p path (by omega)
    have tick : step^[n+1] (boot x) = pair x
        ((ControlLang.update (room x) (desc A) (total A pad)
          (snapshot (machine A) (room x) u c)).take (ControlLang.width (room x))) := by
      rw [Function.iterate_succ_apply',rep]
      simp only [step,pairFst_pair,pairSnd_pair,fst,snd]
    have test : ControlLang.stopped (room x) (desc A) (snapshot (machine A) (room x) u c) ↔
        (machine A).toTM.halted c := ControlLang.stopped_iff bounded wf
    by_cases halt : (machine A).toTM.halted c
    · refine ⟨u,by omega,c,path,.inr halt,?_⟩
      rw [ControlLang.update,ite_eq_left (test.mpr halt),
        List.take_of_length_le (ControlLang.snapshot_len _ _ _ _).le] at tick
      exact tick
    have eq := atTime.resolve_right halt
    subst u
    obtain ⟨d,move⟩ : ∃ d, (machine A).toTM.step c = some d := by
      rw [TM.step,ite_eq_right halt]
      exact ⟨_,rfl⟩
    have inp : c.input.cells=(Tape.init ((desc A ++ List.replicate pad false).map Γ.ofBool)).cells :=
      ControlLang.unchanged path
    have fresh : ControlLang.advance (room x) (desc A) (total A pad)
        (snapshot (machine A) (room x) n c) = snapshot (machine A) (room x) (n+1) d :=
      ControlLang.advance_exact bounded wf pad inp move
    rw [ControlLang.update,ite_eq_right (mt test.mp halt),fresh,
      List.take_of_length_le (ControlLang.snapshot_len _ _ _ _).le] at tick
    exact ⟨n+1,le_rfl,d,TM.reachesIn_snoc path move,.inl rfl,tick⟩

theorem on_input (p : packetOf x = Shore.page A pad)
    (input : request x = query (machine A) (Shore.span A pad) t m a v)
    (space : 2^(Shore.span A pad) ≤ x.length) (bounds : NativeFits (Shore.span A pad) t m a) :
    x∈L ↔ ActualTraceInv (machine A).toTM (rawCompilerCheckpoint A (Shore.suffix pad)) t m a v := by
  have w : short x = Shore.span A pad := by rw [short,p,Shore.time_level]
  have le := bounds.1.le.trans space
  have get : slotSlice (request x) 0 (Shore.span A pad) =
      Nat.toBits (Shore.span A pad) t := by
    rw [input]
    exact (queryHeader _ _ _ _ _ _).1
  have exactTime : clock x = t := by
    rw [clock,w,number,get,Nat.fromBits_toBits bounds.1,min_eq_left le]
  obtain ⟨u,l,c,path,atTime,rep⟩ := synchronize A pad p t le
  have output : run x = snapshot (machine A) (room x) u c := by
    rw [run,exactTime,rep,pairSnd_pair]
  have ample : 2^(Shore.span A pad) ≤ room x := by unfold room;omega
  change matchAt (short x) (room x) (request x) (run x) ↔ _
  rw [w,input,output,match_iff (wide A pad) bounds ample v (fit A pad p path (l.trans le))]
  constructor
  · rintro ⟨rfl,ctrl,letters⟩
    exact ⟨c,(Coast.Native.probeExact_iff _ _ _ _).mpr path,ctrl,letters⟩
  · rintro ⟨d,probe,ctrl,letters⟩
    have actual := (Coast.Native.probeExact_iff _ _ _ _).mp probe
    have same : t=u := by
      rcases atTime with eq|halt
      · exact eq.symm
      exact le_antisymm ((machine A).toTM.reachesIn_le_halt actual path halt) l
    subst u
    obtain rfl := TM.reachesIn_right_unique path actual
    exact ⟨rfl,ctrl,letters⟩

theorem query_iff (fit : NativeFits (Shore.span A pad) t m a) :
    pair (Shore.page A pad) (query (machine A) (Shore.span A pad) t m a v) ∈ R ↔
      ActualTraceInv (machine A).toTM (rawCompilerCheckpoint A (Shore.suffix pad)) t m a v := by
  let r := query (machine A) (Shore.span A pad) t m a v
  let y := pair (Shore.page A pad) r
  apply on_input A pad (x:=Expand.page 1 y) _ _ _ fit
  · rw [packetOf,Expand.left]
    exact pairFst_pair _ _
  · rw [request,Expand.left]
    exact pairSnd_pair _ _
  · rw [Expand.size,Nat.div_one]
    apply le_trans _ (Nat.le_add_left _ _)
    apply Nat.pow_le_pow_right (by decide)
    unfold y r
    rw [pair_length,Coast.Native.fixed,Coast.Native.width]
    omega

end
end CoastlineQ.Own.TraceEval
#print axioms CoastlineQ.Own.TraceEval.padded
#print axioms CoastlineQ.Own.TraceEval.synchronize
#print axioms CoastlineQ.Own.TraceEval.on_input
#print axioms CoastlineQ.Own.TraceEval.query_iff
