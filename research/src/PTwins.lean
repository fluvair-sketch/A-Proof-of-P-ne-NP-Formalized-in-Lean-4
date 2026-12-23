import PLanguage

/-! Equal-size genuine source controls. The positive source forces its
first variable twice, the negative source forces both values. In the
pinned output the hard slot is *not* a witness by itself on either
side. A single extra true bit is enough on the satisfiable side. -/
namespace KnotRoundTrip.Next.Panel
open Complexity Complexity.SAT PNP BarrierRoundTrip
open PNP.TriangleSimulation (Probe)
open Pinned (out instanceWord)
open Edge (W)
open scoped Classical
noncomputable section

def source (b : Bool) : CNF :=
  [Control.clause,VerifierLift.Public.force 0 b]
def z (b : Bool) := (source b).encode
def X (b : Bool) := instanceWord (z b)

theorem legal (b : Bool) : (source b).Is3CNF := by
  intro c h
  simp only [source,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> rfl

theorem parsed (b : Bool) : z b∈ThreeSAT.Syntax.language :=
  (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (legal b)
theorem code (b : Bool) : ThreeSAT.reduction (z b)=(source b).encode := by
  rw [ThreeSAT.reduction,z,CNF.decode?_encode]
  simp [source,Control.clause,VerifierLift.Public.force,CNF.to3Aux,Clause.to3CNF]
theorem pinned (b : Bool) : X b=(out (source b)).encode := Pinned.instance_eq (code b)

theorem sat (b : Bool) : z b∈SAT.language ↔ b=true := by
  have e : z b∈SAT.language ↔ ThreeSAT.reduction (z b)∈ThreeSAT.language :=
    ThreeSAT.mem_language_iff_reduction_mem _
  rw [e,code,ThreeSAT.encode_mem_language_iff,and_iff_right (legal b)]
  change (∃ w, CNF.eval w (source b)=true) ↔ _
  have r (w : W) : CNF.eval w (source b)=true ↔
      Assignment.get w 0=true ∧ Assignment.get w 0=b := by
    change CNF.eval w [VerifierLift.Public.force 0 true,VerifierLift.Public.force 0 b]=true ↔ _
    simp [CNF.eval_cons,VerifierLift.Public.force_iff]
  simp_rw [r]
  exact ⟨fun ⟨w,h,g⟩ => g.symm.trans h,fun h => ⟨[true],rfl,h.symm⟩⟩

set_option maxRecDepth 32768 in
set_option maxHeartbeats 1500000 in
theorem actual :
    (∀ b, CNF.eval hard (out (source b))=false) ∧
    CNF.eval (hard++[true]) (out (source true))=true ∧
    (out (source true)).encode.length=(out (source false)).encode.length := by
  decide +kernel

theorem no_self (b : Bool) : ¬ThreeSAT.Witness (X b) hard := by
  rw [pinned]
  rintro ⟨⟨φ,e,_,ok⟩,_⟩
  have q := CNF.encode_injective e
  subst φ
  exact Bool.false_ne_true ((actual.1 b).symm.trans ok)

theorem extra : ThreeSAT.Witness (X true) (hard++[true]) := by
  rw [pinned]
  refine ⟨⟨_,rfl,?_,actual.2.1⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (Pinned.shape _)⟩
  rw [Pinned.out_length]
  change 9≤_
  omega

theorem size : (z true).length=28 ∧ (z false).length=28 ∧ (X true).length=(X false).length :=
  ⟨rfl,rfl,by rw [pinned,pinned];exact actual.2.2⟩

theorem verifier :
    ∃ c, Honest c ∧ ∀ x a, c.answer (pair x a)=1 ↔ ThreeSAT.Witness x a := by
  obtain ⟨c,d,h⟩ := VerifierLift.Single.engine ThreeSAT.pairLang_witness_mem_P
  have e x a : c.answer (pair x a)=1 ↔ ThreeSAT.Witness x a := by rw [h];simp
  exact ⟨c,⟨d,fun z => (e _ _).mpr (controls z).1,fun z y =>
    (controls z).2.1.mp ⟨hard,(e _ _).mp y,List.prefix_rfl⟩⟩,e⟩

theorem twins :
    ∃ c, Honest c ∧ (∀ n b, Universal.Hide.Protected n c (tape (z b) hard) (tape (z b) Pinned.easy)) ∧
      (truth (z true)).toNat=0 ∧ (truth (z false)).toNat=1 ∧
      (∀ N, z true∈residual {c} N ∧ z false∉residual {c} N ∧ NPComplete (residual {c} N)) := by
  obtain ⟨c,q,h⟩ := verifier
  have miss (b) : ¬accepts c (z b) := mt (h _ _).mp (no_self b)
  refine ⟨c,q,fun n b => (raw _ q _ _).mpr (miss b),?_,?_,fun N => ?_⟩
  · rw [(controls _).2.2.2,ite_eq_left ((sat true).mpr rfl)];rfl
  · rw [(controls _).2.2.2,ite_eq_right (mt (sat false).mp Bool.false_ne_true)];rfl
  have ok : ∀ a∈({c}:Finset Probe), Honest a := by simpa using q
  have y : z true∈ThreeSAT.language := ThreeSAT.language_eq_cnfsat_inter_syntax.symm ▸
    (show z true∈CNFSAT.language ∩ ThreeSAT.Syntax.language from
      ⟨(sat true).mpr rfl,parsed true⟩)
  have t : z true∈residual {c} N := (calibrated ok N _).mpr
    ⟨y,by simpa [accept] using miss true⟩
  have n : z false∉residual {c} N := fun v => Bool.false_ne_true
    ((sat false).mp (ThreeSAT.language_subset_cnfsat ((calibrated ok N _).mp v).1))
  exact ⟨t,n,(status ok N).2.2.1.resolve_left (fun e => by rw [e] at t;exact t)⟩

end
end KnotRoundTrip.Next.Panel
