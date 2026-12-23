import TwinPeak
import TwinSided

/-! One uniform lift from a reliable program on the middle
exact-3 instance. The input is only (m,a). The two copies of a
positive ticket have distinct first payload bits. There is only
one fallback. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Shores (span payload)
open Thread (candidate Public Built)
open Register (Gate origin)
open TwistWord (positive)
open scoped Classical
noncomputable section
variable {g : W → W} {D : Gate} {m a b : W}

def copy (D : Gate) (m a : W) (i : Bool) :=
  restoreTicket m a ∈ positive (centre m) D ∧ promote m i (restoreTicket m a)=a
def joint (D : Gate) : Gate := fun m a =>
  decide ((a = origin (text m false) ∧ D (centre m) (origin (centre m))=true) ∨
    copy D m a false ∨ copy D m a true)

theorem size_fast : UnaryFn size :=
  (UnaryFn.length (quick false)).of_eq (fun m => length m false)
theorem centre_fp : centre∈FP := ThreeSAT.reduction_mem_FP
theorem room_fast : UnaryFn room :=
  (UnaryFn.length centre_fp).add (UnaryFn.const 1)
theorem extra_fast : UnaryFn extra :=
  (size_fast.add (UnaryFn.const 1)).sub (room_fast.add (UnaryFn.const 2))

theorem ticket_poly {m a : W → W} (fm : m∈FP) (fa : a∈FP) :
    (fun z => restoreTicket (m z) (a z))∈FP := by
  have x := mem_FP_comp fm centre_fp
  have w := take_mem_FP (drop_mem_FP (mem_FP_comp fa Shape.payload_fp) (UnaryFn.const 2))
    (room_fast.comp fm)
  have t := Carrier.address_fp x w
  exact t

theorem promote_poly {m a : W → W} (fm : m∈FP) (fa : a∈FP) (i : Bool) :
    (fun z => promote (m z) i (a z))∈FP := by
  have x := mem_FP_comp fm (quick false)
  have w := mem_FP_comp fa Shape.payload_fp
  have u := (FPPred.eq (UnaryFn.length w) (room_fast.comp fm)).ite_mem_FP
    (Cobham.appendFn_mem_FP w ((extra_fast.comp fm).replicate_mem_FP true)) w
  have t := Carrier.address_fp x (Cobham.appendFn_mem_FP (constFn_mem_FP [i,true]) u)
  exact t

theorem positive_iff (D : Gate) (x a : W) :
    a∈positive x D ↔ a≠origin x ∧ Sign.lift D x a=true := by
  rw [positive,mem_filter,Sign.lift,Sign.cut,Bool.and_eq_true_iff,decide_eq_true_iff]
  exact ⟨fun p => ⟨p.2.1,p.2.2.2,p.2.2.1⟩,fun p =>
    ⟨Thread.allowed.mpr p.2.2.1.1,p.1,p.2.2,p.2.1⟩⟩

theorem public_joint (h : Public D) : Public (joint D) := by
  have x := mem_FP_comp pairFst_mem_FP centre_fp
  have a := ticket_poly pairFst_mem_FP pairSnd_mem_FP
  have z := mem_FP_comp x (Shores.repeated_fp false)
  have new := mem_FP_comp (mem_FP_comp pairFst_mem_FP (quick false)) (Shores.repeated_fp false)
  have safe := h.comp (mem_FP_pair x z)
  have base := (Board.eq_fp pairSnd_mem_FP new).and safe
  have hi := (Sign.public_cut h).comp (mem_FP_pair x a)
  have test := (Board.eq_fp a z).not.and hi
  have branch (i) := test.and (Board.eq_fp (promote_poly pairFst_mem_FP a i) pairSnd_mem_FP)
  refine (base.or ((branch false).or (branch true))).of_iff fun t => ?_
  simp only [joint,copy,positive_iff,origin,decide_eq_true_iff,
    Function.comp_apply,pairFst_pair,pairSnd_pair,ne_eq]

theorem good (h : a∈positive (centre m) D) :
    ThreeSAT.Witness (centre m) (payload a) ∧
      a=Shape.encode (span (centre m)) (payload a) := by
  obtain ⟨_,n,u,_⟩ := mem_filter.mp h
  have v := u.2.resolve_left n
  rw [u.1.1] at v
  exact ⟨(u.1.2.resolve_left n).2,v⟩

theorem lifts (h : a∈positive (centre m) D) (i : Bool) :
    joint D m (promote m i a)=true := by
  have w := good h
  have e := recover w.2 (ThreeSAT.witness_length_le _ _ w.1) i
  have q : copy D m (promote m i a) i := by rw [copy,e];exact ⟨h,rfl⟩
  rw [joint,decide_eq_true_iff]
  right;cases i
  · exact .inl q
  exact .inr q

theorem lift_origin (i : Bool)
    (h : D (centre m) (origin (centre m))=true) :
    joint D m (origin (text m i))=true := by
  apply decide_eq_true
  left
  exact ⟨by rw [origin,origin,Shores.repeated,Shores.repeated,common_length _ i false],h⟩

theorem safe (b : ∀ x, Built x (g x)) (s : ∀ x, Plain.sound x (g x) (D x)) :
    Center.safe g paths (joint D) := by
  apply (Center.replies b).mpr
  rintro m z ⟨x,p,mx⟩
  obtain ⟨i,rfl⟩ : ∃ i,x=text m i := by
    rcases alternatives.mp p with l|r
    · exact ⟨false,l⟩
    exact ⟨true,r⟩
  by_cases yes : m∈SAT.language
  · obtain ⟨a,top,_⟩ := Thread.max_unique (centre m)
    have c := canonical top ((middle_sat m).mpr yes)
    have k := Ambiguity.culprit (b _) (s _) top c.1
    have e := (Thread.max_unique _).unique mx (maximum top yes i)
    rw [e];exact lifts k i
  have low := Thread.zero_case (mt (middle_sat m).mp yes)
  have high := Thread.zero_case (mt (same_answer m i).mp yes)
  have deg := Plain.says_no (b _) ((Thread.missing (b _) _).mpr low) _ (s _)
  have p := (Thread.max_unique _).unique mx high
  rw [p]
  exact lift_origin i deg

end
end KnotRoundTrip.Next.Twin
