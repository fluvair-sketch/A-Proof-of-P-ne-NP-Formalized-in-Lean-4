import FenceGate

/-! On the public experiments the geometric gap can grow beyond
every polynomial in the real resources of the decider. The two
displayed gates are both sound. One is exact, the other marks a
single additional genuine candidate exactly on the geometric event. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Finset
open scoped Classical
noncomputable section

open Spot.Free (board)
open Spot.Ordered (sample crown)
open Thread (candidate best ports Built Public allowed)
open Plain (price sound discarded)
open Shores (span)
open Register (Gate)
variable {g : W → W} {z x a : W} {d : Bool}

open Chambers.Geo (Space cube)
open Elevator.Middle (asks rawQuestion)
open Elevator.Horizontal (stopped)

theorem readback (L : Language) :
    Public (attach L) ↔ ({z | Flags.marked z ∧ z∈L} : Language)∈P := by
  constructor
  · intro h
    have p := h.comp (mem_FP_pair id_mem_FP (named 1))
    apply FPPred.mem_P
    refine (Flags.test_fp.and p).of_iff fun z => ?_
    simp only [pairFst_pair,pairSnd_pair,id_eq,attach,decide_eq_true_iff,Set.mem_ofPred_eq]
    exact and_congr_right fun t => by simp [t,(previous t false).2.2]
  intro p
  have e : attach L=attach {z | Flags.marked z ∧ z∈L} := by
    funext z a
    simp only [attach,Set.mem_ofPred_eq,decide_eq_decide]
    tauto
  rw [e];exact public_attached p

theorem pricing (b : Built (emit d z) x) :
    let X := emit d z
    let f := attach problem z
    sound X x (exactGate z) ∧ price X x (exactGate z)=1 ∧
    Register.exactSecond X x (exactGate z) ∧
    sound X x f ∧
    (∀ y, critical z y ↔ y=0 ∧ price X x f=3) ∧
    (z∈problem → discarded X x f={name z 1} ∧
      ThreeSAT.Witness X (sample z 1) ∧ candidate X (name z 1) ∧ ¬Register.exactSecond X x f) ∧
    (z∉problem → price X x f=1 ∧ Register.exactSecond X x f) := by
  obtain ⟨s,p⟩ := perfect b
  obtain ⟨t,k,r⟩ := one_more b problem
  have h : Flags.marked z ∧ z∈problem ↔ z∈problem :=
    and_iff_right_of_imp fun v => ((answer _).mp v).1
  simp only [h] at k r
  simp only
  refine ⟨s,p,(Register.characterization _ _ _).mpr ((Plain.tight b _).mp ⟨s,p⟩),
    t,fun y => ?_,fun v => ?_,fun v => ?_⟩
  · rw [localizes,r];by_cases q : z∈problem <;> simp [q]
  · rw [ite_eq_left v] at k r
    obtain ⟨u,a,_⟩ := previous ((answer _).mp v).1 d
    exact ⟨k,u,a,fun e => by
      have := ((Plain.tight b _).mpr ((Register.characterization _ _ _).mp e)).2
      omega⟩
  rw [ite_eq_right v] at r
  exact ⟨r,(Register.characterization _ _ _).mpr ((Plain.tight b _).mp ⟨t,r⟩)⟩

theorem complete :
    NPComplete Elevator.Middle.original ∧ Elevator.Middle.language∈P ∧
    (Elevator.Middle.compress∈FP ↔ P=NP) ∧
    (∀ d, emit d∈FP ∧ (∀ z, (print d z).Is3CNF) ∧
      ∀ q t, rawQuestion q t ↔ emit d (Elevator.Middle.compress (pair q t))∈ThreeSAT.language) ∧
    (fun p => Seam.rewriteWord (source (pairFst p)) (pairFst p) (pairSnd p))∈FP ∧
    (fun p => Seam.perm (source (pairFst p)) (pairFst p) (pairSnd p))∈FP ∧
    Public exactGate ∧ Public (attach problem) ∧ top∈FP ∧ solve∈FP ∧
    (∀ z a d, (emit d z∈ThreeSAT.language ↔ asks z) ∧ best (emit d z) (top z) ∧
      (solve (pair z a)=[] ↔ ¬Positive.yes (emit d z) a) ∧
      (Positive.yes (emit d z) a → Positive.exhaustive (emit d z) a (solve (pair z a)))) ∧
    ∀ (w : W), let z := board w
      (∀ b, Elevator.Middle.compress (Residue.blind b w)=z) ∧
      (∀ f : W → W, ¬∀ b, ThreeSAT.Witness (Elevator.Middle.oldForm b).encode
       (f (Elevator.Middle.compress (Residue.blind b w)))) ∧
      (∀ d, emit d z=Seam.text (source z) d z) ∧ Seam.sameData (source z) w := by
  obtain ⟨m,p,h,_⟩ := Elevator.Middle.independent_result
  exact ⟨m,p,h,fun d => ⟨compiler d,exact_three d,fun q t => original q t d⟩,
    word_fp pairFst_mem_FP pairSnd_mem_FP,perm_fp pairFst_mem_FP pairSnd_mem_FP,
    public_exact,public_attached fast,top_fp,fast_solve,fun z a d => ⟨decision d z,best_all d z,result z a d⟩,
    fun w => ⟨fun i => (Residue.independent i w).1,Elevator.Middle.cannot_restore _,
      fun d => entry d w,Seam.agreement _ _⟩⟩

theorem together {n : ℕ} {M : TM n} {T : ℕ → ℕ} {k : ℕ}
    (p : BigO T (·^k)) (q : M.DecidesInTime problem T) (b : ℕ)
    (c : ∀ x, Built x (g x)) :
    ∃ K, ∀ m≥K, ∃ u : Row m,
      let z := panel u u
      let X := emit false z
      critical z 0 ∧ (∀ y, critical z y → y=0) ∧
      price X (g X) (exactGate z)=1 ∧ Register.exactSecond X (g X) (exactGate z) ∧
      price X (g X) (attach problem z)=3 ∧ discarded X (g X) (attach problem z)={name z 1} ∧
      required M u ∧ ∃ t, stopped M z t ∧ 14*m^2<(Multiple.constant M+1)*areaAt M z t ∧
        (bill M z t)^b<excess z := by
  obtain ⟨_,f,_,r⟩ := joint
  obtain ⟨l,w⟩ := r n M T k p q b
  refine ⟨l,fun m h => ⟨f m,?_⟩⟩
  obtain ⟨e,v,j,⟨t,a⟩,s⟩ := w m h
  have u := (v 0).mpr rfl
  obtain ⟨_,i,d,_,y,o,_⟩ := pricing (d:=false) (z:=panel (f m) (f m)) (c _)
  exact ⟨u,fun _ => (v _).mp,i,d,((y 0).mp u).2,(o e).1,j,t,a,s t a⟩

end
end KnotRoundTrip.Next.Fence
