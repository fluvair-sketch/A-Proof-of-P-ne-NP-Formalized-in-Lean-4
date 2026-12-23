import FWWeftOutside

/-! Conditional cofinal instance. The panel is fixed before any
    accurate book, even if the book is chosen after seeing the panel.
    The terminal archive, query programs and clock cuts are the old ones. -/
namespace FinalWeave.Weft
open Complexity Complexity.TM KnotRoundTrip.Next Coast.Native
open CoastlineQ.Own CoastlineQ.Own.Cube.OriginCut
open CoastlineQ.Own.Cube.Bundle (Record Process stride)
open _root_.CoastlineQ.Own.Cube.Observation (cover visible)
open Feedback.Native (defend)
open Pairs (Input)
open PNP.Replay (Slot Book Accurate)
open PNP.Weaving (Supply)
open PNP.ArithmeticTransfer (Joint)
open Paid (Vec signal)
open QuantDirection (target)
open scoped Classical
noncomputable section
variable {p z : Bits} {n E K : ℕ} {m : Cube.Machines} {s : Supply}
    {P : Pairs p n} {T V : Finset Bits} {S U : Finset (Slot E)}

open CoastlineQ.Own.Cube.Bundle (Trail)
open _root_.Weave.OddCube (Corner)
variable {u l h b : ℕ} {q : Process m} {B : Port.Board (3*u)} {R : Bits → Bits}
    {M : TM b} {W : ℕ → ℕ}

/-- The price of an arbitrary prescribed physical replay can be tested.
    At half opening, the original optimal projection has a sharper test. -/
def claim (a : Panel s m P z (3*u)) (C : Query.Boundary P M)
    (K : ℕ) (V T : Finset Bits) (f : Slot (3*u) → Input n) (R : Bits → Bits)
    (i : Slot (3*u)) (U : Finset (Slot (3*u))) :=
  (∀ (D : Finset (Slot (3*u))) (w : Joint s u), w.run=Press.replay s P z f D false →
    ∀ k, 4*(3*u)≤k → w.precise k → w.charge k≤k*2^(3*u) →
      ∃ x y : Vec (3*u), MergeLimit.half x ∧ MergeLimit.half y ∧
        collision w.toBook x y ∧ target {i} U x≠target {i} U y ∧
        ∃ l∈U, x l≠y l ∧ tested a C K V T f R w.toBook D x y l) ∧
  (∃ w : Joint s u, w.run=Press.replay s P z f U false ∧ StopCross.meets w U ∧
    withProbe a w.toBook i U ∧
    ∃ x y : Vec (3*u), MergeLimit.half x ∧ MergeLimit.half y ∧
      collision w.toBook x y ∧ StopParity.part U x=StopParity.part U y ∧
      x i≠y i ∧ probeBit a i x≠probeBit a i y ∧ tested a C K V T f R w.toBook U x y i)

set_option maxHeartbeats 1200000 in
theorem join (a : Panel s m P z (3*u)) (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (core : Cube.Core p T) (agree : Agreement m p T V K P) (pos : 0<K)
    (src : Press.SourceTest R) (sat : z∈SAT.language)
    (f : Slot (3*u) → Input n) (inj : Function.Injective f)
    (run : M.ComputesInTime (Query.pick m.F) W) (C : Query.Boundary P M)
    (fixed : plentiful s m P z C.record ∨ ∀ x y, C.record (a.code x)=C.record (a.code y))
    (i : Slot (3*u)) (U : Finset (Slot (3*u))) (sub : ({i} : Finset _) ⊂ U)
    (half : U.card=2^(3*u)/2) (wide : 2≤3*u) : claim a C K V T f R i U := by
  have si := Finset.mem_singleton_self i
  have ui := sub.1 si
  obtain ⟨j,uj,sj⟩ := Finset.exists_of_ssubset sub
  have out : ∃ k, k∉U := by
    by_contra! all
    rw [Finset.eq_univ_of_forall all,Finset.card_univ,Fintype.card_fin] at half
    have p := Nat.two_pow_pos (3*u)
    omega
  obtain ⟨k,uk⟩ := out
  have pairTest := test a valid no core agree pos src sat f inj run C fixed
  constructor
  · intro D w same t bits ok cost
    obtain ⟨x,y,hx,hy,hit,ne,L,d,_,r,mem,neq⟩ :=
      adversary (w:=w.toBook) sub.1 si sj uj uk wide bits ok cost
    have inside : L ⊆ U := by
      simp only [Finset.mem_insert,Finset.mem_singleton] at d
      rcases d with rfl|rfl
      · exact sub.1
      exact Finset.Subset.refl _
    exact ⟨x,y,hx,hy,hit,ne,r,inside mem,neq,pairTest w.toBook D same neq⟩
  let r := Press.replay s P z f U false
  let w := Allocate.allocate s r Uᶜ
  have paid : StopCross.meets w U := StopCross.one_cut s r (by omega) U
  obtain ⟨ok,_,_,fee⟩ := paid.1 (4*(3*u))
  obtain ⟨x,y,hx,hy,hit,eq,di,dp⟩ := necessary a w.toBook ui uj
    (fun e => sj (Finset.mem_singleton.mpr e)) uk wide le_rfl ok fee.le paid.2.2
  exact ⟨w,rfl,paid,rescue a w.toBook i paid.2.2,x,y,hx,hy,hit,eq,di,dp,
    pairTest w.toBook U rfl di⟩

set_option maxHeartbeats 2800000 in
theorem actual (s : Supply) :
    ∃ (m : Cube.Machines) (q : Process m) (R : Bits → Bits)
      (K d b : ℕ) (M : TM b) (W : ℕ → ℕ),
      0<K ∧ R∈FP ∧ Press.SourceTest R ∧ M.ComputesInTime (Query.pick m.F) W ∧
      W =O (· ^ d) ∧
      ∀ L, ∃ (u l h n : ℕ) (B : Port.Board (3*u)) (r : Record q m.A l B)
        (T : Finset Bits) (e : Corner ↪ Slot (3*u)) (P : Pairs (Shore.page m.A l) n)
        (f : Slot (3*u) → Input n) (C : Query.Boundary P M),
        let p := Shore.page m.A l
        let z := R (Complexity.pair p (SourcePanel.lastCode q p h))
        L≤u ∧ 0<u ∧ p.length=m.J*2^u ∧ Function.Injective f ∧
        StopJoint.result s q l h B r P f e R ∧
        Agreement m p T (visible B e) K P ∧
        Trail.Final q.writer.fn q.reader.fn p (h-1+1) T ∧
        exchange P T q.writer.fn q.reader.fn (h-1) ∧
        (let past := (Trail.log q.writer.fn q.reader.fn p (h-1)).tests
         (WeftOutside.fork p past T ↔ ¬WeftOutside.common p past T) ∧
         (¬WeftOutside.fork p past T → ∃ r, WeftOutside.outside p T r ∧
           ∀ c, Feedback.Native.agrees p c past → ¬Feedback.Native.demand p c r)) ∧
        ∃ (a : Panel s m P z (3*u)) (t : ℕ),
          let U := Press.opened r t
          Press.opened r (r.clock r.last+1)={r.last} ∧ ({r.last} : Finset _) ⊂ U ∧
          U.card=2^(3*u)/2 ∧
          (plentiful s m P z C.record ∨ ∀ x y, C.record (a.code x)=C.record (a.code y)) ∧
          claim a C K (visible B e) T f R r.last U := by
  obtain ⟨A,legal⟩ := s.finite
  obtain ⟨R,fp,src,_,_,_,_,_,_,m,q,_,_,K,_,_,_,_,pos,_,stages⟩ := Press.price_point s
  obtain ⟨d,b,M,W,run,poly⟩ := (Query.same_machine m).1
  refine ⟨m,q,R,K,d,b,M,W,pos,fp,src,run,poly,fun L => ?_⟩
  obtain ⟨u,high,big,_,_,_,x,B,y,h,T,r,e,_,stage,_,P,f,_,agree,_,group,_⟩ :=
    stages (max L (max A.toFinset.card (400*K)))
  let p := Shore.page m.A x.val
  let c := SourcePanel.lastCode q p h
  let z := R (Complexity.pair p c)
  have N : p.length=m.J*2^u := by
    unfold p
    rw [←stage.stage.packet,stage.stage.data.size]
  have wide : 2^u≤p.length := N.symm ▸ Nat.le_mul_of_pos_left _ m.pos
  have rise : u≤p.length := Nat.lt_two_pow_self.le.trans wide
  have size : 2^(3*u)≤p.length^3 := by
    rw [Nat.mul_comm 3,pow_mul]
    exact Nat.pow_le_pow_left wide _
  have valid : p∈Shore.dom := PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own _ _
  have bad : p∉Shore.Q := Shore.no x.property
  have inj := group.1.matching.distinct
  have out := stage.stage.trail
  have late := stage.stage.entries.2
  rw [stage.stage.packet] at late
  have hi : h-1<h := by omega
  have final : Trail.Final q.writer.fn q.reader.fn p (h-1+1) T := by
    rw [Nat.sub_add_cancel (by omega : 1≤h)]
    exact out.final
  have optional := mt (out.phase _ hi).1.mp (by omega)
  have arch := earlier P final optional
  have fee : c.length≤p.length^3 := (out.final.rows (h-1) hi).2.1.2.1
  obtain ⟨freeze,turn⟩ := SourceStop.frozen_twist out.final valid P f e src inj
  have sat : z∈SAT.language := (Press.crossed_iff P _ f e inj).2.mp (turn c fee).2
  have paid := StopJoint.every_time s r (by omega) P f inj sat
  obtain ⟨C,_,_⟩ := agree.motion agree.algorithm.2 run
  obtain ⟨a,fixed⟩ := prepare s m out.final.core P agree.scale z pos (by omega : 400*K≤p.length) size
    legal (by omega : A.toFinset.card≤p.length) C.record
  obtain ⟨t,single,sub,half,_⟩ := StopJoint.first_and_half r (by omega) paid
  rw [single] at sub
  exact ⟨u,x.val,h,_,B,r,T,e,P,f,C,(max_le_iff.mp high).1,by omega,N,inj,
    ⟨stage.stage.packet,x.property,StopJoint.reject m.dec bad,bad,freeze,fee,
      (StopCross.no_iff P f e src valid inj).mp bad,(turn c fee).2,
      stage.latest,paid,StopJoint.at_clock s r x.property P f e stage.latest inj sat⟩,
    agree,final,arch,WeftOutside.terminal final optional,a,t,single,sub,half,fixed,
    join a valid bad out.final.core agree pos src sat f inj run C fixed r.last
      (Press.opened r t) sub half (by omega)⟩

end
end FinalWeave.Weft
#print axioms FinalWeave.Weft.join
#print axioms FinalWeave.Weft.actual
