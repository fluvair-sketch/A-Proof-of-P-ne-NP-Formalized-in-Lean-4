import OwnCubeTraceExit
import OwnCubeShared
import OwnCubeQuarter

/-! The original supply is the hypothesis of this theorem. The
self machine, the two programs, the cataloguing predicate, the
actual page, and the retained core appear in that order. No
global algorithm is assumed to be a local combining rule. -/
namespace CoastlineQ.Own.Cube.Weave
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next Feedback.Native
open Saturation hiding W
open Bundle
open PNP.Weaving (Supply)
open Port
open FinalWeave.Cube
open scoped Classical
noncomputable section

variable {m : Machines} {q : Process m} {j E l n : ℕ} {A : TM j}
    {T : Finset W} {b : Board E} {G : W → W}

def Connection (s : Record q A l b) (T : Finset W) (n : ℕ) :=
  let p := Shore.page A l
  let P := Select.packet A l
  let M := Trail.answer q.writer.fn q.reader.fn p
  let r := Trail.failure q.writer.fn q.reader.fn p
  ∃ L U : RawCircuit,
    (∀ V, Core p V → ∃ x y, Head.Meeting A l V x y L U) ∧
    ∃ x y, Head.Meeting A l T x y L U ∧
      ∃ k<n, r k=x ∧ (∀ i, s.atRound i<k) ∧
        (∀ t<n, (Head.fact P (M t) ↔ t≠k) ∧
          (Drop.output (Drop.restrictTo p (M t) (T.erase x))=1 ↔ t=k) ∧
          Drop.output (Drop.restrictTo p (M t) T)=0xd93) ∧
        y≠b.row s.last ∧ demand p (M k) y ∧ demand p s.finalCode.encode y ∧
        (∀ d, Migrate.Same A l d → ¬demand (Shore.page A d) (M k) x ∧
          demand (Shore.page A d) s.finalCode.encode x) ∧
        ((Head.fact P s.finalCode.encode → Head.fact P (M k)) → agrees p (M k) T.toList)

set_option maxHeartbeats 850000 in
theorem connected (s : Record q A l b) (real : Shore.real A l)
    (large : 131072≤(Shore.page A l).length) (wide : 0<E)
    (out : Output m q (Shore.page A l) n T) : Connection s T n := by
  let p := Shore.page A l
  let P := Select.packet A l
  obtain ⟨L,U,all⟩ := Head.find real large
  obtain ⟨x,y,g⟩ := all T out.final.core
  have nz : y≠b.row s.last := by
    intro eq
    obtain ⟨_,_,d,_⟩ := g.edge
    rw [eq] at d
    obtain ⟨z,v,_,_,actual⟩ := s.step s.last
    have e := Option.some.inj (d.symm.trans actual)
    exact (s.positive wide).ne (Coast.Native.Trial.closure.inj e).1
  obtain ⟨k,hk,bound,hx,key⟩ := head_slot out g
  have first := (out.final.rows k hk).2.1
  rw [hx] at first
  have inside := (compulsory (s.correct s.last)).2 T out.final.core
  have other : Alone p T s.finalCode.encode (b.row s.last) :=
    ⟨inside,(s.correct s.last).1,fun v h => (s.correct s.last).2.2 v (out.final.core.typed _ h)⟩
  have xz : x≠b.row s.last := by
    have v : Shore.page A l ∈ Shore.dom :=
      PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own A l
    have notIn := init_outside v (Shore.no real) (Head.spelling g.head).1
    exact fun e => notIn (e.symm ▸ member.mpr (compulsory (s.correct s.last)))
  obtain ⟨left,right,a,d⟩ := Head.two_faces g xz nz first.face other.face
  refine ⟨L,U,all,x,y,g,k,hk,hx,fun i => (s.before i).trans_le bound,key,nz,left,right,
    ?_,Head.paste g.head g.left xz first.face other.face⟩
  intro i same
  rw [←Migrate.home_id A same g.head,←Migrate.home_id A same g.head,
    Head.answer_fact g.head,Head.answer_fact g.head]
  exact ⟨a,d⟩

structure Stage (s : Supply) (m : Machines) (q : Process m) (G : W → W) (K u : ℕ)
    (x : Qualified m.A) (b : Board (3*u)) (y : W) (n : ℕ) (T : Finset W)
    (record : Record q m.A x.val b) : Prop where
  data : Scale s m u x b y
  packet : b.page=Shore.page m.A x.val
  trail : Output m q (Shore.page m.A x.val) n T
  entries : 2^(3*u)+1≤(forcedSet b.page).card ∧ (forcedSet b.page).card<n
  early : Nonempty record.Early
  count : Fintype.card record.Early+1=2^(3*u)
  join : Connection record T n
  separate : ∀ ρ : Polynomial ℕ, Drop.Contract ρ → Record.JointFacts record T ρ
  cases : ∀ ρ : Polynomial ℕ, Drop.Contract ρ → Record.Alternatives record T ρ G
  reference : Context.Contrast m.A G x.val ∧ Crossing.ticket m.A G K (Shore.page m.A x.val)

set_option maxHeartbeats 1200000 in
theorem joint (s : Supply) :
    ∃ (m : Machines) (q : Process m) (G : W → W) (K N : ℕ),
      G∈FP ∧ FPPred (Context.screen G) ∧ 0<K ∧
      ∀ u≥N, ∃ (x : Qualified m.A) (b : Board (3*u)) (y : W) (n : ℕ)
        (T : Finset W) (record : Record q m.A x.val b), Stage s m q G K u x b y n T record := by
  obtain ⟨m,q,each⟩ := Bundle.joint s
  obtain ⟨G,fp,test,K,N,pos,reference⟩ := Context.fixed_machine (Source.supply ⟨s⟩) m.dec
  refine ⟨m,q,G,K,max (100*m.J) (max 131072 N),fp,test,pos,fun u big => ?_⟩
  obtain ⟨bound,h⟩ := max_le_iff.mp big
  obtain ⟨x,b,y,n,T,scale,out,low,high⟩ := each u bound
  have page : b.page=Shore.page m.A x.val := scale.data.actual.1
  rw [page] at out
  have le : u≤(Shore.page m.A x.val).length := by
    rw [←page,scale.size]
    exact Nat.lt_two_pow_self.le.trans (Nat.le_mul_of_pos_left _ m.pos)
  have large : 131072≤(Shore.page m.A x.val).length := (max_le_iff.mp h).1.trans le
  have wide : 0<3*u := by omega
  have ok : 4096≤(Shore.page m.A x.val).length := by omega
  obtain ⟨contrast,ticket,moves⟩ := reference x ((max_le_iff.mp h).2.trans le)
  obtain ⟨record⟩ := collect out scale.data.actual large
  refine ⟨x,b,y,n,T,record,⟨scale,page,out,⟨low,high⟩,record.early wide,record.early_count,
    connected record x.property large wide out,?_,?_,contrast,ticket⟩⟩
  · exact fun _ contract => record.consequences x.property ok out.final.core contract
  exact fun _ contract => record.options x.property ok out.final.core contract moves

end
end CoastlineQ.Own.Cube.Weave
#print axioms CoastlineQ.Own.Cube.Weave.connected
#print axioms CoastlineQ.Own.Cube.Weave.joint
