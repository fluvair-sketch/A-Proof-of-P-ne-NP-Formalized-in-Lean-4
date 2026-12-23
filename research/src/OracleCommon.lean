import OracleTests

/-! A family specified before an oracle or an input is selected.
The program and the polynomial are fixed for a language. The full
sequence of configurations depends on the input but works at once
for the entire family of oracles. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section
open Elevator.Middle (compress)
open Spot.Ordered (obstruction)

def publicProgram (U : BooleanOracle) (L : Language) (f : W → W) :=
  f∈FP ∧ (∀ A, exposes U A → ∀ x, A (f x)=true ↔ x∈L) ∧
  ∃ n d, ∃ N : OracleTM n, ∃ T : ℕ → ℕ, BigO T (· ^ (d:ℕ)) ∧
    (∀ A, exposes U A → N.DecidesInTime A L T) ∧
    ∀ x : W, ∃ (u : List (OracleCfg n N.Q)) (y : OracleCfg n N.Q),
      u.length≤T x.length ∧ writes N u=[f x] ∧ N.halted y ∧
      y.output.cells 1=Γ.ofBool (decide (x∈L)) ∧
      ∀ A, exposes U A → Track N A (N.initCfg x) y u

variable {U : BooleanOracle} {L : Language} {f : W → W}

theorem global {U : BooleanOracle} (p : f∈FP)
    (r : ∀ A, exposes U A → ∀ x, A (f x)=true ↔ x∈L) :
    publicProgram U L f := by
  obtain ⟨_,k,M,T,h,v⟩ := p
  obtain ⟨d,_,t⟩ := PNP.ClockBridge.shifted_clock v
  have tb : PolyBound T := ((PolyBound.id.add (PolyBound.const 2)).pow d).mono t
  obtain ⟨i,b⟩ := (((PolyBound.const 3).mul tb).add (PolyBound.const 4)).bigO
  refine ⟨⟨_,k,M,T,h,v⟩,r,k,i,printer M,_,b,?_,?_⟩
  · intro A a
    have e : use A f=L := Set.ext (r A a)
    exact e ▸ decides M A h
  intro x
  obtain ⟨y,s,e,w,j,c⟩ := h x
  obtain ⟨u,z,le,read,hlt,out,agree⟩ := common_track w j c (decide (x∈L))
  exact ⟨u,z,le.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 3 e) 4),read,hlt,out,
    fun A a => agree A (Bool.eq_iff_iff.mpr ((r A a x).trans decide_eq_true_iff.symm))⟩

theorem availability (U : BooleanOracle) (h : L∈nondet (build U)) :
    ∃ f, publicProgram (build U) L f := by
  have c : L∈reducible (build U) := (positive U).2 ▸ h
  obtain ⟨f,w,t⟩ := c
  let g := fun x => false::f x
  have v : g∈FP := Cobham.appendFn_mem_FP (constFn_mem_FP [false]) w
  refine ⟨g,global v ?_⟩
  intro A a x
  change A (false::f x)=true ↔ _
  rw [a (f x)]
  exact t x

theorem exactly {A B : BooleanOracle} (u : exposes U A) (v : exposes U B)
    (p : publicProgram U L f) : sameTrace A B L f := by
  obtain ⟨_,_,n,d,N,T,t,r,s⟩ := p
  refine ⟨n,d,N,T,t,r _ u,r _ v,fun x => ?_⟩
  obtain ⟨a,b,g,h,k,l,m⟩ := s x
  exact ⟨a,b,g,h,k,l,m _ u,m _ v⟩

structure SameTask (C : BooleanOracle) (f g : W → W) : Prop where
  raw : publicProgram C PNP.PrefixLanguage.language f
  two : ∀ b, publicProgram C (branchSet b) (f ∘ turn b)
  board : ∀ A, exposes C A → generate A f=compress
  monitor : publicProgram C obstruction g
  copy : ∀ A B, exposes C A → exposes C B → BoardAgreement A B f g

theorem source (U : BooleanOracle) : ∃ f g, SameTask (build U) f g := by
  let C := build U
  obtain ⟨f,h⟩ := availability U (plain C PNP.PrefixLanguage.mem_NP)
  obtain ⟨g,m⟩ := availability U (plain C Spot.Ordered.complete_problem.2.1.1)
  have q (b) : publicProgram C (branchSet b) (f ∘ turn b) :=
    global (mem_FP_comp (turn_fp b) h.1) (fun A a x => (h.2.1 A a _).trans (key _ _))
  have p (A) (t : exposes C A) : generate A f=compress := mask_exact (h.2.1 _ t)
  refine ⟨f,g,h,q,p,m,fun A B a b => ?_⟩
  have x (z) := m.2.1 _ a z
  have y (z) := m.2.1 _ b z
  exact ⟨h.1,m.1,⟨p _ a,p _ b⟩,fun d => ⟨(q d).1,exactly a b (q d)⟩,
    fun z => ⟨Bool.eq_iff_iff.mpr ((x z).trans (y z).symm),x z⟩,exactly a b m,exactly a b h⟩

end
end KnotRoundTrip.Next.OracleControl
