import PKernel

/-! The raw topological change is testable in P on this family.
Correcting it by the original K15 value can produce a genuinely
NP-complete language. Every finite menu is fixed before the input. -/
namespace KnotRoundTrip.Next.Panel
open Complexity Complexity.SAT PNP BarrierRoundTrip
open PNP.TriangleSimulation (Probe)
open Edge (W)
open scoped Classical
noncomputable section

def accept (cs : Finset Probe) (z : W) := ∃ c∈cs, accepts c z
def visible (cs : Finset Probe) (N : ℕ → ℕ) : Language :=
  {z | ∀ c∈cs, Universal.Hide.Protected (N z.length) c (tape z hard) (tape z Pinned.easy)}
def slice (cs : Finset Probe) : Language :=
  {z | z∈ThreeSAT.Syntax.language ∧ accept cs z}
def residual (cs : Finset Probe) (N : ℕ → ℕ) : Language :=
  {z | z∈ThreeSAT.Syntax.language ∧ truth z=0 ∧ z∈visible cs N}

variable {cs : Finset Probe} (h : ∀ c∈cs, Honest c) (N : ℕ → ℕ)
include h
theorem publicRead : FPPred (accept cs) := by
  unfold accept
  induction cs using Finset.induction_on with
  | empty => exact (FPPred.const False).of_iff fun _ => by simp
  | insert i s _ ih =>
    have q := ih fun c m => h c (Finset.mem_insert_of_mem m)
    exact ((routine (h _ (Finset.mem_insert_self ..))).or q).of_iff fun _ => by simp

theorem read (z : W) : z∈visible cs N ↔ ¬accept cs z := by
  constructor
  · rintro t ⟨c,m,p⟩
    exact ((raw _ (h c m) _ _).mp (t _ m)) p
  intro p c m
  exact (raw c (h _ m) _ _).mpr fun q => p ⟨c,m,q⟩

theorem screen : visible cs N∈P :=
  FPPred.mem_P ((publicRead h).not.of_iff fun z => (read h N z).symm)

theorem good : Boundary.soundSlice (slice cs) := by
  have shape : FPPred (fun z => z∈ThreeSAT.Syntax.language) :=
    exists_decisionFn_of_mem_P ThreeSAT.Syntax.language_mem_P
  refine ⟨FPPred.mem_P (shape.and (publicRead h)),(Boundary.safe_iff _).mpr ?_⟩
  rintro z ⟨v,c,m,t⟩
  exact (ThreeSAT.language_eq_cnfsat_inter_syntax.symm ▸
    (show z ∈ CNFSAT.language ∩ ThreeSAT.Syntax.language from ⟨(h _ m).safe z t,v⟩) :
    z∈ThreeSAT.language)

theorem calibrated (z : W) : z∈residual cs N ↔ z∈ThreeSAT.language ∧ ¬accept cs z := by
  change z∈ThreeSAT.Syntax.language ∧ truth z=0 ∧ z∈visible cs N ↔ _
  rw [(controls z).2.2.2,read h N,ThreeSAT.language_eq_cnfsat_inter_syntax]
  change _ ↔ (z∈SAT.language ∧ z∈ThreeSAT.Syntax.language) ∧ ¬accept cs z
  by_cases k : z∈SAT.language <;> simp [k,and_assoc]

theorem same : residual cs N=Boundary.unresolved (slice cs) := by
  rw [Boundary.remainder (good h).2]
  ext z
  rw [calibrated h,Set.mem_sdiff]
  apply and_congr_right
  intro t
  rw [ThreeSAT.language_eq_cnfsat_inter_syntax] at t
  exact not_congr (and_iff_right t.2).symm

theorem status :
    visible cs N∈P ∧
    (residual cs N=∅ ↔ slice cs=ThreeSAT.language) ∧
    (residual cs N=∅ ∨ NPComplete (residual cs N)) ∧
    (residual cs N∈P ↔ P=NP) := by
  rw [same h N]
  exact ⟨screen h N,Boundary.dichotomy (good h)⟩

theorem deep (sep : P≠NP) (B : ℕ) : ∃ z∈residual cs N, B≤z.length := by
  have ok := good h
  have fast : FPPred (fun w => w∈slice cs) := exists_decisionFn_of_mem_P ok.1
  obtain ⟨x,q,t⟩ := Edge.missing 1 B sep _ fast (fun _ m => (Boundary.safe_iff _).mp ok.2 m)
  let z := Edge.instanceOf 1 B x
  have size : B≤z.length := (Edge.short 1 B q).1
  exact ⟨z,by rw [same h N,Boundary.remainder ok.2];exact ⟨(Edge.reduction 1 B x).mp q,t⟩,size⟩
omit h

theorem criterion (N : ℕ → ℕ) :
    (P≠NP ↔ ∀ s : Finset Probe, (∀ c∈s, Honest c) → ∀ B, ∃ z∈residual s N, B≤z.length) ∧
    (P=NP ↔ ∃ c, Honest c ∧ residual {c} N=∅) := by
  have eq : P=NP ↔ ∃ c, Honest c ∧ residual {c} N=∅ := by
    constructor
    · intro e
      obtain ⟨c,v,f⟩ := precise e
      refine ⟨c,v,Set.eq_empty_iff_forall_notMem.mpr fun z q => ?_⟩
      obtain ⟨yes,t⟩ := (calibrated (cs:={c}) (by simpa using v) N z).mp q
      exact t ⟨c,Finset.mem_singleton_self _,(f z).mpr (ThreeSAT.language_subset_cnfsat yes)⟩
    rintro ⟨c,v,q⟩
    have s := status (cs:={c}) (by simpa using v) N
    have ok := good (cs:={c}) (by simpa using v)
    rw [s.2.1.mp q] at ok
    exact ThreeSAT.NPHard_language.P_eq_NP_of_mem_P ok.1
  refine ⟨⟨fun sep s v B => deep v N sep B,?_⟩,eq⟩
  intro all e
  obtain ⟨c,v,q⟩ := eq.mp e
  obtain ⟨z,p,_⟩ := all {c} (by simpa using v) 0
  rw [q] at p
  exact p
end
end KnotRoundTrip.Next.Panel
