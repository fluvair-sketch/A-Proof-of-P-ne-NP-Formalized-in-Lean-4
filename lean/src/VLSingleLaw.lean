import VLSingleCode
import VLLocalLimit

/-!
The calibration at a leaf uses at most three direct verifier evaluations.
At every other prefix the entire test is one quadratic equality
on three reported integers. No candidate decoder or unsatisfiability
test occurs in this equality.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open Complexity PNP PNP.TriangleSimulation BarrierRoundTrip
open LivePairs (Query yes view)
open Local (height boundary)
open Inventory (domain member)
variable {u : Query} {L : ℕ} {f : Query → ℕ}

def bit (u : Query) : ℕ := if yes u then 1 else 0
def leaf (u : Query) : ℕ := if boundary u then 1 else 0
def left (f : Query → ℕ) (u : Query) :=
  f u + if height u=0 then 0 else f (Local.next u false)*f (Local.next u true)
def right (f : Query → ℕ) (u : Query) :=
  if height u=0 then leaf u else f (Local.next u false)+f (Local.next u true)
def law (f : Query → ℕ) (u : Query) := left f u=right f u

theorem actual (u : Query) : law bit u := by
  by_cases z : height u=0
  · simp only [law,left,right,ite_eq_left z,add_zero,leaf,bit,Local.last z]
  · have p := Nat.pos_of_ne_zero z
    have eq : yes u ↔ yes (Local.next u false) ∨ yes (Local.next u true) :=
      ⟨Local.split p,fun h => h.elim (Local.parent _) (Local.parent _)⟩
    simp only [law,left,right,ite_eq_right z,bit,eq]
    by_cases a : yes (Local.next u false) <;> by_cases b : yes (Local.next u true) <;> simp [a,b]

theorem close (ok : law f u) (children : 0<height u →
    ∀ b, f (Local.next u b)=bit (Local.next u b)) : f u=bit u := by
  have correct := actual u
  unfold law left right at ok correct
  by_cases z : height u=0
  · simp only [ite_eq_left z,add_zero] at ok correct
    exact ok.trans correct.symm
  · have p := Nat.pos_of_ne_zero z
    simp only [ite_eq_right z,children p] at ok correct
    omega

theorem on_box : (∀ u∈domain L, law f u) ↔ (∀ u∈domain L, f u=bit u) := by
  constructor
  · intro pass
    suffices ∀ n : ℕ, ∀ u∈domain L, height u<n → f u=bit u from
      fun u a => this (height u+1) u a (Nat.lt_succ_self _)
    intro n
    induction n with
    | zero => intro u a h;omega
    | succ n ih =>
      intro u a h
      apply close (pass u a)
      intro p b
      exact ih _ (Local.inside a p b) (by have := Local.down p b;omega)
  · intro all u a
    have e := actual u
    by_cases z : height u=0
    · simpa only [law,left,right,all _ a,ite_eq_left z] using e
    · have p := Nat.pos_of_ne_zero z
      simpa only [law,left,right,all _ a,ite_eq_right z,
        all _ (Local.inside a p false),all _ (Local.inside a p true)] using e

theorem everywhere : (∀ u, law f u) ↔ ∀ u, f u=bit u := by
  constructor
  · intro pass u
    let l := u.1.length+u.2.length
    exact (on_box (L:=l)).mp (fun v _ => pass v) u (member.mpr (by unfold l;omega))
  · intro h u
    rw [funext h]
    exact actual u

def read (c : Probe) (u : Query) := c.answer (pair u.1 u.2)
def conflict (c : Probe) := ∃ u v, yes u ∧ ¬yes v ∧ read c u=read c v
def fails (c : Probe) := ∃ u, ¬law (read c) u

theorem collapse (eq : P=NP) :
    ∃ M D : ℕ, 0<M ∧ 0<D ∧ ∀ m≥M, ∃ t : BinaryTable m, ∀ d≥D, ∀ u,
      read (Probe.mk d m t) u=bit u := by
  have fast : PrefixLanguage.language ∈ P := by rw [eq];exact PrefixLanguage.mem_NP
  obtain ⟨m,d,p,q,g⟩ := compile fast
  refine ⟨m,d,p,q,fun a l => ?_⟩
  obtain ⟨t,ok⟩ := g a l
  refine ⟨t,fun b e u => ?_⟩
  have h : pair u.1 u.2∈PrefixLanguage.language ↔ yes u := mem_pairLang_pair _ _ _
  simp only [read,ok b e,digit,decide_eq_true_eq,h,bit]

theorem some_conflict (h : ArithmeticTransfer.SourceTransfer) (c : Probe) (d : 0<c.degree) :
    conflict c := by
  let k := max c.degree c.size
  have p : 0<c.size := Nat.lt_of_le_of_lt (Nat.zero_le _) (c.table.seed 0).isLt
  have mem : c∈inventory k := mem_inventory.mpr
    ⟨⟨d,Nat.le_max_left _ _⟩,p,Nat.le_max_right _ _⟩
  obtain ⟨pick,g⟩ := signature_component mem
  obtain ⟨⟨u,v⟩,⟨a,b⟩,e⟩ := LivePairs.levels.mp h k
  exact ⟨u,v,a,b,(g (pair u.1 u.2)).symm.trans
    ((congrArg pick e).trans (g (pair v.1 v.2)))⟩

theorem conflict.failure {c : Probe} (h : conflict c) : fails c := by
  by_contra no
  have ok : ∀ u, law (read c) u := by simpa only [fails,not_exists,not_not] using no
  obtain ⟨u,v,a,b,e⟩ := h
  rw [everywhere.mp ok,everywhere.mp ok,bit,bit,ite_eq_left a,ite_eq_right b] at e
  contradiction

theorem scalar :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ c : Probe, 0<c.degree → conflict c) ∧
    (P≠NP ↔ ∀ c : Probe, 0<c.degree → fails c) ∧
    (P≠NP ↔ ∀ B, ∃ m≥B, 0<m ∧ ∀ t : BinaryTable m, fails ⟨m,m,t⟩) := by
  have h : P≠NP ↔ ArithmeticTransfer.SourceTransfer :=
    Positive.Lap.r1_strength.symm
  have finish : (∀ B, ∃ m≥B, 0<m ∧ ∀ t : BinaryTable m, fails ⟨m,m,t⟩) → P≠NP := by
    intro all eq
    obtain ⟨M,D,_,_,g⟩ := collapse eq
    obtain ⟨m,b,_,bad⟩ := all (max M D)
    obtain ⟨t,p⟩ := g m ((Nat.le_max_left _ _).trans b)
    obtain ⟨u,a⟩ := bad t
    exact a (everywhere.mpr (p m ((Nat.le_max_right _ _).trans b)) u)
  have ramp : (∀ c : Probe, 0<c.degree → fails c) →
      ∀ B, ∃ m≥B, 0<m ∧ ∀ t : BinaryTable m, fails ⟨m,m,t⟩ :=
    fun all B => ⟨B+1,Nat.le_succ _,by omega,fun t => all _ (Nat.succ_pos B)⟩
  refine ⟨⟨some_conflict,fun g => h.mp (finish (ramp (fun c p => (g c p).failure)))⟩,
    ⟨fun s c p => (some_conflict (h.mp s) c p).failure,fun g => finish (ramp g)⟩,
    ⟨fun s => ramp fun c p => (some_conflict (h.mp s) c p).failure,finish⟩⟩

end
end VerifierLift.Single
