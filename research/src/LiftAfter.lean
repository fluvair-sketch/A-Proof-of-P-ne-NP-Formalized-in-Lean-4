import LiftReturnDecision

/-!
Observe the complete handoff, the original first-route prefix, or
the actual second-route prefix. All refer to one compiled formula.
The first leg remains unconditional. No equality between the original
input strings or between full machine configurations is imposed.
-/
namespace Elevator.Reverse
open Complexity LivePairs LiveFork FixedTests BarrierRoundTrip
open Ticket (entry group base)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

inductive Site | receipt | straight | reverse
  deriving DecidableEq
instance : Fintype Site :=
  ⟨{Site.receipt,Site.straight,Site.reverse},fun s => by cases s <;> decide⟩

def place (G : W → W) (q : Query) (a : Slot) : Site → Query
  | .receipt => (G q.1,Pinned.easy++port q a)
  | .straight => (pairFst (G q.1),Pinned.easy++port q a)
  | .reverse => (pairFst (G q.1),Stars.stem (port q a))

def reports (G : W → W) (k : ℕ) (z : W) (i : Slot × Site) :=
  view k (place G (pairFst z,pairSnd z) i.1 i.2)

def quiet (G : W → W) (k h : ℕ) (φ : SAT.CNF) (p : World → W) :=
  ∀ u∈group, ∀ v∈group, ∀ a s, Elevator.Context.past k h
    (place G (entry φ p u) a s) (place G (entry φ p v) a s)

def rightOnly (G : W → W) (k : ℕ) :=
  ∃ q r : Query, ∃ u v : World, Ticket.Names q u ∧ Ticket.Names r v ∧ u.2≠v.2 ∧
    signature k (first G q zero) = signature k (first G r zero)

theorem front_word (G : W → W) (q : Query) (a : Slot) :
    packed (place G q a .receipt)=first G q a := by
  simp only [first,Return.receipt,Plain.down,Plain.easy,pairFst_pair,pairSnd_pair,place,packed]

theorem report_at (G : W → W) (k : ℕ) (q : Query) (i : Slot × Site) :
    reports G k (packed q) i=view k (place G q i.1 i.2) := by
  rw [reports,packed,pairFst_pair,pairSnd_pair]

variable {G : W → W} (g : Compiler G)
include g

theorem port_views (a : Slot) (s : Site) :
    (fun z => packed (place G (pairFst z,pairSnd z) a s))∈FP := by
  have f := mem_FP_comp pairFst_mem_FP g.fp
  have formula := mem_FP_comp f pairFst_mem_FP
  have diag := Cobham.appendFn_mem_FP (constFn_mem_FP Pinned.easy) (port_fp a)
  cases s with
  | receipt => exact mem_FP_pair f diag
  | straight => exact mem_FP_pair formula diag
  | reverse => exact mem_FP_pair formula (Cobham.appendFn_mem_FP (constFn_mem_FP _) (port_fp a))

theorem read_before (k : ℕ) : Thread.Absorbed (reports G k) := by
  apply Thread.collect
  intro i
  exact FixedTests.modulus (port_views g i.1 i.2) k

theorem transfer_views (k h : ℕ) :
    ∃ l, ∀ N φ p, Ticket.Four l 0 N φ p → quiet G k h φ p := by
  obtain ⟨j,pass⟩ := Elevator.Context.past_level k h
  obtain ⟨l,read⟩ := read_before g j
  refine ⟨l,fun N φ p old u hu v hv a s => ?_⟩
  have e := congrArg Prod.fst (old.past u hu v hv [] (by decide))
  simp only [Elevator.Context.plus,List.append_nil] at e
  have r := congrFun (read (packed (entry φ p u)) (packed (entry φ p v)) e) (a,s)
  rw [report_at,report_at] at r
  exact pass _ _ r

theorem forced_after (ne : P≠NP) (k h N : ℕ) :
    ∃ φ p, Ticket.Four k h N φ p ∧ Ticket.Carries φ p ∧ quiet G k h φ p := by
  obtain ⟨l,e⟩ := transfer_views g k h
  obtain ⟨φ,p,c⟩ := Ticket.construct ne (max l k) h N
  have weaken (j d : ℕ) (lo : j≤max l k) (small : d≤h) : Ticket.Four j d N φ p := by
    refine ⟨c.three,c.long,c.names,c.shape,fun u hu v hv t sh => ?_⟩
    have eq := c.past u hu v hv t (le_trans sh small)
    exact Prod.ext (LivePairs.lower lo (congrArg Prod.fst eq))
      (funext fun b => LivePairs.lower lo (congrFun (congrArg Prod.snd eq) b))
  exact ⟨φ,p,weaken k h (le_max_right _ _) le_rfl,Ticket.carry c,
    e _ _ _ (weaken l 0 (le_max_left _ _) (Nat.zero_le _))⟩

omit g in
theorem after_at {k h : ℕ} {φ : SAT.CNF} {p : World → W} (q : quiet G k h φ p)
    {u v : World} (hu : u∈group) (hv : v∈group) (a : Slot) :
    signature k (first G (entry φ p u) a)=signature k (first G (entry φ p v) a) := by
  have eq := congrArg Prod.fst (q _ hu _ hv a .receipt [] (Nat.zero_le _))
  simp only [Elevator.Context.plus,List.append_nil] at eq
  rw [← front_word,← front_word]
  exact eq

/-- For necessity of separation we need only ONE post-handoff report
and ONE fixed address. No condition at all on the pre-handoff report. -/
theorem right_only_iff : (∀ k, rightOnly G k) ↔ P≠NP := by
  constructor
  · intro h eq
    obtain ⟨c,q,works⟩ := (one_port_iff g).mpr eq
    obtain ⟨k,read⟩ := absorb q
    obtain ⟨a,b,u,v,f,r,opposite,same⟩ := h k
    exact opposite ((works a u f).symm.trans ((read _ _ same).trans (works b v r)))
  · intro ne k
    obtain ⟨φ,p,c,_,q⟩ := forced_after g ne k 0 0
    have u : base∈group := Finset.mem_insert_self _ _
    have v : turn base∈group := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
    exact ⟨_,_,_,_,c.names _ u,c.names _ v,by decide,after_at q u v _⟩

end
end Elevator.Reverse
#print axioms Elevator.Reverse.transfer_views
#print axioms Elevator.Reverse.forced_after
#print axioms Elevator.Reverse.right_only_iff
