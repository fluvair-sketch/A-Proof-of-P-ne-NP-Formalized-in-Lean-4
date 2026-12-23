import TwinTop

/-! The gap above the shared minimum on a family of always-positive
middle formulas. A right cost of 3 is automatic. Forcing a right cost
of 7 in this family has the exact strength of the original separation. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Thread (best candidate Built Public)
open Stars (W)
open Register (Gate)
open scoped Classical
noncomputable section
variable {g : W → W} {D : Gate} {m z a h : W}

def fails (D : Gate) (z : W) := ∀ i, D (Guard.word z) (ticket (Guard.word z) i)=true
theorem fast (p : Public D) : FPPred (fails D) := by
  have t (i) : FPPred (fun z => D (Guard.word z) (ticket (Guard.word z) i)=true) :=
    (p.comp (mem_FP_pair Guard.word_fp (mem_FP_comp Guard.word_fp (ticket_fp i)))).of_iff
      (fun z => by simp)
  exact ((t false).and (t true)).of_iff fun z => by simp [fails]

theorem compelled (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (no : z∉SAT.language) : fails D z := by
  intro i
  exact (Center.replies b).mp s _ _ ⟨_,arm _ i,(named z i).mpr no⟩

theorem difficult (b : ∀ x, Built x (g x)) (p : Public D) (s : Center.safe g paths D)
    (sep : P≠NP) (B : ℕ) :
    ∃ z∈SAT.language, B≤z.length ∧ fails D z := by
  have t : FPPred (fun w => w∈ThreeSAT.Syntax.language) :=
    exists_decisionFn_of_mem_P ThreeSAT.Syntax.language_mem_P
  have safe (w) (h : w∈ThreeSAT.Syntax.language ∧ ¬fails D w) : w∈ThreeSAT.language := by
    rw [ThreeSAT.language_eq_cnfsat_inter_syntax]
    exact ⟨Classical.byContradiction (fun a => h.2 (compelled b s a)),h.1⟩
  obtain ⟨w,y,h⟩ := Edge.missing 1 B sep _ (t.and (fast p).not) safe
  have yes := (Edge.reduction 1 B w).mp y
  rw [ThreeSAT.language_eq_cnfsat_inter_syntax] at yes
  exact ⟨_,yes.1,(Edge.short 1 B y).1,Classical.byContradiction fun k => h ⟨yes.2,k⟩⟩

theorem always (z : W) : Guard.word z∈SAT.language := ⟨_,(Guard.empty z).1.choose_spec.1,
    [],(Guard.empty z).1.choose_spec.2.2⟩

theorem four (blank : ThreeSAT.Witness m []) (v : Guard.first m)
    (l : best (text m false) a) (r : best (text m true) h) :
    ticket m false<a ∧ a<ticket m true ∧
    ticket m true<h := by
  have u := Guard.lower (fixed _) l.1
  have q := Guard.higher (carry blank true true id) rfl
  have eq : Guard.start (text m false)=Guard.start (text m true) := by
    rw [Guard.start,Guard.start,common_length _ false true]
  rw [←ticket_at _ _ true] at q
  exact ⟨above blank v false l,u.trans_lt (eq.trans_lt q),above blank v true r⟩

theorem large_at (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (blank : ThreeSAT.Witness m []) (yes : Guard.first m) (d : ∀ i, D m (ticket m i)=true) :
    3≤Center.observed g D m (text m false) ∧
    7≤Center.observed g D m (text m true) ∧
    (∀ i, 7≤Center.cost g D m (text m i)) := by
  let A := Center.atCenter D m
  obtain ⟨a,l,_⟩ := Thread.max_unique (text m false)
  obtain ⟨h,r,_⟩ := Thread.max_unique (text m true)
  obtain ⟨f,g',t⟩ := four blank yes l r
  have paidL : D m a=true := (Center.replies b).mp s _ _ ⟨_,arm m false,l⟩
  have paidR : D m h=true := (Center.replies b).mp s _ _ ⟨_,arm m true,r⟩
  have hit : ticket m false<a := f
  have mid : a<ticket m true := g'
  have end' : ticket m true<h := t
  have c (i) : Reverse.selected A (text m true) (ticket m i) :=
    ⟨d i,(present blank i true (fun _ => rfl)).1⟩
  have c' : Reverse.selected A (text m false) (ticket m false) :=
    ⟨d false,(present blank false false id).1⟩
  let U : Finset W := {ticket m false,a,ticket m true,h}
  have mass : U.card=4 := by
    simp [U,hit.ne,mid.ne,end'.ne,(hit.trans mid).ne,(mid.trans end').ne,
      ((hit.trans mid).trans end').ne]
  have sub : U ⊆ Reverse.firstSet A (text m true) := by
    intro v mem
    apply Reverse.first_mem.mpr
    simp only [U,mem_insert,mem_singleton] at mem
    rcases mem with rfl|rfl|rfl|rfl
    · exact c false
    · exact ⟨paidL,candidates l.1⟩
    · exact c true
    exact ⟨paidR,r.1⟩
  have amt := card_le_card sub
  rw [mass] at amt
  have left := (Reverse.two_addresses (D:=A) (b _) (s _ _ (arm m false))).mpr
    ⟨_,a,c',⟨paidL,l.1⟩,hit⟩
  have right : 7≤Center.observed g D m (text m true) := by
    have cost := (Center.charge b s (arm m true)).2
    change 4≤(Reverse.firstSet (Center.atCenter D m) (text m true)).card at amt
    omega
  have paid : 7≤Center.cost g D m (text m true) :=
    right.trans (Reverse.no_more (b _) A)
  refine ⟨left,right,fun i => ?_⟩
  have same : Thread.ports (text m i)=Thread.ports (text m true) := by
    unfold Thread.ports;rw [common_length _ i true]
  have e := (Center.charge b s (arm m i)).1
  have v := (Center.charge b s (arm m true)).1
  unfold Thread.marks at e v
  rw [same] at e
  change 7≤Center.cost g D m (text m i)
  omega

theorem large (b : ∀ x, Built x (g x)) (s : Center.safe g paths D)
    (yes : z∈SAT.language) (d : fails D z) :
    let m := Guard.word z
    3≤Center.observed g D m (text m false) ∧
    7≤Center.observed g D m (text m true) ∧
    (∀ i, 7≤Center.cost g D m (text m i)) :=
  large_at b s (Guard.empty z) ((Guard.depends z).mpr yes) d

end
end KnotRoundTrip.Next.Twin
