import SquarePanel

/-! The local square bound is sharp. On the positive side there
is a genuine 2-face with all four edges retained and no interior.
On the negative side the two whole complexes agree. -/
namespace KnotRoundTrip.Next.Square
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space corner cube unit draw)
open Spot (flat proj)
open Flags (co corner_of)
open NameSwap (panel)
open Thread (candidate best Built Public)
open Plain (price sound discarded)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {u v w z x y : W} {a b : TotalAssignment} {p q r : Space} {d : Bool} {i j : ℕ}

open Filling (projected refill absent differs)
def level (z : W) (a : TotalAssignment) (X Y : ℝ) := sheet z a X Y (1/2) 0
def rim (X Y : ℝ) := X=0 ∨ X=1 ∨ Y=0 ∨ Y=1
theorem flat_face (h : plant z a) {X Y : ℝ} (s : Flags.unit X) (t : Flags.unit Y) :
    level z a X Y∈shell z :=
  ⟨bounds s t (by norm_num [Flags.unit]) ⟨le_rfl,zero_le_one⟩,rfl,
    fun _ v => face_data h v⟩

theorem picture (h : plant z a) {X Y : ℝ} (s : Flags.unit X) (t : Flags.unit Y) :
    let p := level z a X Y
    p∈projected (form false z) 0 ∧ p∈refill (form true z) 0 ∧
    (p∈projected (form true z) 0 ↔ rim X Y) ∧
    (absent (form true z) 0 p ↔ ¬rim X Y) := by
  have u := flat_face h s t
  have k : border (level z a X Y) ↔ rim X Y := by
    change Y=0 ∨ Y=1 ∨ X=0 ∨ X=1 ↔ X=0 ∨ X=1 ∨ Y=0 ∨ Y=1
    tauto
  simp only [warm,cold,shadow,missing,u,k,Set.mem_ofPred_eq,true_and,and_self]

theorem activator (z : W) : differs (form true z) 0 ↔ Spot.on z := by
  refine ⟨fun ⟨_,t⟩ => live t,fun h => ?_⟩
  obtain ⟨a,p⟩ := seed h
  have q : Flags.unit (1/2:ℝ) := by norm_num [Flags.unit]
  exact ⟨_,(picture p q q).2.2.2.mpr (by unfold rim;norm_num)⟩

theorem saw (h : p∈cube (form d z)) (f : p 2≠0) : proj z p=0 ∧ Spot.on z := by
  have v := (actual _ _ _).mp (h.2 _ (corner_of p (fun _ => True)))
  have q := activation _ v.1 (by simp [co,f])
  refine ⟨?_,q.2⟩
  funext i
  by_cases e : i<Spot.n z
  · have b := congrFun q.1 i
    rw [Spot.visible _ _ _ e] at b
    rw [proj,ite_eq_left e]
    simpa [co,Chambers.zero] using b
  exact ite_eq_right e
theorem inactive (n : ¬Spot.on z) : cube (form true z)=cube (form false z) := by
  ext p
  have t (d : Bool) (u : p∈cube (form d z)) : p∈cube (form (!d) z) := by
    have s : p 2=0 := not_not.mp (fun v => n (saw u v).2)
    refine ⟨u.1,fun a c => ?_⟩
    have f := (actual _ _ _).mp (u.2 a c)
    exact (actual _ _ _).mpr ⟨f.1,f.2.1,fun t => (Bool.false_ne_true (((c 2).1 s).symm.trans t)).elim⟩
  exact ⟨t true,t false⟩

def along (p : Space) (i : ℕ) := p i≠0 ∧ p i≠1
def allEdges (φ : CNF) := ∀ p∈refill φ 0,
  (∀ i j, i≠0 → j≠0 → along p i → along p j → i=j) → p∈projected φ 0

theorem no_missing_edge (z : W) : allEdges (form true z) := by
  intro p h k
  by_contra t
  have n := ((missing z p).mp ⟨h,t⟩).2
  unfold border at n
  push Not at n
  exact (by decide : (1:ℕ)≠2) (k 1 2 (by decide) (by decide) ⟨n.1,n.2.1⟩ n.2.2)

def gap : Language := {z | differs (form true z) 0}
theorem gap_complete : gap=Calibration.event ∧ NPComplete gap := by
  have q : gap=Calibration.event := by
    ext z
    exact (activator z).trans (((Spot.identified _ _ _).trans (and_iff_right rfl)).symm)
  exact ⟨q,q.symm ▸ Calibration.hard⟩

theorem hard : (fun x => emit true (panel x))∈FP ∧ ∀ x,
    let z := panel x
    allEdges (form true z) ∧ ¬differs (form false z) 0 ∧
    ThreeSAT.Witness (emit true z) [] ∧ ThreeSAT.Witness (emit false z) [] ∧
    (x∈SAT.language ↔ emit true z∈Filling.language) ∧
    (x∉SAT.language → cube (form true z)=cube (form false z)) := by
  have f (d : Bool) (x : W) : ThreeSAT.Witness (emit d (panel x)) [] := by
    have t := (Spot.Ten.good (w:=x) (x:=Spot.text (panel x)) (.inr rfl)).1
    have k := (Inside.Channel.truth (Spot.typed _) _).mp t
    have r : CNF.evalTotal (Assignment.get []) (Spot.plain (panel x))=true := k.2
    rw [Spot.plain,Pinned.eval_append,Bool.and_eq_true] at r
    refine (Inside.Channel.truth (typed _ _) _).mpr ⟨Nat.zero_le _,?_⟩
    rw [←CNF.evalTotal_get_internal,logic]
    exact ⟨⟨fun _ _ => rfl,fun h => (Bool.false_ne_true h).elim⟩,r.2⟩
  have p := mem_FP_comp NameSwap.panel_fp (fast true)
  exact ⟨p,fun x =>
    ⟨no_missing_edge _,never _,f true x,f false x,
      ((Filling.encoded _ (typed true (panel x))).trans
        ((activator _).trans (Spot.panel_on _))).symm,
      fun n => inactive (mt (Spot.panel_on x).mp n)⟩⟩
end
end KnotRoundTrip.Next.Square
