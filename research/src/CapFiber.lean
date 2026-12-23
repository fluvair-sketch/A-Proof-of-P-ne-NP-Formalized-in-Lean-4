import CapRoof

/-! A contraction of every nonempty real observation fiber,
not only of one chosen loop. Then a contraction of the entire
solution space on every positive input. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}
open Chambers.Geo (line between along pick round)
open Fold (display)
open Seam (travel)
variable {U V : Set ℕ} {A : Set Space} {φ : CNF}

open Fold (L)
theorem end_at (h : p∈cube (form d z)) :
    flood d z 0 p=roof d z (display z p) := by
  funext i
  have g := Fold.room z
  have eq := shown p d z 0
  by_cases l : i<N z
  · have e := congrFun eq i
    simp only [display,ite_eq_left l] at e
    rw [roof,ite_eq_left l,display,ite_eq_left l];exact e
  by_cases u : i=3+N z
  · subst i
    have e := congrFun eq (N z)
    simp only [display,lt_self_iff_false,ite_false,ite_true] at e
    simp [roof,display,e,show ¬3+N z<N z by omega]
  by_cases m : 5+N z ≤ i
  · by_cases k : i<L z
    · rw [final _ _ _ m k,roof,ite_eq_right l,ite_eq_right (by omega : i≠N z),
        ite_eq_right u,ite_eq_left (by omega : 4+N z ≤ i ∧ i<L z)]
    have f : flood d z 0 p∈cube (form d z) :=
      (fluid (A:=Set.univ) ⟨h,Set.mem_univ _⟩ 0).1
    rw [Chambers.Geo.finite_support f i (by rw [bound];omega),roof]
    split_ifs <;> first | rfl | omega
  have w : i∉tail z 0 := fun t => m t.1
  have o : i∈front z 5 := ⟨le_of_not_gt l,lt_of_not_ge m,u⟩
  rw [flood,Function.comp_apply,paint,ite_eq_right w,pin,paint,ite_eq_left o,
    roof,ite_eq_right l]
  by_cases e : i=N z
  · rw [ite_eq_left e]
  rw [ite_eq_right e,ite_eq_right u,draw,goal,ite_eq_right e]
  have c : (4+N z ≤ i ∧ i<L z) ↔ i=4+N z := by omega
  simp only [decide_eq_true_eq,c]

theorem total (d : Bool) (z : W) (A : Set Space) :
    travel (region d z A) Subtype.val
      (fun p : Sample d z A => roof d z (display z p.val)) :=
  (itinerary _ _ _).finish (fun p => end_at p.2.1)

def fiber (d : Bool) (z : W) (p : Space) := region d z {p}

theorem single (h : q∈box z) (d : Bool) : ContractibleSpace ↥(fiber d z q) := by
  let a : Sample d z {q} := ⟨roof d z q,raised h d,projected h _⟩
  refine Seam.contracts (a:=a) ((total d z {q}).finish ?_)
  intro p
  exact congrArg (roof d z) (show display z p.val=q from p.2.2)

theorem all_points (d : Bool) (z : W) :
    travel (cube (form d z)) Subtype.val
      (fun p : ↥(cube (form d z)) => roof d z (display z p.val)) := by
  have k : region d z Set.univ=cube (form d z) := by ext p;simp [region]
  let P (S : Set Space) := travel S Subtype.val
    (fun p : ↥S => roof d z (display z p.val))
  exact Eq.mp (congrArg P k) (total d z Set.univ)

theorem contract (c : clean z) (d : Bool) :
    ContractibleSpace ↥(cube (form d z)) := by
  obtain ⟨w,t⟩ := (ThreeSAT.mem_language_iff_witness _).mp ((truth d z).mpr c)
  have v := (Inside.Channel.truth (typed _ _) _).mp t
  have u : CNF.evalTotal (Assignment.get w) (form d z)=true := v.2
  have q := inside_box (Chambers.Geo.include_vertex (Chambers.full u))
  let x := display z (draw (Chambers.trim (width (form d z)) (Assignment.get w)))
  have b : x∈box z := q
  let a : ↥(cube (form d z)) := ⟨roof d z x,raised b _⟩
  apply Seam.contracts (a:=a)
  refine (all_points d z).trans ?_
  refine ⟨fun y => roof d z (line (display z y.2.val) x y.1),
    (roof_c _ _).comp (Flags.line_c ((Fold.c_display z).comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const continuous_fst),
    (fun t => raised (convex (inside_box t.2.2) b t.1) _),?_,?_⟩
  · intro p;exact congrArg (roof d z) (_root_.Path.source _)
  intro p;exact congrArg (roof d z) (_root_.Path.target _)
end
end KnotRoundTrip.Next.Overall.Cap
