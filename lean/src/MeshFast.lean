import MeshPin

/-! A third fixed compiler that realizes any finite complex as its
WHOLE solution space up to homotopy. The input is exactly the old
P problem. Negative instances still exist. -/
namespace KnotRoundTrip.Next.Subdivision
open Finset
open Chambers.Geo (Space)
open scoped Classical
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers.Geo (cube Space corner)
open Flags (Graph text formula top)
open scoped ContinuousMap
variable {G : Graph} {w z v : W}

open Elevator.Middle (asks)
open Spot.Ordered (sample ticket)
open Thread (candidate best)
def print (z : W) := if Flags.marked z then lock (Flags.graph z) z else Elevator.Middle.expand z
def emit (z : W) := (print z).encode

theorem graphic (w : W) : print (board w)=lock (Flags.graph (board w)) (board w) :=
  ite_eq_left (Flags.entry w)
theorem typed_all (z : W) : (print z).Is3CNF := by
  rw [print];split
  · exact typed _ _
  exact Elevator.Middle.valid _
theorem literal (G : Graph) (z : W) :
    pins.encode++(text G true z).drop 60=word G z := by
  simp only [text,formula,Spot.Ordered.print,CNF.encode_append,List.append_assoc,word,lock]
  rw [←Spot.Ordered.head_size true,List.drop_left]
theorem uniform : emit∈FP := by
  have h : (fun z => word (Flags.graph z) z)∈FP :=
    mem_FP_of_eq (Cobham.appendFn_mem_FP (constFn_mem_FP pins.encode)
      (drop_mem_FP (Flags.uniform true) (UnaryFn.const 60))) fun z => literal _ _
  refine mem_FP_of_eq (Flags.test_fp.ite_mem_FP h Elevator.Middle.right_fast) fun z => ?_
  rw [emit,print];split <;> rfl
theorem width (z : W) : (emit z).length=(Flags.emit true z).length := by
  rw [emit,Flags.emit,print,Flags.print];split
  · exact size _ _
  rfl

theorem keeps {i : ℕ} (h : i<w.length+2) (G : Graph) :
    ThreeSAT.Witness (word G (board w)) (sample (board w) i) :=
  (witness _ _ _).mpr ⟨Flags.tickets _ _ h,Spot.Ordered.high_all _ _⟩
theorem truth (z : W) : emit z∈ThreeSAT.language ↔ asks z := by
  by_cases h : Flags.marked z
  · obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,h⟩
    rw [emit,graphic]
    exact iff_of_true ((ThreeSAT.mem_language_iff_witness _).mpr
      ⟨_,keeps (w:=w) (i:=0) (by omega) _⟩) (NameSwap.panel_yes _)
  rw [emit,print,ite_eq_right h];exact Elevator.Middle.answer _

theorem restrict (G : Graph) (z : W) (a : W) (s : candidate (word G z) a) :
    candidate (text G true z) a := by
  have t := size G z
  unfold candidate Shores.repeated Shores.span at *
  rw [t] at s
  exact ⟨s.1,s.2.imp_right (fun k => ⟨k.1,((witness _ _ _).mp k.2).1⟩)⟩

theorem highest (z : W) : best (emit z) (Flags.select z) := by
  by_cases h : Flags.marked z
  · obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,h⟩
    have m := Flags.selected true (board w)
    rw [Flags.source] at m
    rw [emit,graphic]
    refine ⟨?_,fun a s => m.2 a (restrict _ _ _ s)⟩
    have l : Flags.select (board w)=Spot.Ordered.crown (emit (board w)) := by
      rw [Flags.select,ite_eq_left (Flags.entry _),Spot.Ordered.crown,Spot.Ordered.crown,
        Shores.span,Shores.span,width,Flags.length true]
    rw [l,emit,graphic]
    exact Shape.accepted (keeps (w:=w) (i:=0) (by omega) _)
  rw [emit,print,ite_eq_right h,Flags.select,ite_eq_right h];exact LiftAnswers.selected _

theorem threshold (z a : W) :
    Positive.yes (emit z) a ↔ Positive.yes (Flags.emit true z) a := by
  rw [Positive.accepts (highest _),Positive.accepts (Flags.selected _ _),Shores.span,
    Shores.span,width]

theorem processed (z a : W) :
    (Flags.solve (pair z a)=[] ↔ ¬Positive.yes (emit z) a) ∧
    (Positive.yes (emit z) a → Positive.exhaustive (emit z) a (Flags.solve (pair z a))) := by
  refine ⟨(Flags.result z a true).1.trans (not_congr (threshold z a).symm),fun s => ?_⟩
  have t := (Flags.horizontal z a true).mpr ((threshold z a).mp s)
  have u := (Positive.all_by_max (Flags.selected false z) t).1
  simp only [Flags.solve,Flags.offer,pairFst_pair,pairSnd_pair,ite_eq_left u]
  exact Positive.all_by_max (highest z) s

end
end KnotRoundTrip.Next.Subdivision
