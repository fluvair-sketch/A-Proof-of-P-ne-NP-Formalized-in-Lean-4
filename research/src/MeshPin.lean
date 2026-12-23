import FlagResult
import MeshTopology

/-! A third presentation on exactly the same width. In B replace
the tautology [g,¬g,¬g] by [g,g,g]. The whole solution complex then
equals the entire high sector. This changes which low witnesses are
legal and is not used in the two-sided permutation theorem. -/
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
def pins : CNF :=
  [[Lit.pos 0,Lit.pos 0,Lit.pos 0],[Lit.pos 1,Lit.pos 1,Lit.pos 1],
   [Lit.pos 2,Lit.pos 2,Lit.pos 2]]
def lock (G : Graph) (z : W) := (pins++Spot.rest z)++Flags.gadget G z
def word (G : Graph) (z : W) := (lock G z).encode

theorem typed (G : Graph) (z : W) : (lock G z).Is3CNF := by
  intro c t
  have r := Flags.typed G true z
  rcases List.mem_append.mp t with l|l
  · rcases List.mem_append.mp l with a|a
    · simp only [pins,List.mem_cons,List.not_mem_nil,or_false] at a
      rcases a with rfl|rfl|rfl <;> rfl
    exact r c (List.mem_append_left _ (List.mem_append_right _ a))
  exact r c (List.mem_append_right _ l)
theorem size (G : Graph) (z : W) :
    (word G z).length=(text G true z).length := by
  simp only [word,lock,text,formula,Spot.Ordered.print,CNF.encode_append,List.length_append,
    Spot.Ordered.head_size,show pins.encode.length=60 from rfl]

theorem header (a : TotalAssignment) : CNF.evalTotal a pins=true ↔
    CNF.evalTotal a (Spot.Ordered.front true)=true ∧ a 2=true := by
  rw [Spot.Ordered.head_test]
  simp [pins,CNF.evalTotal,Clause.evalTotal]
  tauto

theorem true_at (G : Graph) (z : W) (a : TotalAssignment) :
    CNF.evalTotal a (lock G z)=true ↔ CNF.evalTotal a (formula G true z)=true ∧ a 2=true := by
  simp only [lock,formula,Spot.Ordered.print,Pinned.eval_append,Bool.and_eq_true,header]
  tauto
theorem witness (G : Graph) (z v : W) : ThreeSAT.Witness (word G z) v ↔
    ThreeSAT.Witness (text G true z) v ∧ Spot.wire v=true := by
  have h : (lock G z).encode.length=(formula G true z).encode.length := size G z
  rw [word,text,Inside.Channel.truth (typed _ _),Inside.Channel.truth (Flags.typed _ _ _),
    h,←CNF.evalTotal_get_internal,←CNF.evalTotal_get_internal,true_at,and_assoc]
  rfl

theorem subset_vertex (G : Graph) (z : W) (a : TotalAssignment) :
    Chambers.vertex (lock G z) a ↔ Chambers.vertex (formula G true z) a ∧ a 2=true := by
  have h : Chambers.width (lock G z)=Chambers.width (formula G true z) := congrArg (·+1) (size G z)
  rw [Chambers.vertex,Chambers.vertex,h,true_at,and_assoc]

theorem entire (G : Graph) (z : W) : cube (lock G z)=top G true z := by
  ext p
  constructor
  · intro h
    have u : p∈cube (formula G true z) :=
      ⟨h.1,fun a v => ((subset_vertex _ _ _).mp (h.2 a v)).1⟩
    have t : p 2=1 := of_decide_eq_true
      (((subset_vertex _ _ _).mp (h.2 _ (Chambers.Geo.round p))).2)
    have k := (Flags.chosen ((Flags.space _ _ _ _).mp u).2.2.1).2
    exact ⟨⟨u,k.resolve_left (by rw [t];norm_num)⟩,t⟩
  intro h
  exact ⟨h.1.1.1,fun a t => (subset_vertex _ _ _).mpr ⟨h.1.1.2 a t,(t 2).2 h.2⟩⟩

theorem graph_type (G : Graph) (w : W) :
    Nonempty (↥(cube (lock G (board w))) ≃ₕ ↥(Flags.simplex G)) := by
  rw [entire]
  exact ⟨Flags.realization _ _ _⟩

end
end KnotRoundTrip.Next.Subdivision
