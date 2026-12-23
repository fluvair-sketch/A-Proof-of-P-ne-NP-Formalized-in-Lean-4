import SeamAddress

/-! Each compiler uses only the current public P board. All
new clauses, bit positions and total permutations are uniformly FP. -/
namespace KnotRoundTrip.Next.Seam
open Flags (Graph base blend unit model high slack face)
open Chambers.Geo (Space)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Spot.Free (board)
open Chambers (width vertex)
open Chambers.Geo (corner cube)
open Spot (proj)
open Flags (wire site read insertAt)
variable {G : Graph} {d : Bool} {w z v : W} {p q r y : Space} {i j : ℕ}

open Flags (graph item)
variable {Z V : W → W} {J : W → ℕ}

theorem post_fp : UnaryFn (fun z => post (graph z) z) :=
  (Flags.wire_fp id_mem_FP Flags.size_fp).add (UnaryFn.const 1)
theorem end_fp : UnaryFn (fun z => endAt (graph z) z) :=
  post_fp.add (UnaryFn.const 1)
theorem front_fp (d : Bool) :
    (fun z => CNF.encode [force (graph z) d z,lengthen (graph z) z])∈FP := by
  have h : item (fun z => ⟨d,post (graph z) z⟩) := ⟨post_fp,FPPred.const (d=true)⟩
  have a := item.plus (UnaryFn.const 2)
  have b := item.plus end_fp
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (Flags.triple a h h) (Flags.triple a b b)) fun z => ?_
  exact (CNF.encode_append _ _).symm

theorem watch_fp (p : Z∈FP) (q : UnaryFn J) :
    (fun z => CNF.encode [watch (graph (Z z)) (Z z) (J z)])∈FP :=
  Flags.triple (item.minus (UnaryFn.const 2)) (item.plus (post_fp.comp p)) (item.minus q)
theorem guards_fp :
    (fun z => CNF.encode (guards (graph (pairFst z)) (pairFst z) (pairSnd z).length))∈FP := by
  have l := watch_fp pairFst_mem_FP (Flags.start_fp.lift.add UnaryFn.index)
  have r := watch_fp pairFst_mem_FP (Flags.wire_fp pairFst_mem_FP (UnaryFn.index.add (UnaryFn.const 1)))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP l r) fun z => ?_
  exact (CNF.encode_append _ _).symm

theorem extra_fp (d : Bool) : (fun z => CNF.encode (extra (graph z) d z))∈FP := by
  have g := TapeCuts.emit_array Flags.size_fp (fun z => guards (graph z) z) guards_fp
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP (front_fp d) g)
    (fun z => (CNF.encode_append _ _).symm)
theorem compiled (d : Bool) : (fun z => text (graph z) d z)∈FP :=
  mem_FP_of_eq (Cobham.appendFn_mem_FP (Flags.uniform true) (extra_fp d))
    (fun _ => (CNF.encode_append _ _).symm)

theorem word_fp (t : Z∈FP) (v : V∈FP) :
    (fun z => rewriteWord (graph (Z z)) (Z z) (V z))∈FP :=
  (FPPred.getBit v (UnaryFn.const 2)).ite_mem_FP v (toggle_fp v (post_fp.comp t))

theorem perm_fp (t : Z∈FP) (v : V∈FP) :
    (fun z => perm (graph (Z z)) (Z z) (V z))∈FP := by
  have u := drop_mem_FP v (UnaryFn.const 1)
  have l := mem_FP_comp u pairFst_mem_FP
  have h := drop_mem_FP u ((UnaryFn.const 2).mul (UnaryFn.length l))
  have r := mem_FP_comp (word_fp t l) Shape.double_fp
  have p := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (Cobham.appendFn_mem_FP r h)
  exact (Shores.side_fp v).ite_mem_FP p v

end
end KnotRoundTrip.Next.Seam
