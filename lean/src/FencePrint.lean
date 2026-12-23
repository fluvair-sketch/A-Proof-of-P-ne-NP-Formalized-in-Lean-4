import FenceSpeed

/-! The geometry is generated on the ACTUAL linear-size input.
The original display, the unaltered visible window and all new
clauses are written by one FP compiler. -/
namespace KnotRoundTrip.Next.Fence
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Flags (item start_fp triple rule terminal wire check lit gadget pairs indexed)
open Seam (endAt toggle_fp force lengthen watch guards extra rewriteWord perm)
open scoped Classical
noncomputable section
variable {Z V : W → W} {J K : W → ℕ}
theorem wire_fp (u : Z∈FP) (k : UnaryFn K) : UnaryFn (fun x => wire (source (Z x)) (Z x) (K x)) :=
  UnaryFn.ite (FPPred.eq k (UnaryFn.const 0)) (UnaryFn.const 2)
    (((start_fp.comp u).add (extent_fp.comp u)).add (k.sub (UnaryFn.const 1)))

theorem check_fp (u : Z∈FP) (j : UnaryFn J) (k : UnaryFn K) :
    (fun x => CNF.encode [check (source (Z x)) (Z x) (J x) (K x)])∈FP := by
  have a := (item.vertex u j).neg
  have b := item.vertex u k
  have p := (edge_fp u j k).ite_mem_FP (triple a b.neg b.neg) (triple a b.neg b)
  refine mem_FP_of_eq p fun x => ?_
  rw [check];split <;> rfl

theorem rule_fp (u : Z∈FP) (k : UnaryFn K) :
    (fun x => CNF.encode [rule (source (Z x)) (Z x) (K x)])∈FP :=
  triple (item.minus (wire_fp u k)) (item.vertex u k)
    (item.plus (wire_fp u (k.add (UnaryFn.const 1))))

theorem last_fp : (fun z => CNF.encode [terminal (source z) z])∈FP := by
  have u := item.minus (wire_fp id_mem_FP extent_fp)
  exact triple u u u

theorem pair_rows : (fun z => CNF.encode (pairs (source z) z))∈FP := by
  apply TapeCuts.emit_array extent_fp
    (fun z i => (List.range (source z).size).map (check (source z) z i))
  apply indexed (extent_fp.comp pairFst_mem_FP)
    (fun a j => check (source (pairFst a)) (pairFst a) (pairSnd a).length j)
  exact check_fp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (UnaryFn.index.comp pairFst_mem_FP) UnaryFn.index

theorem chain_rows : (fun z => CNF.encode ((List.range (source z).size).map (rule (source z) z)))∈FP :=
  indexed extent_fp (fun z => rule (source z) z) (rule_fp pairFst_mem_FP UnaryFn.index)

theorem apparatus : (fun z => CNF.encode (gadget (source z) z))∈FP := by
  have b := Cobham.appendFn_mem_FP last_fp (Cobham.appendFn_mem_FP chain_rows pair_rows)
  refine mem_FP_of_eq b fun z => ?_
  rw [←CNF.encode_append,←CNF.encode_append];rfl

theorem old_fp (d : Bool) : (fun z => Flags.text (source z) d z)∈FP := by
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (Spot.Ordered.quick d) apparatus) fun z => ?_
  exact (CNF.encode_append _ _).symm


theorem post_fp : UnaryFn (fun z => Seam.post (source z) z) :=
  (wire_fp id_mem_FP extent_fp).add (UnaryFn.const 1)
theorem end_fp : UnaryFn (fun z => endAt (source z) z) :=
  post_fp.add (UnaryFn.const 1)
theorem front_fp (d : Bool) :
    (fun z => CNF.encode [force (source z) d z,lengthen (source z) z])∈FP := by
  have h : item (fun z => ⟨d,Seam.post (source z) z⟩) := ⟨post_fp,FPPred.const (d=true)⟩
  have a := item.plus (UnaryFn.const 2)
  have b := item.plus end_fp
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP (Flags.triple a h h) (Flags.triple a b b)) fun z => ?_
  exact (CNF.encode_append _ _).symm

theorem watch_fp (p : Z∈FP) (q : UnaryFn J) :
    (fun z => CNF.encode [watch (source (Z z)) (Z z) (J z)])∈FP :=
  Flags.triple (item.minus (UnaryFn.const 2)) (item.plus (post_fp.comp p)) (item.minus q)
theorem guards_fp :
    (fun z => CNF.encode (guards (source (pairFst z)) (pairFst z) (pairSnd z).length))∈FP := by
  have l := watch_fp pairFst_mem_FP (Flags.start_fp.lift.add UnaryFn.index)
  have r := watch_fp pairFst_mem_FP (wire_fp pairFst_mem_FP (UnaryFn.index.add (UnaryFn.const 1)))
  refine mem_FP_of_eq (Cobham.appendFn_mem_FP l r) fun z => ?_
  exact (CNF.encode_append _ _).symm

theorem extra_fp (d : Bool) : (fun z => CNF.encode (extra (source z) d z))∈FP := by
  have g := TapeCuts.emit_array extent_fp (fun z => guards (source z) z) guards_fp
  exact mem_FP_of_eq (Cobham.appendFn_mem_FP (front_fp d) g)
    (fun z => (CNF.encode_append _ _).symm)
theorem grown_fp (d : Bool) : (fun z => Seam.text (source z) d z)∈FP :=
  mem_FP_of_eq (Cobham.appendFn_mem_FP (old_fp true) (extra_fp d))
    (fun _ => (CNF.encode_append _ _).symm)

theorem word_fp (t : Z∈FP) (v : V∈FP) :
    (fun z => rewriteWord (source (Z z)) (Z z) (V z))∈FP :=
  (FPPred.getBit v (UnaryFn.const 2)).ite_mem_FP v (toggle_fp v (post_fp.comp t))

theorem perm_fp (t : Z∈FP) (v : V∈FP) :
    (fun z => perm (source (Z z)) (Z z) (V z))∈FP := by
  have u := drop_mem_FP v (UnaryFn.const 1)
  have l := mem_FP_comp u pairFst_mem_FP
  have h := drop_mem_FP u ((UnaryFn.const 2).mul (UnaryFn.length l))
  have r := mem_FP_comp (word_fp t l) Shape.double_fp
  have p := Cobham.appendFn_mem_FP (constFn_mem_FP [true]) (Cobham.appendFn_mem_FP r h)
  exact (Shores.side_fp v).ite_mem_FP p v

end
end KnotRoundTrip.Next.Fence
