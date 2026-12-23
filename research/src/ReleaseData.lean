import StaticNamed

/-! A second family for the matching NP lower bound, with the same
input type and the same public address. Here the suffix must itself
pass a SAT verifier. No assignment is used to generate the instance. -/
namespace BarrierRoundTrip.Release
open Complexity Complexity.SAT
open Weave.OddCube (Corner origin)
open PanelFormula (candidate)
open Static (finish)
abbrev W := List Bool

def width (l : ℕ) := 2*(l+1)
def front (φ : CNF) := PanelFormula.formula ++ φ.mapVar (·+8)
def body (φ : CNF) := front φ ++ finish (width φ.encode.length) (front φ).encode.length
def root (φ : CNF) : LivePairs.Query := ((body φ).encode,[])
def encode (z : W) :=
  let u := ThreeSAT.reduction z
  let pre := PanelFormula.formula.encode ++ CodeWindows.shift 8 u
  let m := width u.length
  pair (pre ++ (finish m pre.length).encode) (List.replicate m true)

theorem emit : encode ∈ FP := by
  have u := ThreeSAT.reduction_mem_FP
  have shifted := CodeWindows.shift_fp (UnaryFn.const 8) u
  have head := Cobham.appendFn_mem_FP (constFn_mem_FP PanelFormula.formula.encode) shifted
  have m := (UnaryFn.const 2).mul ((UnaryFn.length u).add (UnaryFn.const 1))
  have f := Static.finish_fp (UnaryFn.length head) m
  exact mem_FP_pair (Cobham.appendFn_mem_FP head f) m.mem_FP

theorem encoded {φ : CNF} {z : W} (eq : ThreeSAT.reduction z = φ.encode) :
    encode z = pair (body φ).encode (List.replicate (width φ.encode.length) true) := by
  simp only [encode,eq,CodeWindows.shift_formula,body,front,CNF.encode_append]

theorem size (φ : CNF) :
    (body φ).encode.length = (front φ).encode.length +
      (14 + 2*Static.pad (front φ).encode.length (width φ.encode.length)) := by
  rw [body,CNF.encode_append,List.length_append]
  simp only [finish,CNF.length_encode,Clause.length_encode,List.foldr_cons,List.foldr_nil,
    Lit.encodeRaw_length,Lit.pos,Lit.negVar]
  omega

theorem room (φ : CNF) : 8+width φ.encode.length ≤ (body φ).encode.length+1 := by
  let l := (front φ).encode.length
  let m := width φ.encode.length
  have low : 2*m ≤ Static.target l m := by unfold Static.target;omega
  have t := Nat.lt_size_self (Static.target l m)
  rw [size,Static.pad,Nat.pow_succ]
  change 8+m ≤ l + (14 + 2*(2^Nat.size (Static.target l m)*2-Static.target l m)) + 1
  omega

theorem power (φ : CNF) :
    (body φ).encode.length + 38 + 4*width φ.encode.length =
      2^(Nat.size (Static.target (front φ).encode.length (width φ.encode.length)) + 2) := by
  let l := (front φ).encode.length
  let m := width φ.encode.length
  have enough := Nat.lt_size_self (Static.target l m)
  have even : l % 2 = 0 := Lift.encode_even _
  have eq : 2 * Static.target l m = l + 52 + 4*m := by unfold Static.target;omega
  rw [size,Static.pad,Nat.pow_succ,Nat.pow_add 2 _ 2,show (2:ℕ)^2=4 by rfl]
  change l+(14+2*(2^Nat.size (Static.target l m)*2-Static.target l m))+38+4*m =
    2^Nat.size (Static.target l m)*4
  omega

theorem syntaxOk (φ : CNF) (three : φ.Is3CNF) : (body φ).Is3CNF := by
  intro c h
  rcases List.mem_append.mp h with first | last
  · rcases List.mem_append.mp first with start|mapped
    · exact (by decide : PanelFormula.formula.Is3CNF) c start
    · obtain ⟨d,mem,rfl⟩ := List.mem_map.mp mapped
      rw [Clause.mapVar,List.length_map]
      exact three d mem
  · rw [List.mem_singleton.mp last];rfl

theorem necessary (φ : CNF) (w : W) (ok : ThreeSAT.Witness (body φ).encode w) :
    CNF.eval w PanelFormula.formula = true ∧ φ.Satisfiable := by
  obtain ⟨⟨g,e,_,hit⟩,_⟩ := ok
  have same := CNF.encode_injective e
  subst g
  rw [body,CNF.eval_append,Bool.and_eq_true,front,CNF.eval_append,Bool.and_eq_true] at hit
  exact ⟨hit.1.1,(CNF.satisfiable_mapVar_iff
    (show Function.Injective (fun i : ℕ => i+8) by intro i j h;exact Nat.add_right_cancel h) φ).mp ⟨w,hit.1.2⟩⟩

theorem diagonal (φ : CNF) (three : φ.Is3CNF) (yes : φ.encode ∈ ThreeSAT.language) :
    ∃ a : W, a.length = width φ.encode.length ∧
      ThreeSAT.Witness (body φ).encode (Pinned.easy ++ a) := by
  obtain ⟨w,hw⟩ := (ThreeSAT.mem_language_iff_witness _).mp yes
  have len := ThreeSAT.witness_length_le _ _ hw
  obtain ⟨⟨ψ,eq,_,hit⟩,_⟩ := hw
  have same := CNF.encode_injective eq
  subst ψ
  let a := w ++ List.replicate (width φ.encode.length-w.length) false
  have sizeA : a.length = width φ.encode.length := by
    simp only [a,width,List.length_append,List.length_replicate];omega
  have moved : CNF.eval (Pinned.easy ++ a) (φ.mapVar (·+8)) = true := by
    rw [CNF.eval_mapVar_eq (Pinned.easy++a) a (·+8) φ]
    · exact (CNF.eval_append_replicate_false w _ φ).trans hit
    · intro c _ l _
      rw [Assignment.get,Assignment.get,List.getElem?_append_right (by rw [Pinned.easy_length];omega),
        Pinned.easy_length,Nat.add_sub_cancel]
  refine ⟨a,sizeA,⟨⟨_,rfl,?_,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr
    (syntaxOk φ three)⟩⟩
  · rw [List.length_append,Pinned.easy_length,sizeA];exact room φ
  · have taut : CNF.eval (Pinned.easy++a)
        (finish (width φ.encode.length) (front φ).encode.length) = true := rfl
    rw [body,CNF.eval_append,taut,front,CNF.eval_append,moved]
    rfl

end BarrierRoundTrip.Release
#print axioms BarrierRoundTrip.Release.emit
#print axioms BarrierRoundTrip.Release.power
#print axioms BarrierRoundTrip.Release.necessary
#print axioms BarrierRoundTrip.Release.diagonal
