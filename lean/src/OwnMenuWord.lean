import OwnMenuWordData

/-! The parser and both query builders run on arbitrary byte strings.
Their exact interpretation on a labeled packet uses no assumption on
the mask, its length or the free continuation. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (leftPad leftPad_mem_FP leftPad_toBits)
open KnotRoundTrip.Next.Coast.Native (Bits query format typedInvHeader
  keepAddressBits initialValueBits)
open scoped Classical
noncomputable section

theorem extra_fp : extra ∈ FP := by
  have first := mem_FP_comp pairSnd_mem_FP Tag.strip_fp
  have second := mem_FP_comp first Tag.strip_fp
  have rest := mem_FP_comp second pairSnd_mem_FP
  exact rest

theorem U_fp : U ∈ FP :=
  mem_FP_comp (mem_FP_comp extra_fp pairSnd_mem_FP) pairFst_mem_FP

private theorem ordered_fp (dir : Bool) {a b : Bits → Bits} (ha : a ∈ FP) (hb : b ∈ FP) :
    (fun z => ordered dir (a z) (b z)) ∈ FP := by
  cases dir
  · exact Cobham.appendFn_mem_FP ha hb
  exact Cobham.appendFn_mem_FP hb ha

theorem F_fp (dir : Bool) : F dir ∈ FP := by
  have w : UnaryFn (fun z => 2*(pairFst z).length+3) :=
    ((UnaryFn.const 2).mul (UnaryFn.length pairFst_mem_FP)).add (UnaryFn.const 3)
  have time := leftPad_mem_FP w (mem_FP_comp (mem_FP_comp pairFst_mem_FP extra_fp) pairFst_mem_FP)
  have state : (fun z => Nat.toBits (2*(pairFst z).length+3) (pairSnd z).length) ∈ FP := by
    apply mem_FP_of_eq (mem_FP_comp (toBitsLE_mem_FP w (UnaryFn.length pairSnd_mem_FP))
      reverse_mem_FP)
    intro z
    simp [Nat.toBitsLE]
  have beginLabel := mem_FP_comp (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) Tag.strip_fp
  have loc := mem_FP_comp (mem_FP_comp beginLabel pairSnd_mem_FP) pairSnd_mem_FP
  have inp := leftPad_mem_FP w (mem_FP_comp loc pairFst_mem_FP)
  have work := leftPad_mem_FP w (mem_FP_comp (mem_FP_comp loc pairSnd_mem_FP) pairFst_mem_FP)
  have one := leftPad_mem_FP w (constFn_mem_FP [true])
  have header := Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP
    (Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP time state) inp) work) one
  have slots := ordered_fp dir (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) work)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) one)
  have letters := ordered_fp dir (constFn_mem_FP [false,false])
    (Cobham.appendFn_mem_FP (constFn_mem_FP [false]) (getBit_mem_FP pairFst_mem_FP (UnaryFn.const 0)))
  exact Cobham.appendFn_mem_FP (Cobham.appendFn_mem_FP header slots) letters

variable {j : ℕ} (A : TM j) (D s : ℕ) (mask y : Bits)

theorem extra_eq :
    extra (pair (Cylinder.desc A) (payload A D s mask y)) = pair (Tag.pack s) (pair mask y) := by
  simp only [extra,payload,Tag.payload,pairSnd_pair,Tag.drop]

theorem read : U (pair (Cylinder.desc A) (payload A D s mask y)) = mask := by
  rw [U,extra_eq,pairSnd_pair,pairFst_pair]

private theorem slots_eq (j w : ℕ) (dir : Bool) :
    ordered dir (false :: Nat.toBits w (verdictAddr j)) (true :: Nat.toBits w 1) =
      keepAddressBits w (addr j dir 0) ++ keepAddressBits w (addr j dir 1) := by
  cases dir <;> rfl

private theorem ink_eq (p : Bits) (dir : Bool) :
    ordered dir [false,false] [false,p[0]?.getD false] =
      initialValueBits (ink p dir 0) ++ initialValueBits (ink p dir 1) := by
  simp only [ink]
  cases dir <;> cases p[0]?.getD false <;> rfl

theorem hit (q : (machine A).toTM.Q) (dir : Bool) {p : Bits}
    (word : p = pair (Cylinder.desc A) (payload A D s mask y))
    (cost : Tag.cost A D ≤ p.length) (time : s.size ≤ p.length) :
    F dir (pair p (List.replicate q.val false)) =
      query (machine A) (2*p.length+3) s (metaAt A q) (addr j dir) (ink p dir) := by
  let w := 2*p.length+3
  have tail : extra p = pair (Tag.pack s) (pair mask y) := by rw [word,extra_eq]
  have label : Tag.strip (pairSnd p) = Tag.write (Tag.start A D)
      (pair (Tag.pack (3*j+3)) (pair (Tag.pack s) (pair mask y))) := by
    rw [word,pairSnd_pair,payload,Tag.payload,Tag.drop]
  have room : Tag.fee (Tag.start A D) ≤ w := by unfold Tag.cost at cost; unfold w; omega
  unfold Tag.fee at room
  have fillTime := Tag.fill s (show s.size ≤ w by unfold w; omega)
  have fillIn := Tag.fill (Tag.start A D).inp (show (Tag.start A D).inp.size ≤ w by omega)
  have fillWork := Tag.fill (Tag.start A D).work (show (Tag.start A D).work.size ≤ w by omega)
  have one : leftPad w [true] = Nat.toBits w 1 := leftPad_toBits _ (by simp; unfold w; omega)
  unfold w at fillTime fillIn fillWork one
  simp only [Tag.start] at fillIn fillWork
  rw [F,pairFst_pair,pairSnd_pair,List.length_replicate,format]
  change render dir p q.val = _
  simp only [render,label,Tag.write,tail,pairFst_pair,pairSnd_pair,fillTime,fillIn,fillWork,
    one,Tag.start,slots_eq,ink_eq,metaAt,typedInvHeader]

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.U_fp
#print axioms CoastlineQ.Own.Menu.F_fp
#print axioms CoastlineQ.Own.Menu.read
#print axioms CoastlineQ.Own.Menu.hit
