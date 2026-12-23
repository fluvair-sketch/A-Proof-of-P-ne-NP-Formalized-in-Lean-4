import CubeSemanticFP
import CubeKRings

/-! Name just one semantic omission, without an explicit core.  The
same two programs return incompatible head bits on faces with a common
active KEEP constraint, while their extracted K15 blocks are identical. -/
namespace KnotRoundTrip.Next.Saturation.Semantic
open Complexity Complexity.TM Complexity.CircuitCode
open CoastlineQ.Own FinalWeave.Cube Feedback.Native Drop
open scoped Classical
noncomputable section
variable {j pad : ℕ} {M : TM j} {C G : RawCircuit} {T : Finset W}
variable {q : Polynomial ℕ} {p x y z c d u : W} {F R : W → W}

theorem cover (h : gives F) (name : mandatory p x) (link : same p x z)
    (core : Core p T) (k : z∈T) :
    agrees p (F (pair p x)) (T.erase z).toList ∧ ¬demand p (F (pair p x)) z := by
  have ok := h p x ((exact p x).mp name)
  exact face core (x:=z) ⟨ok.1,fun r l a => compose (reverse link) (ok.2 r l a)⟩ k

theorem reported (v : p∈Shore.dom) (no : p∉Shore.Q)
    (h : gives F) (a : Crossing.contest R) (name : mandatory p x) :
    let c := F (pair p x)
    let y := defend R p c
    c.length≤p.length^3 ∧ y.length=Shore.width p ∧ ¬ demand p c y ∧ same p x y := by
  have ok := h p x ((exact p x).mp name)
  have bad := (a p v _).mp (fun t => no ((Shore.original _).mpr ⟨v,_,ok.1,t⟩))
  exact ⟨ok.1,bad.1,bad.2,ok.2 _ bad.1 bad.2⟩

theorem primary (e : Head.sole M pad C) (a : Head.home M pad x) :
    mandatory (Shore.page M pad) x := by
  apply (exact _ _).mpr
  refine ⟨C.encode,e.1.2,fun y _ miss => ?_⟩
  exact lift (Head.same a ((e.2 _).mp miss))

theorem solo (f : Cube.Fault p c z) : mandatory p z :=
  fun T g => ⟨z,(Cube.compulsory f).2 T g,refl _ _⟩

theorem direct (a : Head.home M pad x) (valid : allows (Shore.page M pad) x c)
    (other : demand (Shore.page M pad) d x)
    (bridge : Head.fact (Select.packet M pad) d → Head.fact (Select.packet M pad) c) :
    Coast.Eligible Shore.dom Shore.body Shore.width (Shore.page M pad) c ∧
    Shore.page M pad∈Shore.Q :=
  all_rows (PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad)
    valid ((Head.answer_fact a).mpr (bridge ((Head.answer_fact a).mp other)))

def conflict (M : TM j) (pad : ℕ) (T : Finset W) (x y z u : W)
    (q : Polynomial ℕ) (F R : W → W) :=
  let p := Shore.page M pad
  let l := F (pair p u)
  let r := F (pair p z)
  let U := Select.packet M pad
  agrees p l (T.erase x).toList ∧ agrees p r (T.erase z).toList ∧
    demand p l y ∧ demand p r y ∧ ¬Head.fact U l ∧ Head.fact U r ∧
    same p x (defend R p l) ∧ same p z (defend R p r) ∧
    sample q p l (takeRow q R (pair p l))=normal true ∧
    sample q p r (takeRow q R (pair p r))=normal true ∧
    output (restrictTo p l T)=0xd93 ∧ output (restrictTo p r T)=0xd93

theorem contact (e : Head.Meeting M pad T x y C G) (equivName : Head.home M pad u)
    (zT : z∈T) (xz : x≠z) (yz : y≠z) (name : mandatory (Shore.page M pad) z)
    (f : gives F) (audit : Crossing.contest R) (h : Contract q) :
    conflict M pad T x y z u q F R := by
  let p := Shore.page M pad
  have dom : p∈Shore.dom :=
    PNPBlueprint.FixedAlternation.NativeSafety.uniformCompactDomain_own M pad
  have no := negative e.core
  have k := primary e.low equivName
  have link := lift (Head.same equivName e.head)
  have left := (cover f k link e.core e.left).1
  have right := (cover f name (refl _ _) e.core zT).1
  obtain ⟨a,b,c,d⟩ := Head.two_faces e xz yz left right
  exact ⟨left,right,a,b,c,d,
    compose (reverse link) (reported dom no f audit k).2.2.2,
    (reported dom no f audit name).2.2.2,
    (extract h audit _ _).2.2.1.trans (on_bad h no left.1),
    (extract h audit _ _).2.2.1.trans (on_bad h no right.1),
    (congrArg output (whole e.core left.1)).trans words.2,
    (congrArg output (whole e.core right.1)).trans words.2⟩

end
end KnotRoundTrip.Next.Saturation.Semantic

