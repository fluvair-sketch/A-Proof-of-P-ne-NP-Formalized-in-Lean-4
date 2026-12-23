import VLArithmeticGap
import PinnedDiagonal
import PinnedCodec
import FreeTape
import Complexitylib.Classes.P.NatCodes
import Complexitylib.Classes.P.BoundedQuant

/-!
Work inside the unmodified ThreeSAT.Witness and Thread.candidate
predicates of the project. The original pinned gate has one fixed
accepting assignment on every input. Rename its variables upward by
m places, so every m-bit tag is now available before the old gate.
There is no satisfiability oracle in the input transformation.
-/
namespace VerifierLift.Anchor
noncomputable section
open scoped Classical
open Complexity Complexity.SAT BarrierRoundTrip
open Source (Word)
open Shores (span payload)
open Loop (live)

variable {x y v t : Word} {m : ℕ} {φ : CNF}

def board (m : ℕ) (x : Word) := CodeWindows.shift m (Pinned.instanceWord x)
def body (m : ℕ) (φ : CNF) := (Pinned.out φ).mapVar (·+m)

theorem board_fp {u : Word → Word} {n : Word → ℕ} (hu : u ∈ FP) (hn : UnaryFn n) :
    (fun z => board (n z) (u z)) ∈ FP :=
  CodeWindows.shift_fp (u:=Pinned.instanceWord ∘ u) hn (mem_FP_comp hu Pinned.instance_fp)

theorem source (m : ℕ) (x : Word) :
    ∃ φ : CNF, board m x=(body m φ).encode ∧ φ.Is3CNF ∧
      (x ∈ SAT.language ↔ φ.Satisfiable) := by
  obtain ⟨g,code,three⟩ := Lift.canonical x
  have t := ThreeSAT.mem_language_iff_reduction_mem x
  change x ∈ SAT.language ↔ ThreeSAT.reduction x ∈ ThreeSAT.language at t
  rw [code,ThreeSAT.encode_mem_language_iff,and_iff_right three] at t
  exact ⟨g,by rw [board,Pinned.instance_eq code,CodeWindows.shift_formula];rfl,three,t⟩

theorem clause_size (c : Clause) (m : ℕ) :
    (c.mapVar (·+m)).encode.length = c.encode.length + 2*m*c.length := by
  induction c with
  | nil => simp [Clause.mapVar]
  | cons l c ih =>
    change (Clause.encode (l.mapVar (·+m) :: Clause.mapVar (·+m) c)).length = _
    rw [Clause.encode_cons',Clause.encode_cons',List.length_append,List.length_append,ih]
    simp only [List.length_append,List.length_replicate,List.length_cons,List.length_nil,Lit.mapVar]
    ring

theorem shifted_size (ψ : CNF) (m : ℕ) :
    (ψ.mapVar (·+m)).encode.length = ψ.encode.length+2*m*ψ.literalCount := by
  induction ψ with
  | nil => simp [CNF.mapVar,CNF.literalCount]
  | cons c ψ ih =>
    rw [CNF.mapVar_cons,CNF.encode_cons,CNF.encode_cons]
    simp only [List.length_append,clause_size,ih,CNF.literalCount,List.foldr_cons,
      List.length_cons,List.length_nil]
    ring

theorem room (m : ℕ) (φ : CNF) :
    m+(Pinned.out φ).encode.length ≤ (body m φ).encode.length := by
  have poss : 1 ≤ (Pinned.out φ).literalCount := by
    have z (c : CNF) (d : Clause) (n : d.length=3) : 1 ≤ CNF.literalCount (c ++ [d]) := by
      induction c with
      | nil => simp [CNF.literalCount,n]
      | cons a c ih =>
        change 1 ≤ a.length + CNF.literalCount (c ++ [d])
        omega
    exact z _ [Lit.pos 0,Lit.negVar 0,Lit.pos _] rfl
  rw [body,shifted_size]
  have h := Nat.mul_le_mul_left (2*m) poss
  omega

theorem ample (m : ℕ) (x : Word) : m+8 ≤ (board m x).length+1 := by
  obtain ⟨φ,e,_,_⟩ := source m x
  have h := room m φ
  rw [Pinned.out_length] at h
  rw [e]
  omega

theorem prefixed (eq : t.length=m) (ok : ThreeSAT.Witness (Pinned.out φ).encode v) :
    ThreeSAT.Witness (body m φ).encode (t++v) := by
  obtain ⟨⟨g,e,size,hit⟩,_⟩ := ok
  have same := CNF.encode_injective e
  subst g
  refine ⟨⟨_,rfl,?_,?_⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr
    ((Pinned.shape φ).mapVar _)⟩
  · rw [List.length_append,eq];have := room m φ;omega
  · rw [body,CNF.eval_mapVar_eq (t++v) v (·+m) _]
    · exact hit
    · intro c _ l _
      rw [Assignment.get,Assignment.get,List.getElem?_append_right (by omega),
        eq,Nat.add_sub_cancel]

theorem trivial_yes (x : Word) (eq : t.length=m) :
    ThreeSAT.Witness (board m x) (t++Pinned.easy) := by
  obtain ⟨φ,e,three,_⟩ := source m x
  rw [e]
  exact prefixed eq (Pinned.constant_ok φ three)

theorem hidden_yes (m : ℕ) (hit : x ∈ SAT.language) (eq : t.length=m) :
    ∃ z : Word, ThreeSAT.Witness (board m x) (t++(PanelFormula.candidate Pinned.switch++z)) := by
  obtain ⟨φ,e,_,ok⟩ := source m x
  obtain ⟨v,sat,z,rfl⟩ := Pinned.reopened φ (ok.mp hit)
  rw [e]
  exact ⟨z,prefixed eq sat⟩

def hidden (m : ℕ) (y v : Word) := live y v ∧ Assignment.get (payload v) (6+m)=false

theorem sound (h : hidden m (board m x) v) : x ∈ SAT.language := by
  obtain ⟨φ,e,_,ok⟩ := source m x
  apply ok.mpr
  have sat := (Loop.positive h.1).2
  rw [Thread.verifies,e] at sat
  obtain ⟨⟨g,code,_,yes⟩,_⟩ := sat
  have same := CNF.encode_injective code
  subst g
  rw [← CNF.evalTotal_get_internal,body,TapeCuts.eval_shift,Pinned.out_eval] at yes
  have input := CNF.evalTotal_to3Aux_sound_internal _ (Pinned.counter φ) (Pinned.gated φ) yes
  have branch := (Pinned.semantics _ _).mp input
  have no : TapeCuts.skip m (Assignment.get (payload v)) 6≠true := by
    change Assignment.get (payload v) (6+m)≠true
    rw [h.2];decide
  exact (CNF.satisfiable_iff_functionSatisfiable_internal _).mpr
    ⟨_,branch.2.2.2.resolve_left no⟩

theorem hidden_fp {n : Word → ℕ} {u v : Word → Word} (hn : UnaryFn n)
    (hu : u ∈ FP) (hv : v ∈ FP) :
    FPPred (fun z => hidden (n z) (u z) (v z)) := by
  have tail := mem_FP_comp (drop_mem_FP hv (UnaryFn.const 1)) pairFst_mem_FP
  have b := FPPred.getBit tail ((UnaryFn.const 6).add hn)
  exact (Loop.live_fp hu hv).and (b.not.of_iff (fun _ => by
    simp only [Function.comp_apply,payload,Assignment.get,Bool.not_eq_true]))

end
end VerifierLift.Anchor
