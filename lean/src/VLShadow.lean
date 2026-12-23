import VLEasyCube

/-!
For each legal 3-CNF there exists a word only 15L+14 bits long in
the P control with exactly the same candidate slices, up to repeated
addresses. All such addresses are obtained by one fixed truncation.
The nonuniform hint is explicitly quantified, never assumed computable.
-/
namespace VerifierLift.Control
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word Domain)
variable {φ : CNF}

def matchesTable (x y : Word) :=
  x.length ≤ y.length ∧ ∀ w : Word, w.length ≤ y.length+1 →
    (allow y w ↔ ThreeSAT.Witness x (w.take (x.length+1)))

def padded (x w : Word) := (w ++ List.replicate (x.length+1) false).take (x.length+1)

theorem pad_len (x w : Word) : (padded x w).length = x.length+1 := by
  simp [padded,List.length_take]

theorem wrap (φ : CNF) (w : Word) :
    (label (padded φ.encode w) φ).length = 15*φ.encode.length+14 := by
  rw [total_len,pad_len]
  omega

theorem truncate (legal : φ.Is3CNF) (w : Word) :
    ThreeSAT.Witness φ.encode (w.take (φ.encode.length+1)) ↔ CNF.eval w φ = true := by
  have le := Nat.lt_succ_of_le φ.maxVar_le_encode_length
  have eq := CNF.eval_take w φ _ le
  constructor
  · rintro ⟨⟨ψ,p,_,sat⟩,_⟩
    have e := CNF.encode_injective p
    subst ψ
    exact eq.symm.trans sat
  · intro ok
    exact ⟨⟨φ,rfl,by simp,eq.trans ok⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr legal⟩

theorem clipped (legal : φ.Is3CNF) (h w : Word)
    (size : w.length ≤ (label h φ).length + 1) :
    ThreeSAT.Witness (label h φ) w ↔ ThreeSAT.Witness φ.encode (w.take (φ.encode.length+1)) := by
  rw [witness_iff legal,truncate legal,and_iff_right size]

theorem read_prefix (φ : CNF) (h : Word) :
    (read (label h φ) 0).take h.length = h := by
  have le : h.length ≤ (read (label h φ) 0).length := by
    simp only [read,List.length_map,List.length_range,total_len]
    omega
  apply List.ext_getElem
  · rw [List.length_take,min_eq_left le]
  intro i _ hi
  have e := reading [] h [] φ hi
  simp only [List.length_nil,List.nil_append,List.append_nil] at e
  rw [List.getElem_take]
  simpa only [Assignment.get,List.getElem?_eq_getElem (hi.trans_le le),
    List.getElem?_eq_getElem hi,Option.getD_some] using e

theorem tag_success (legal : φ.Is3CNF) {w : Word} (ok : ThreeSAT.Witness φ.encode w) :
    label (padded φ.encode w) φ ∈ easy := by
  let h := padded φ.encode w
  let z := label h φ
  have valid : CNF.eval w φ = true := by
    obtain ⟨⟨ψ,p,_,sat⟩,_⟩ := ok
    have e := CNF.encode_injective p
    subst ψ
    exact sat
  have truth : CNF.eval h φ = true := by
    unfold h
    rw [padded,
      CNF.eval_take _ _ _ (Nat.lt_succ_of_le φ.maxVar_le_encode_length),
      CNF.eval_append_replicate_false,valid]
  have eq : (read z 0).take (φ.encode.length+1) = h := by
    have length : h.length = φ.encode.length+1 := pad_len _ _
    rw [← length]
    exact read_prefix _ _
  apply success (i:=0) (Nat.zero_le _)
  apply (witness_iff legal _ _).mpr
  refine ⟨by simp [read],?_⟩
  change CNF.eval (read z 0) φ = true
  rw [← CNF.eval_take _ _ _ (Nat.lt_succ_of_le φ.maxVar_le_encode_length),eq,truth]

theorem hint_copies (legal : φ.Is3CNF) (w : Word)
    (hit : φ.encode ∈ ThreeSAT.language → ThreeSAT.Witness φ.encode w) :
    matchesTable φ.encode (label (padded φ.encode w) φ) := by
  refine ⟨by rw [wrap]; omega,fun u len => ?_⟩
  rw [← clipped legal _ _ len]
  refine ⟨And.right,fun h => ⟨?_,h⟩⟩
  exact tag_success legal (hit ((ThreeSAT.mem_language_iff_witness _).mpr
    ⟨_,(clipped legal _ _ len).mp h⟩))

theorem pointwise (legal : φ.Is3CNF) :
    ∃ y : Word, y.length = 15*φ.encode.length+14 ∧ matchesTable φ.encode y := by
  by_cases yes : φ.encode ∈ ThreeSAT.language
  · obtain ⟨w,ok⟩ := (ThreeSAT.mem_language_iff_witness _).mp yes
    exact ⟨_,wrap φ w,hint_copies legal w (fun _ => ok)⟩
  · exact ⟨_,wrap φ [],hint_copies legal [] (fun h => (yes h).elim)⟩

def cut (x y : Word) (w : Domain y) : Domain x :=
  ⟨w.val.take (x.length+1),mem_keySet.mpr ⟨by simp,trivial⟩⟩

def includeWord {x y : Word} (h : x.length ≤ y.length) (w : Domain x) : Domain y :=
  ⟨w.val,mem_keySet.mpr ⟨((mem_keySet.mp w.property).1.trans (Nat.succ_le_succ h)),trivial⟩⟩

theorem retract {x y : Word} (h : matchesTable x y) :
    Function.LeftInverse (cut x y) (includeWord h.1) ∧
    ∀ z, tensor (feasible y) z = Source.allSlices x (Sum.map id (cut x y) z) := by
  constructor
  · intro w
    exact Subtype.ext (List.take_of_length_le (mem_keySet.mp w.property).1)
  · rintro ((_ | _)|w)
    · rfl
    · rfl
    · have eq : feasible y w ↔ Source.verify x (cut x y w) := h.2 w.val (mem_keySet.mp w.property).1
      by_cases a : feasible y w
      · simp [tensor,Source.allSlices,a,eq.mp a]
      · simp [tensor,Source.allSlices,a,mt eq.mpr a]

theorem answers {x y : Word} (h : matchesTable x y) : x ∈ ThreeSAT.language ↔ y ∈ easy := by
  constructor
  · intro sat
    obtain ⟨w,hw⟩ := (ThreeSAT.mem_language_iff_witness x).mp sat
    have short := ThreeSAT.witness_length_le _ _ hw
    exact ((h.2 w (short.trans (Nat.succ_le_succ h.1))).mpr
      (by rw [List.take_of_length_le short];exact hw)).1
  · intro ok
    have valid : ThreeSAT.Witness y (guess y) := ok
    exact (ThreeSAT.mem_language_iff_witness x).mpr
      ⟨_,(h.2 _ (ThreeSAT.witness_length_le _ _ valid)).mp ⟨ok,valid⟩⟩

end
end VerifierLift.Control
