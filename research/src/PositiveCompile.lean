import PositiveProblem

/-! Both positive presentations, both sides and both internal tags
on ONE public formula per source. Each fixed port is named without
knowing the solution, the exceptional address, or the other answers.
The logical witness b and a Tseitin/tableau extension are different
objects. The compiler preserves existence for every named port. -/
namespace BarrierRoundTrip.Positive
open Complexity
open Thread (candidate best leading)
open Stars (W vertex live)
open Shores (SAT3 span side repeated)
open scoped Classical
noncomputable section

theorem test {x a b : W → W} {need : W → Prop} (fx : x ∈ FP) (fa : a ∈ FP)
    (fb : b ∈ FP) (quick : FPPred need) :
    FPPred (fun z => witness (x z) (a z) (b z) ∧ (need z → a z < b z)) := by
  have len := FPPred.eq (UnaryFn.length fa) (Shores.span_fp.comp fx)
  have valid := Thread.candidate_fp fx fb
  have lt := Thread.leading_fp fa fb
  have same := Board.eq_fp fa fb
  apply (len.and (valid.and (lt.or (same.and quick.not)))).of_iff
  intro z
  constructor
  · rintro ⟨sz,c,h|⟨eq,no⟩⟩
    · have l := (Thread.leading_iff _ _ (sz.trans c.1.symm)).mp h
      exact ⟨⟨sz,c,l.le⟩,fun _ => l⟩
    · exact ⟨⟨sz,c,eq.le⟩,fun ask => (no ask).elim⟩
  · rintro ⟨⟨sz,c,le⟩,extra⟩
    refine ⟨sz,c,?_⟩
    rcases le.eq_or_lt with eq|l
    · exact Or.inr ⟨eq,fun ask => (not_lt_of_ge eq.ge) (extra ask)⟩
    · exact Or.inl ((Thread.leading_iff _ _ (sz.trans c.1.symm)).mpr l)

theorem witness_fp {x a b : W → W} (fx : x ∈ FP) (fa : a ∈ FP) (fb : b ∈ FP) :
    FPPred (fun z => witness (x z) (a z) (b z)) := by
  exact (test fx fa fb (FPPred.const False)).of_iff (fun _ => by simp)

theorem bound {x a b : W} (ok : witness x a b) {z : W} (le : x.length ≤ z.length) :
    b.length ≤ Thread.radius.eval z.length := by
  rw [ok.2.1.1,span,Thread.radius,Polynomial.eval_add,Polynomial.eval_mul,
    Polynomial.eval_C,Polynomial.eval_X,Polynomial.eval_C]
  omega

theorem upper : task ∈ NP := by
  let V : Language := {t | witness (pairFst (pairFst t)) (pairSnd (pairFst t)) (pairSnd t)}
  have quick : V ∈ P := FPPred.mem_P (witness_fp (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
    (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP) pairSnd_mem_FP)
  have e : task = polyExistsLang Thread.radius V := by
    ext z
    simp only [task,yes,Set.mem_ofPred_eq,mem_polyExistsLang,V,pairFst_pair,pairSnd_pair]
    exact ⟨fun ⟨b,h⟩ => ⟨b,bound h (pairFst_length_le z),h⟩,
      fun ⟨b,_,h⟩ => ⟨b,h⟩⟩
  rw [e];exact exists_bound _ quick

def threshold (x : W) := Thread.flip (repeated x false)

theorem at_threshold (x : W) : yes x (threshold x) ↔ x ∈ SAT3 := by
  constructor
  · rintro ⟨b,sz,c,le⟩
    by_contra miss
    have zero := (Thread.zero_case miss).2 b c
    have eq := le.trans zero
    have pos : 0<(repeated x false).length := by rw [repeated,List.length_replicate,span];omega
    have number : side (threshold x)=true := by
      rw [threshold,Thread.side_flip pos,Shores.repeated_side];rfl
    exact not_lt_of_ge eq (Thread.preferred (Shores.repeated_side _ _) number (sz ▸ pos))
  · intro sat
    obtain ⟨b,c,lt⟩ := Thread.above_zero sat
    exact ⟨b,(Thread.len_flip _).trans List.length_replicate,c,lt.le⟩

theorem complete : NPComplete task := by
  have fp : threshold ∈ FP := mem_FP_comp (Shores.repeated_fp false) Thread.public_flip
  refine ⟨upper,SAT.ThreeSAT.NPHard_language.of_reduction
    ⟨_,mem_FP_pair id_mem_FP fp,fun x => ?_⟩⟩
  simpa only [task,Set.mem_ofPred_eq,id_eq,pairFst_pair,pairSnd_pair] using (at_threshold x).symm

def port (strict s t : Bool) (a : W) := strict::false::s::t::a
def req (p : W) := (side p && side (p.drop 2) && side (p.drop 3))=true
def valid (p : W) := ¬side (p.drop 1)=true
def verify (x p b : W) :=
  valid p ∧ witness x (p.drop 4) b ∧ (req p → p.drop 4 < b)
def check : Language := {z | verify (pairFst (pairFst z)) (pairSnd (pairFst z)) (pairSnd z)}
def branches : Language := polyExistsLang Thread.radius check

theorem check_p : check ∈ P := by
  have x := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have p := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have flag (j : ℕ) := Shores.side_fp (drop_mem_FP p (UnaryFn.const j))
  have need : FPPred (fun z => req (pairSnd (pairFst z))) :=
    (((Shores.side_fp p).and (flag 2)).and (flag 3)).of_iff
      (fun _ => by simp only [req,Bool.and_eq_true,Function.comp_apply])
  exact FPPred.mem_P ((flag 1).not.and (test x
    (drop_mem_FP p (UnaryFn.const 4)) pairSnd_mem_FP need))

theorem branch_at (x a : W) (d s t : Bool) :
    pair x (port d s t a) ∈ branches ↔ active d x a s t := by
  simp only [branches,mem_polyExistsLang,check,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  have eq (b : W) : verify x (port d s t a) b ↔ admits d x a s t b := by
    exact and_iff_right (show valid (port d s t a) from Bool.false_ne_true)
  simp_rw [eq]
  exact ⟨fun ⟨b,_,ok⟩ => ⟨b,ok⟩,fun ⟨b,p⟩ =>
    ⟨b,bound p.1 (by rw [pair_length];omega),p⟩⟩

def compiled (x y : W) := Shores.linked y ∧
  (∀ a, vertex y a ↔ a.length=span x+4) ∧
  ∀ a, a.length=span x → ∀ d s t,
    live y (port d s t a) ↔ active d x a s t

theorem named (d s t : Bool) : port d s t ∈ FP :=
  Cobham.appendFn_mem_FP (constFn_mem_FP [d,false,s,t]) id_mem_FP

theorem build : ∃ g ∈ FP, ∀ x, compiled x (g x) := by
  have np : branches ∈ NP := exists_bound Thread.radius check_p
  have wide : UnaryFn (fun x => span x+4) := Shores.span_fp.add (UnaryFn.const 4)
  obtain ⟨g,fp,all⟩ := Shores.free_family np wide (fun x => by omega)
    (fun x => by unfold span;omega)
  refine ⟨g,fp,fun x => ⟨(all x).1,(all x).2.1,fun a le d s t => ?_⟩⟩
  have p : vertex (g x) (port d s t a) := ((all x).2.1 _).mpr (by simp [port,le])
  exact ((all x).2.2 _ p).trans (branch_at _ _ _ _ _)
end
end BarrierRoundTrip.Positive
#print axioms BarrierRoundTrip.Positive.witness_fp
#print axioms BarrierRoundTrip.Positive.at_threshold
#print axioms BarrierRoundTrip.Positive.complete
#print axioms BarrierRoundTrip.Positive.check_p
#print axioms BarrierRoundTrip.Positive.build
