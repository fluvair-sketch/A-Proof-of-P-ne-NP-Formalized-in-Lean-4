import ArmWidth
import NFast

/-! The common rule that meets the exponential cost on the free
board and the weight-labelled rule that meets the positive optimum
are both checked by one uniform program each, across all dimensions.
Only the unary dimension, optional report and proposed address are read. -/
namespace KnotRoundTrip.Next.Arms
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (Public)
open Register (Gate)
open Fan (Block longSize)
open scoped Classical
noncomputable section

def parse (n : ℕ) (a : W) := ((Shores.payload a).drop 1).take n
def printCode (n : ℕ) (v : W) :=
  Shape.encode (2*longSize n+6) (true::(v++List.replicate (longSize n-n) true))
def valid (n : ℕ) (a : W) :=
  (parse n a).length=n ∧ printCode n (parse n a)=a
def weight (v : W) :=
  ((Finset.range v.length).filter (fun j => Assignment.get v j=true)).card

theorem code {n : ℕ} (u : Block n) : printCode n (List.ofFn u)=Fan.code u := by
  have len : 2*longSize n+6=2*(n+1+Fan.rest n)+4 := by
    rw [(Fan.room n).1];omega
  rw [printCode,len,Fan.code,Fan.column,Fan.fill,List.ofFn_succ]
  simp only [Fan.aug,Fin.cons_zero,List.cons_append];rfl

theorem restore {n : ℕ} (u : Block n) : parse n (Fan.code u)=List.ofFn u := by
  rw [←code,parse,printCode,Shape.decoded,List.drop_succ_cons,List.drop_zero,
    List.take_append_of_le_length (by rw [List.length_ofFn]),List.take_of_length_le
      (by rw [List.length_ofFn])]

theorem weight_on {n : ℕ} (u : Block n) : weight (List.ofFn u)=levels u := by
  have e : (Finset.range n).filter (fun j => Assignment.get (List.ofFn u) j=true)=
      (support u).image Fin.val := by
    ext i
    rw [Finset.mem_filter,Finset.mem_range,Finset.mem_image]
    by_cases l : i<n
    · constructor
      · intro h
        exact ⟨⟨i,l⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          simpa [Assignment.get,l] using h.2⟩,rfl⟩
      rintro ⟨j,h,rfl⟩
      exact ⟨j.isLt,by simpa [Assignment.get] using (Finset.mem_filter.mp h).2⟩
    exact iff_of_false (fun h => l h.1) (fun ⟨j,_,t⟩ => l (t ▸ j.isLt))
  rw [weight,List.length_ofFn,e,Finset.card_image_of_injective _ Fin.val_injective];rfl

theorem recognized (n : ℕ) (a : W) : valid n a ↔ ∃ u : Block n, Fan.code u=a := by
  constructor
  · rintro ⟨e,w⟩
    let u : Block n := fun i => (parse n a)[i.val]'(by rw [e];exact i.isLt)
    have eq : List.ofFn u=parse n a := by
      refine List.ext_getElem (by rw [List.length_ofFn,e]) ?_
      intro i _ _;rw [List.getElem_ofFn]
    exact ⟨u,by rw [←code,eq,w]⟩
  rintro ⟨u,rfl⟩
  rw [valid,restore,List.length_ofFn,code];exact ⟨rfl,rfl⟩

theorem long_fp {n : W → ℕ} (p : UnaryFn n) : UnaryFn (fun z => longSize (n z)) :=
  ((((UnaryFn.const 120).mul (p.pow_const 3)).add ((UnaryFn.const 980).mul (p.pow_const 2))).add
    ((UnaryFn.const 884).mul p)).add (UnaryFn.const 204)
theorem parse_fp {n : W → ℕ} {a : W → W} (p : UnaryFn n) (q : a∈FP) :
    (fun z => parse (n z) (a z))∈FP := by
  have t := take_mem_FP (drop_mem_FP (mem_FP_comp q Shape.payload_fp) (UnaryFn.const 1)) p
  exact t
theorem valid_fp {n : W → ℕ} {a : W → W} (p : UnaryFn n) (q : a∈FP) :
    FPPred (fun z => valid (n z) (a z)) := by
  have t := parse_fp p q
  have l := long_fp p
  have v := Carrier.address_fp (l.replicate_mem_FP true)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true])
      (Cobham.appendFn_mem_FP t ((l.sub p).replicate_mem_FP true)))
  refine ((FPPred.eq (UnaryFn.length t) p).and (Board.eq_fp v q)).of_iff fun z => ?_
  simp only [valid,printCode,Shores.span,List.length_replicate,List.cons_append,List.nil_append]

theorem weight_fp {a : W → W} (f : a∈FP) : UnaryFn (fun z => weight (a z)) := by
  have p := FPPred.getBit (mem_FP_comp pairFst_mem_FP f) UnaryFn.index
  exact ((UnaryFn.length f).count p).of_eq fun z => by
    unfold weight
    apply congrArg Finset.card
    ext i
    rw [Finset.mem_filter,Finset.mem_filter]
    simp only [pairFst_pair,pairSnd_pair,Function.comp_apply,List.length_replicate,Assignment.get]

def blind : Gate := fun m a => decide (valid m.length a)
def tagged : Gate := fun m a =>
  decide (valid (pairFst m).length a ∧ weight (parse (pairFst m).length a)=(pairSnd m).length)

theorem public_blind : Public blind :=
  (valid_fp (UnaryFn.length pairFst_mem_FP) pairSnd_mem_FP).of_iff
    fun _ => decide_eq_true_iff.symm
theorem public_tagged : Public tagged := by
  have n := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairFst_mem_FP)
  have r := UnaryFn.length (mem_FP_comp pairFst_mem_FP pairSnd_mem_FP)
  exact ((valid_fp n pairSnd_mem_FP).and
    (FPPred.eq (weight_fp (parse_fp n pairSnd_mem_FP)) r)).of_iff fun _ => decide_eq_true_iff.symm

theorem blind_exact (n : ℕ) :
    blind (List.replicate n true) = optimum (@single n) () := by
  funext a
  simp only [blind,List.length_replicate,optimum]
  apply decide_eq_decide.mpr
  rw [recognized]
  simp

theorem tag_exact (n : ℕ) (r : Fin (n+1)) :
    tagged (pair (List.replicate n true) (List.replicate r.val true)) = optimum (@rank n) r := by
  funext a
  simp only [tagged,pairFst_pair,pairSnd_pair,List.length_replicate,optimum]
  apply decide_eq_decide.mpr
  rw [recognized]
  constructor
  · rintro ⟨⟨u,rfl⟩,e⟩
    rw [restore,weight_on] at e
    exact ⟨u,Fin.ext e,rfl⟩
  rintro ⟨u,h,rfl⟩
  exact ⟨⟨_,rfl⟩,by rw [restore,weight_on];exact congrArg Fin.val h⟩
end
end KnotRoundTrip.Next.Arms
