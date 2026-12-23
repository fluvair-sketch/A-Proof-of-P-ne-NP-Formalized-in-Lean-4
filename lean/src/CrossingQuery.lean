import CrossingJump

/-! A tester for the original code and remaining completion, conditioned only on a uniform bad-row selector. The final candidate is checked on the row selected from that candidate itself. The polynomial verifier then has a single public reduction to SAT. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open BarrierRoundTrip
variable {R : Bits → Bits} {b : ℕ}
def trial (R : Bits → Bits) (p c : Bits) :=
  pair (pair p c) (R (pair p c)) ∈ Shore.body
theorem actual_row (s : contest R) : trial R p c ↔ Full p c := by
  obtain ⟨q,h⟩ := Shore.contract
  constructor
  · intro t
    have d := h.domain p c _ t
    exact ⟨d,Classical.byContradiction fun a => ((s p d c).mp a).2 t⟩
  rintro ⟨u,v⟩
  by_cases k : (R (pair p c)).length=Shore.width p
  · exact v _ k
  exact h.off p c _ u k

def question (s : Bits) (b : ℕ) := pair s (List.replicate b true)
def problem : Language := {z | ∃ y c : Bits, consistent (pairFst z) y ∧
  c.length≤(pairSnd z).length ∧ Full y c}
def verify (R : Bits → Bits) : Language := {v |
  consistent (pairFst (pairFst v)) (pairFst (pairSnd v)) ∧
  (pairSnd (pairSnd v)).length≤(pairSnd (pairFst v)).length ∧
  trial R (pairFst (pairSnd v)) (pairSnd (pairSnd v))}

theorem checked (p : R∈FP) : verify R∈Complexity.P := by
  let s := pairFst ∘ pairFst
  let w := pairSnd ∘ pairFst
  let y := pairFst ∘ pairSnd
  let c := pairSnd ∘ pairSnd
  have a : s∈FP := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have l : w∈FP := mem_FP_comp pairFst_mem_FP pairSnd_mem_FP
  have d : y∈FP := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have e : c∈FP := mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP
  have actual := mem_FP_comp a pairSnd_mem_FP
  have m := FPPred.eq (UnaryFn.length d) (UnaryFn.length (mem_FP_comp a pairFst_mem_FP))
  have n := Board.eq_fp (take_mem_FP d (UnaryFn.length actual)) actual
  have k := FPPred.le (UnaryFn.length e) (UnaryFn.length l)
  have h := mem_FP_pair d e
  obtain ⟨_,g⟩ := Shore.contract
  have fast : FPPred (fun v => v∈Shore.body) := exists_decisionFn_of_mem_P g.cheap
  exact ((m.and n).and (k.and (fast.comp (mem_FP_pair h (mem_FP_comp h p))))).mem_P

theorem problem_np (p : R∈FP) (s : contest R) : problem∈Complexity.NP := by
  let q := Polynomial.C 3*Polynomial.X+Polynomial.C 2
  have eq : problem=polyExistsLang q (verify R) := by
    ext z
    simp only [problem,Set.mem_ofPred_eq,mem_polyExistsLang,verify,pairFst_pair,pairSnd_pair,
      actual_row s,q,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X]
    constructor
    · rintro ⟨y,c,a,l,h⟩
      refine ⟨pair y c,?_,by simp only [pairFst_pair,pairSnd_pair];exact ⟨a,l,h⟩⟩
      have x := a.1.trans_le ((pairFst_length_le (pairFst z)).trans (pairFst_length_le z))
      have t := l.trans (pairSnd_length_le z)
      rw [pair_length];omega
    rintro ⟨_,_,a,b,c⟩;exact ⟨_,_,a,b,c⟩
  rw [eq]
  exact exists_bound _ (checked p)

theorem spectrum (M : TM j) (x : Bits) (t b : ℕ) :
    question (state M x t) b∈problem ↔ feasible M x t b := by
  simp only [problem,question,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,
    List.length_replicate,live,feasible]
  exact ⟨fun ⟨y,c,⟨e,v⟩,u,p⟩ => ⟨y,e,v,c,p,u⟩,fun ⟨y,e,v,c,p,u⟩ => ⟨y,c,⟨e,v⟩,u,p⟩⟩
theorem bound (h : Full x c) :
    question (state M x t) b∈problem ↔ price M x t≤b := by
  rw [spectrum]
  refine ⟨smaller,fun r => ?_⟩
  obtain ⟨y,a,v,u,p,l⟩ := paid h M t
  exact ⟨y,a,v,u,p,l.trans r⟩
theorem reduces (p : R∈FP) (s : contest R) :
    ∃ f∈FP, ∀ z, z∈problem ↔ f z∈SAT.language :=
  SAT.NPHard_language _ (problem_np p s)

end
end KnotRoundTrip.Next.Crossing
