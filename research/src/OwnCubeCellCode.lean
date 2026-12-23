import OwnCubeCell

/-! The actual fixed-width address strings can be printed in FP.
The start delimiter of Stack.decode is included explicitly. This
accounts for preparing the two strings before evaluating a cell. -/
namespace CoastlineQ.Own.Cube.Public
open Complexity Complexity.Cobham
open KnotRoundTrip.Next Feedback.Native
open Weave.OddCube Weave.Cauchy
open BarrierRoundTrip
open scoped Classical
noncomputable section

def spell (n : ℕ) (v : W) := List.replicate (n-v.length) false ++ true::v

theorem spell_fp {n : W → ℕ} {F : W → W} (hn : UnaryFn n) (hF : F∈FP) :
    (fun p => spell (n p) (F p))∈FP :=
  Cobham.appendFn_mem_FP ((hn.sub (UnaryFn.length hF)).replicate_mem_FP false)
    (Cobham.appendFn_mem_FP (constFn_mem_FP [true]) hF)

theorem spelled {v : W} {n : ℕ} (fee : v.length≤n) :
    ∃ a : ProjectedDensity.Witness (n+1), List.ofFn a=spell n v ∧ Stack.decode a=v := by
  have pack (k : ℕ) (w : W) (l : w.length=k) :
      ∃ a : ProjectedDensity.Witness k, List.ofFn a=w := by
    subst k
    exact ⟨w.get,List.ofFn_get _⟩
  obtain ⟨a,e⟩ := pack (n+1) (spell n v) (by simp [spell];omega)
  have strip (i : ℕ) :
      ((List.replicate i false ++ true::v).dropWhile (fun x => !x)).tail=v := by
    induction i with
    | zero => rfl
    | succ j ih => rw [List.replicate_succ];exact ih
  exact ⟨a,e,by rw [Stack.decode,e,spell,strip]⟩

private theorem poly (q : Polynomial ℕ) {n : W → ℕ} (hn : UnaryFn n) :
    UnaryFn (fun x => q.eval (n x)) := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => exact (hp.add hq).of_eq (fun x => by simp)
  | monomial i d => exact ((UnaryFn.const d).mul (hn.pow_const i)).of_eq (fun x => by simp)

def outerWord (F : W → W) (p : W) :=
  spell (((Polynomial.X : Polynomial ℕ)^3).eval p.length) (F p)
def innerWord (q : Polynomial ℕ) (G : W → W) (p : W) :=
  spell (Stack.width (Polynomial.X^3) q p) (G p)

theorem outer_fp {F : W → W} (h : F∈FP) : outerWord F∈FP :=
  spell_fp (poly (Polynomial.X^3) (UnaryFn.length id_mem_FP)) h

theorem inner_fp (q : Polynomial ℕ) {G : W → W} (h : G∈FP) : innerWord q G∈FP := by
  have n := UnaryFn.length id_mem_FP
  have width := (((UnaryFn.const 2).mul n).add (UnaryFn.const 2)).add (poly (Polynomial.X^3) n)
  exact spell_fp (poly q width) h

def Located (F G : W → W) (q : Polynomial ℕ) (p : W) :=
  ∃ a : outer p, ∃ w : inner q p,
    List.ofFn a = outerWord F p ∧ List.ofFn w = innerWord q G p ∧
    Stack.decode a=F p ∧ Stack.decode w=G p ∧
    ∀ k : Corner,
      ProjectedDensity.project (Stack.explicit (Polynomial.X^3) q (rules k) p a)=matrix k q p (F p) ∧
      (fun i j => Stack.explicit (Polynomial.X^3) q (rules k) p a i j w)=matrix k q p (F p) ∧
      (Stack.explicit (Polynomial.X^3) q (rules k) p a k k w=false ↔ p∈Shore.Q)

theorem printed {R F : W → W} {q : Polynomial ℕ}
    (valid : ∀ p, (F p).length≤p.length^3 ∧
      (p∈Shore.Q ↔ Coast.Eligible Shore.dom Shore.body Shore.width p (F p)))
    (audit : Crossing.contest R)
    (contract : Coast.Contract Shore.dom Shore.body Shore.width q) (p : W) :
    Located F (selected R F) q p := by
  obtain ⟨fee,ok⟩ := valid p
  have cap : (F p).length≤((Polynomial.X : Polynomial ℕ)^3).eval p.length := by
    simpa only [Polynomial.eval_pow,Polynomial.eval_X] using fee
  have room : (selected R F p).length≤Stack.width (Polynomial.X^3) q p :=
    (row_bound contract R p (F p)).trans
      (polynomial_eval_mono_nat q (by rw [pair_length];omega))
  obtain ⟨a,strA,ha⟩ := spelled cap
  obtain ⟨w,strW,hw⟩ := spelled room
  exact ⟨a,w,strA,strW,ha,hw,fun k => ⟨by rw [project_at,ha],common_row k contract audit ha hw,
    read_cell k contract audit p fee ok ha hw⟩⟩

theorem locator_fp (collapse : Complexity.P=Complexity.NP) :
    ∃ F∈FP, outerWord F∈FP ∧
    (∀ p, (F p).length≤p.length^3 ∧
      (p∈Shore.Q ↔ Coast.Eligible Shore.dom Shore.body Shore.width p (F p))) ∧
    ∀ R∈FP, Crossing.contest R →
      selected R F∈FP ∧ (∀ p, (selected R F p).length≤Shore.width p) ∧
      ∀ q : Polynomial ℕ, Coast.Contract Shore.dom Shore.body Shore.width q →
        innerWord q (selected R F)∈FP ∧ ∀ p, Located F (selected R F) q p := by
  obtain ⟨F,hf,valid⟩ := selector collapse
  refine ⟨F,hf,outer_fp hf,valid,fun R hr audit => ?_⟩
  have hg := selected_fp hr hf
  exact ⟨hg,selected_width R F,fun q contract => ⟨inner_fp q hg,printed valid audit contract⟩⟩

end
end CoastlineQ.Own.Cube.Public
#print axioms CoastlineQ.Own.Cube.Public.outer_fp
#print axioms CoastlineQ.Own.Cube.Public.inner_fp
#print axioms CoastlineQ.Own.Cube.Public.printed
#print axioms CoastlineQ.Own.Cube.Public.locator_fp
