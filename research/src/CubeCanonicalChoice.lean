import CubeCanonicalFaces
import CubeCanonicalRefute

/-! The same deterministic order handles semantic omissions too.
Canonicalization of the exception, the code and the test set all
coexist with the original forced two-cycle. -/
namespace KnotRoundTrip.Next.Saturation.Canonical
open Complexity BarrierRoundTrip ReturnSearch
open Feedback.Native Semantic
open scoped Classical
noncomputable section
variable {q : Polynomial ℕ} {p x y c : W}

def language (q : Polynomial ℕ) := polyForallLang (testSize q) Semantic.judge
def choose (q : Polynomial ℕ) := first Coast.power (language q)

theorem unrolled (h : Drop.Contract q) :
    pair (pair p x) c∈language q ↔ allows p x c :=
  (mem_polyForallLang ..).trans (pair_iff h p x c)

theorem candidate (h : Drop.Contract q) :
    valid Coast.power (language q) (pair p x) c ↔ allows p x c := by
  rw [valid,unrolled h]
  refine ⟨And.right,fun g => ⟨?_,g⟩⟩
  rw [Coast.power,Polynomial.eval_pow,Polynomial.eval_X]
  exact g.1.trans (Nat.pow_le_pow_left (by rw [pair_length];omega : p.length≤(pair p x).length) _)

theorem solves (h : Drop.Contract q) : gives (choose q) := by
  rintro p x ⟨c,t⟩
  exact (candidate h).mp (valid_value ⟨c,(candidate h).mpr t⟩)

theorem transfer (eq : same p x y) (a : allows p y c) : allows p x c :=
  ⟨a.1,fun v w z => compose eq (a.2 _ w z)⟩

def consistentNames (F : W → W) :=
  ∀ p x y, same p x y → mandatory p x → F (pair p x)=F (pair p y)

theorem respects_names (h : Drop.Contract q) : consistentNames (choose q) := by
  intro p x y e need
  have old := solves h p x ((Semantic.exact _ _).mp need)
  symm
  exact restriction (fun c t => (unrolled h).mpr (transfer e ((unrolled h).mp t)))
    (fun c t => (candidate h).mpr (transfer e ((candidate h).mp t)))
    ((candidate h).mpr (transfer (reverse e) old))

theorem available (eq : Complexity.P=Complexity.NP) :
    ∃ F∈FP, gives F ∧ consistentNames F := by
  obtain ⟨q,h⟩ := Shore.contract
  have decide : language q ∈ Complexity.P := by
    have low : PiP 1 = Complexity.P := by rw [PiP,collapse_levels eq,complClass_P]
    rw [←low,PiP_one]
    exact ⟨_,_,Semantic.poly,rfl⟩
  exact ⟨choose q,fast eq Coast.power decide,solves h,respects_names h⟩

structure Regular (A F H R : W → W) : Prop where
  lists : A∈FP ∧ chooses A ∧ steady A
  codes : F∈FP ∧ gives F ∧ consistentNames F
  rows : R∈FP ∧ Crossing.contest R ∧ extensional R
  late : H∈FP ∧ Semantic.ready H

theorem obtain_all (eq : Complexity.P=Complexity.NP) :
    ∃ A F H R, Regular A F H R := by
  obtain ⟨A,f,a⟩ := normalized eq
  obtain ⟨F,g,b⟩ := available eq
  obtain ⟨R,l,d,k⟩ := normalized_reader eq
  obtain ⟨H,m,h⟩ := choose_late eq l d
  exact ⟨A,F,H,R,⟨⟨f,a⟩,⟨g,b⟩,⟨l,d,k⟩,m,h⟩⟩

end
end KnotRoundTrip.Next.Saturation.Canonical
