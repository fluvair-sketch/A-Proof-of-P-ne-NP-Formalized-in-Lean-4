import CubeSemanticContact

/-! Two exceptional semantic classes suffice.  Supply a page, two row
names and the next challenge.  There is no list of the other checks.
The exchange law holds for ANY repair meeting this two-class contract,
not just for the particular bounded-time witness constructed below. -/
namespace KnotRoundTrip.Next.Saturation.Semantic
open Complexity BarrierRoundTrip Feedback.Native Drop
open scoped Classical
noncomputable section
variable {p x y z c u : W} {F R a : W → W} {q : Polynomial ℕ}

def port (p x z r : W) := pair (pair p x) (pair z r)
def extraOnly (p x z c : W) :=
  c.length≤p.length^3 ∧ ∀ y : W, y.length=Shore.width p → ¬demand p c y →
    same p x y ∨ same p z y

def answers (p x z : W) (a : W → W) :=
  ∀ r : W, r.length=Shore.width p → extraOnly p x z (a r) ∧ demand p (a r) r

def step (p : W) (a R : W → W) (r : W) := defend R p (a r)
def twin (p x z r : W) := same p x r ∨ same p z r

def choose (F : W → W) (s : W) :=
  let left := pairFst s
  let right := pairSnd s
  if demand (pairFst left) (F left) (pairSnd right) then F left
  else F (pair (pairFst left) (pairFst right))

theorem algorithm (fp : F∈FP) : choose F∈FP := by
  obtain ⟨_,h⟩ := Shore.contract
  have check : FPPred (fun x => x∈Shore.body) := exists_decisionFn_of_mem_P h.cheap
  have left := mem_FP_comp pairFst_mem_FP fp
  have page := mem_FP_comp pairFst_mem_FP pairFst_mem_FP
  have right := mem_FP_comp pairSnd_mem_FP pairFst_mem_FP
  have test := check.comp (mem_FP_pair (mem_FP_pair page left)
    (mem_FP_comp pairSnd_mem_FP pairSnd_mem_FP))
  exact test.ite_mem_FP left (mem_FP_comp (mem_FP_pair page right) fp)

theorem works (program : gives F) (first : mandatory p x)
    (other : mandatory p z) (apart : ¬same p x z) :
    answers p x z (fun r => choose F (port p x z r)) := by
  have l := program p x ((exact _ _).mp first)
  have k := program p z ((exact _ _).mp other)
  intro r width
  simp only [choose,port,pairFst_pair,pairSnd_pair]
  split
  · rename_i hit
    exact ⟨⟨l.1,fun y len b => Or.inl (l.2 _ len b)⟩,hit⟩
  rename_i bad
  refine ⟨⟨k.1,fun y len b => Or.inr (k.2 _ len b)⟩,?_⟩
  exact Classical.byContradiction fun miss =>
    apart (compose (l.2 r width bad) (reverse (k.2 r width miss)))

theorem uniform_flip (e : Complexity.P=Complexity.NP) :
    ∃ A∈FP, ∀ p x z, mandatory p x → mandatory p z → ¬same p x z →
      answers p x z (fun r => A (port p x z r)) := by
  obtain ⟨F,fp,u⟩ := uniform e
  exact ⟨_,algorithm fp,fun _ _ _ => works u⟩

theorem move (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (program : answers p x z a) (audit : Crossing.contest R)
    (width : u.length=Shore.width p) :
    let y := step p a R u
    y.length=Shore.width p ∧ twin p x z y ∧ ¬same p u y ∧
      demand p (a u) u ∧ ¬demand p (a u) y := by
  obtain ⟨keep,pass⟩ := program _ width
  have fail := (audit p valid (a u)).mp
    (fun g => no ((Shore.original _).mpr ⟨valid,_,keep.1,g⟩))
  exact ⟨fail.1,keep.2 _ fail.1 fail.2,
    fun sameness => fail.2 ((sameness _ keep.1).mp pass),pass,fail.2⟩

theorem involution (valid : p∈Shore.dom) (no : p∉Shore.Q)
    (program : answers p x z a) (audit : Crossing.contest R)
    (width : u.length=Shore.width p) (lane : twin p x z u) :
    let y := step p a R u
    let v := step p a R y
    ¬same p u y ∧ same p u v ∧ (same p x y ↔ ¬same p x u) := by
  obtain ⟨w,t,ne,_⟩ := move valid no program audit width
  obtain ⟨_,s,n,_⟩ := move valid no program audit w
  refine ⟨ne,?_,fun a b => ne (compose (reverse b) a),?_⟩
  · rcases lane with i|i <;> rcases t with j|j <;> rcases s with k|k <;>
      first | exact compose (reverse i) k |
        exact (ne (compose (reverse i) j)).elim | exact (n (compose (reverse j) k)).elim
  intro notX
  have zU := lane.resolve_left notX
  exact t.resolve_right (fun zV => ne (compose (reverse zU) zV))

end
end KnotRoundTrip.Next.Saturation.Semantic
