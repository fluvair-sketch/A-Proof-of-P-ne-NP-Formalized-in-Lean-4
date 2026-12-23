import SparseInput

/-! The full input, the user's working memory, the query tape,
the output tape, and a parameter for the oracle. This simulator
does not limit the number of queries or their adaptive order. -/
namespace KnotRoundTrip.Next.Sparse
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
variable {r : ℕ} {Q : Type} [Fintype Q]

def stateCode (q : Q) := rule ((Fintype.equivFin Q) q).val
theorem state_inj : Function.Injective (stateCode : Q → W) := by
  intro a b h
  have t := congrArg List.length h
  simp only [stateCode,rule,List.length_replicate] at t
  exact (Fintype.equivFin _).injective (Fin.ext t)

def frame (d : ℕ) (x : OracleCfg r Q) :=
  pair (rule d) (pair (stateCode x.state)
    (pair (block d x.input) (pair (block d x.query)
      (pair (block d x.output) (bundle (fun i => block d (x.work i)))))))

def inRange (d : ℕ) (x : OracleCfg r Q) :=
  x.input.head < d ∧ x.query.head < d ∧ x.output.head < d ∧
    ∀ i, (x.work i).head < d

variable {X : Type} {e : X → W} {d : X → ℕ} {f : X → OracleCfg r Q}

structure Named (e : X → W) (d : X → ℕ) (f : X → OracleCfg r Q) : Prop where
  width : counts e d
  state : emits e (fun x => stateCode (f x).state)
  orig : coded e d (fun x => (f x).input)
  query : coded e d (fun x => (f x).query)
  out : coded e d (fun x => (f x).output)
  work : ∀ i, coded e d (fun x => (f x).work i)

theorem packaged :
    emits e (fun x => frame (d x) (f x)) ↔ Named e d f := by
  unfold frame
  constructor
  · intro h
    have p := h.right
    have q := p.right
    have k := q.right
    have y := k.right
    exact ⟨from_rule h.left,p.left,q.left,k.left,y.left,part y.right⟩
  intro p
  exact p.width.emit.pair (p.state.pair ((show emits _ _ from p.orig).pair
    ((show emits _ _ from p.query).pair ((show emits _ _ from p.out).pair
      (pack (f:=fun x i => block (d x) ((f x).work i)) p.work)))))

theorem started (r : ℕ) (q : Q) {a : X → W} (h : emits e a) (p : counts e d) :
    Named e d (fun x => OracleCfg.init (n:=r) q (a x)) :=
  ⟨p,emits.const e (stateCode q),input h p,empty p,empty p,fun _ => empty p⟩

def widthBound (q r d : ℕ) :=
  let z := (Fintype.card Γ+1)*(2*d+2)
  2*d+2+(2*q+2+(2*z+2+(2*z+2+(2*z+2+r*(2*z+2)))))

theorem frame_width {m : ℕ} {x : OracleCfg r Q} (p : inRange m x) :
    (frame m x).length≤widthBound (Fintype.card Q) r m := by
  have c := block_size m _ p.1.le
  have b := block_size m _ p.2.1.le
  have a := block_size m _ p.2.2.1.le
  have z := bundle_width (w:=fun i => block m (x.work i)) (fun i => block_size m _ (p.2.2.2 i).le)
  have l := ((Fintype.equivFin Q) x.state).isLt
  simp only [frame,Complexity.pair_length,stateCode,rule,List.length_replicate,
    Fintype.card_fin,widthBound] at *
  omega

theorem width_bound {d : W → ℕ} (q r : ℕ) (a : UnaryFn d) :
    UnaryFn (fun x => widthBound q r (d x)) := by
  let c := UnaryFn.const 2
  have w := (c.mul a).add c
  have z := (UnaryFn.const (Fintype.card Γ+1)).mul w
  have t := (c.mul z).add c
  exact w.add ((UnaryFn.const (2*q+2)).add
    (t.add (t.add (t.add ((UnaryFn.const r).mul t)))))

end
end KnotRoundTrip.Next.Sparse
