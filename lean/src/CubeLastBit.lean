import CubeRecovery
import OwnPortReadout

/-! A genuine fixed-formula context suffices for one final comparison.
The unmodified code extends to every label. Each distinguished leaf
extends to just its own label. -/
namespace KnotRoundTrip.Next.Saturation
open Complexity Complexity.SAT CoastlineQ.Own.Port PNP.Replay
open PNP.PrefixLanguage (Live)
open scoped Classical
noncomputable section
variable {E r h a c : ℕ} (b : Board E)
variable {q : PNP.Transfer.Reader} {Q : W → W → Bool} {φ : W}

theorem finish (d : Dialogue Bool r h) (ok : Legal Q φ d) (post : W → W → W)
    (act : ∀ (x : W) (r h : ℕ), ∃ t : Dialogue Bool (a+r) (c+h),
      Legal Q φ t ∧ ∀ z, t.call z=post x z) :
    ∃ t : Dialogue Bool (a+r) (c+h), Legal Q φ t ∧ ∀ z, t.call z=post (d.call z) z := by
  induction d with
  | stop x => exact act x _ _
  | read i n ih =>
    choose t good run using fun j => ih j (ok j)
    exact ⟨.read i t,good,fun z => run z[i]? z⟩
  | ask f n ih =>
    choose t good run using fun j => ih j (ok.2 j)
    exact ⟨.ask f t,⟨ok.1,good⟩,fun z => run (f z) z⟩

def locate (x : W) : Slot E :=
  Function.extend b.row id (fun _ => ⟨0,Nat.two_pow_pos _⟩) x

theorem back (i : Slot E) : locate b (b.row i)=i :=
  b.distinct.extend_apply id _ _

theorem raw_last (d : Dialogue Bool r h) (ok : b.solves Q d) (u : W) :
    ∃ t : Dialogue Bool (r+1) h, b.solves Q t ∧ t.call b.base=u := by
  let post (x z : W) := if z[b.site (locate b x)]?=some false then x else u
  have step (x : W) (v w : ℕ) :
      ∃ t : Dialogue Bool (1+v) (0+w), Legal Q b.commonCNF.encode t ∧
        ∀ z, t.call z=post x z := by
    rw [Nat.add_comm 1,Nat.zero_add]
    exact ⟨.read (b.site (locate b x)) (fun j => .stop (if j=some false then x else u)),
       fun _ => trivial,fun _ => rfl⟩
  obtain ⟨t,legal,read⟩ := finish d ok.1 post step
  rw [Nat.add_comm r,←Nat.zero_add h]
  refine ⟨t,⟨legal,fun i => ?_⟩,?_⟩
  · simp only [read,ok.2 i,post,back,(b.single i).2.1,ite_true]
  simp [read,post,(b.single _).2.2.1]

theorem extensions (v : W) (len : v.length≤b.depth) :
    Live b.commonCNF.encode (b.base++v) := by
  let f := b.commonCNF
  have g : CNF.eval (b.base++v) f=true := by
    apply (Fill.semantics b b.label b.depth _).mpr
    intro k _
    left
    have a := (List.getElem?_eq_some_iff.mp (b.single k).2.2.1).choose
    rw [Assignment.get,List.getElem?_append_left a,(b.single k).2.2.1]
    rfl
  refine ⟨b.base++v,⟨⟨f,rfl,?_,g⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr b.legal.1⟩,List.prefix_refl _⟩
  rw [List.length_append]
  exact ((Nat.add_le_add_left len _).trans (Fill.room b b.label b.depth)).trans (Nat.le_succ _)

theorem distinguish (solver : Fill.solvesAll q) (i : Slot E) :
    ∃ v : W, q.answers b.commonCNF.encode (b.base++v)=true ∧
      q.answers b.commonCNF.encode ((b.codes i).encode++v)=false := by
  have pos : 0<b.depth := by
    rw [Board.depth,Crossing.dim b.valid]
    unfold Coast.Native.trialBitLength
    omega
  have l := b.label_size i
  obtain ⟨a,x,e⟩ : ∃ a x, b.label i=a::x := by
    cases k : b.label i with
    | nil => rw [k] at l; simp at l; omega
    | cons a t => exact ⟨a,t,rfl⟩
  have u : [!a].length≤b.depth := pos
  refine ⟨[!a],(solver b b.label b.depth _).mpr (extensions b _ u),
    Bool.eq_false_iff.mpr fun m => ?_⟩
  have y := (b.extension_iff i _ u).mp ((solver b b.label b.depth _).mp m)
  obtain ⟨z,t⟩ := y
  rw [e] at t
  cases a <;> simp at t

theorem ask_last (solver : Fill.solvesAll q)
    (d : Dialogue Bool r h) (ok : b.solves q.answers d) (u : W) :
    ∃ t : Dialogue Bool r (h+1), b.solves q.answers t ∧ t.call b.base=u := by
  choose v atBase atI using distinguish b solver
  let f (x z : W) := q.answers b.commonCNF.encode (z++v (locate b x))
  let post (x z : W) := if f x z=true then u else x
  have step (x : W) (s k : ℕ) :
      ∃ t : Dialogue Bool (0+s) (1+k), Legal q.answers b.commonCNF.encode t ∧
        ∀ z, t.call z=post x z := by
    rw [Nat.add_comm 1,Nat.zero_add]
    exact ⟨.ask (f x) (fun j => .stop (if j=true then u else x)),
      ⟨⟨_,fun _ => rfl⟩,fun _ => trivial⟩,fun _ => rfl⟩
  obtain ⟨t,legal,read⟩ := finish d ok.1 post step
  rw [Nat.add_comm h,←Nat.zero_add r]
  refine ⟨t,⟨legal,fun i => ?_⟩,?_⟩
  · simp [read,ok.2 i,post,f,back,atI]
  simp only [read,post,f,atBase,ite_true]

end
end KnotRoundTrip.Next.Saturation
