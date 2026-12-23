import OriginHistory

/-! Put the word back at the real price-bearing Lock. The true and false query have the same time and two addresses. A cheap circuit may choose either value on every unsettled word in the adjacent pruning band. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

variable {j : ℕ} {M : TM j} {x : Qualified M} {B : ℕ}
abbrev fake (M : TM j) (x : Qualified M) (t : ℕ) := Time.word M (length M x) t

theorem dim (M : TM j) (x : Qualified M) (t : ℕ) :
    (fake M x t).length=width (packet M x).w := by
  rw [Size.clock]
  exact KnotRoundTrip.Next.Coast.Native.fixed _ _ _
theorem absent (M : TM j) (x : Qualified M) (l : Time.ready j M≤length M x)
    (g : t<(packet M x).d) : fake M x t∉minimum (packet M x) :=
  fun v => Truth.absent M x t (actual (Own.legal M x).2 (Time.fits M x l t g) v)
theorem stamp (M : TM j) (x : Qualified M) (g : t<(packet M x).d) :
    degree (packet M x) (fake M x t)=t := by
  have d := safe (P:=packet M x) (Own.legal M x).2
  unfold bounded at d
  exact time (packet M x) (g.trans d) (Park.header M) (high (verdictAddr j)) ink
theorem gone (M : TM j) (x : Qualified M) (l : Time.ready j M≤length M x)
    (g : t<(packet M x).d) (a : t<h) :
    fake M x t∉layer (packet M x) A h :=
  fun m => absent M x l g
    (grounded (safe (P:=packet M x) (Own.legal M x).2) m (by rw [stamp M x g];exact a))

def supported (M : TM j) (x : Qualified M) (C : RawCircuit) (t h : ℕ) :=
  h≤t ∧ ∃ f, Path (packet M x) (allowed C) (fake M x t) h f ∧
    (∀ i≤h, f i∈allowed C ∧ ¬real (packet M x) (f i)) ∧
    ∀ i≤h, ∀ k≤h, f i=f k → i=k
theorem follows_fakes (l : Time.ready j M≤length M x)
    (g : t<(packet M x).d) {C : RawCircuit} (s : stable (packet M x) (allowed C))
    (v : fake M x t∈layer (packet M x) (allowed C) h) :
    supported M x C t h := by
  obtain ⟨f,u⟩ := trajectory (safe (P:=packet M x) (Own.legal M x).2) v (absent M x l g)
  refine ⟨le_of_not_gt fun b => gone M x l g b v,f,u,?_,?_⟩
  · intro i b
    obtain ⟨d,e,_⟩ := u.2.1 i b
    exact ⟨contained s _ d,fun r => e (genuine (Own.legal M x).1 (Own.legal M x).2 r)⟩
  intro i a k b e
  have z := (u.2.1 i a).2.2
  have y := (u.2.1 k b).2.2
  rw [e] at z
  omega

theorem law {C : RawCircuit} (c : candidate P C) : stable P (allowed C) :=
  (reference _ _).mpr (by rw [Backward.encoded];exact c.2)

theorem locked (held : Lock M x t B) (wide : Time.ready j M≤length M x)
    {C G : RawCircuit} (c : candidate (packet M x) C)
    {R : ℕ → Bits → Prop} (l : follows (packet M x) (allowed C) R)
    (root : R h (fake M x t)) (g : Code (packet M x) G
      (trim (packet M x) (allowed C) R (h+1)) (trim (packet M x) (allowed C) R h)) :
    supported M x C t h ∨ B < penalty (length M x) G.encode.length := by
  by_cases p : penalty (length M x) G.encode.length≤B
  · have k := permitted (law c) l h g
    have v := (g.2 _ (dim M x t)).2 (held.pair _ k p)
    exact .inl (follows_fakes wide held.time.2 (law c) (v.2 h le_rfl root))
  exact .inr (lt_of_not_ge p)

theorem price (held : Lock M x t B) (wide : Time.ready j M≤length M x)
    {G : RawCircuit} (above : t<h)
    (g : Code (packet M x) G (layer (packet M x) A (h+1)) (layer (packet M x) A h)) :
    B < penalty (length M x) G.encode.length := by
  apply lt_of_not_ge
  intro k
  exact gone M x wide held.time.2 above ((g.2 _ (dim M x t)).2
    (held.pair _ (permission g) k))

end
end CoastlineQ.Own.Origin
