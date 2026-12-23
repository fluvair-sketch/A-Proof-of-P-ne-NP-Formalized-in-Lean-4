import CutOriginal

/-! The rows have a public, clock-indexed necessary distinction.
Adversarially reporting even one genuine failure for each code
already suffices to recover this distinction. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

variable {F : Verdict.Rule P.D.toTM}

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc uniformCompactDomain_own)
open Verdict (pack rule)
variable {D : TM k} {pad : ℕ} {S : Finset Bits}

abbrev Label (H : ℕ) := Option (Fin (H+1))
def reads (P : Packet) (F : Verdict.Rule P.D.toTM) (H : ℕ) : Label H → Bits → Prop
  | none => ghost P F H
  | some i => realRow P i.val

theorem single {x y : Label H} (p : reads P F H x r) (q : reads P F H y r) : x=y := by
  cases x <;> cases y
  · rfl
  · exact False.elim (separated q p)
  · exact False.elim (separated p q)
  exact congrArg some (Fin.ext (exclusive p q))

def track (D : TM k) (pad H : ℕ) (x : Label H) (c : Bits) :=
  let p := page D pad
  c.length≤p.length^3 ∧
    ∀ r, r.length=Shore.width p → rawTest p c r≠[true] →
      reads (pack D pad) (rule D) H x r

theorem catalogue (w : Windows (pack D pad) (page D pad).length H) :
    ∃ f : Label H → Bits, ∀ x, track D pad H x (f x) := by
  have t (x : Label H) : ∃ c : Bits, track D pad H x c := by
    cases x with
    | none =>
      obtain ⟨C,v,u⟩ := dark_code w (author D) (Verdict.enter D pad)
      exact ⟨C.encode,v.2,fun r l p => u r (l.trans (packet_length _ _))
        (mt (worker _ _ _ _).mpr p)⟩
    | some i =>
      obtain ⟨C,v,u⟩ := live_code w (Nat.le_of_lt_succ i.isLt)
      exact ⟨C.encode,v.2,fun r _ p => (u r).mp (mt (worker _ _ _ _).mpr p)⟩
  choose f u using t
  exact ⟨f,u⟩

def correct (D : TM k) (pad : ℕ) (R : Bits → Bits) :=
  let p := page D pad
  ∀ c : Bits, c.length≤p.length^3 → (R c).length=Shore.width p ∧ rawTest p c (R c)≠[true]
theorem recovery {f : Label H → Bits}
    (g : ∀ x, track D pad H x (f x)) {Y : Type} (store : Bits → Y) (find : Y → Bits)
    (h : correct D pad (find ∘ store)) :
    Function.Injective (store ∘ f) ∧ ∀ x, reads (pack D pad) (rule D) H x (find (store (f x))) := by
  have u (x) := h _ (g x).1
  have z (x) : reads (pack D pad) (rule D) H x (find (store (f x))) :=
    (g x).2 _ (u x).1 (u x).2
  refine ⟨?_,z⟩
  intro x y p
  change store (f x)=store (f y) at p
  exact single (z x) (by rw [p];exact z y)
theorem size {f : Label H → Bits} (g : ∀ x, track D pad H x (f x))
    {Y : Type} [Fintype Y] (store : Bits → Y) (find : Y → Bits)
    (h : correct D pad (find ∘ store)) : H+2≤Fintype.card Y := by
  have t : H+1<Fintype.card Y := by
    simpa [Label] using Fintype.card_le_of_injective _ (recovery g store find h).1
  exact t

theorem hit_all (h : real D pad) {R : Bits → Bits} (q : Strategy.total R) :
    correct D pad (fun c => R (pair (page D pad) c)) := by
  have legal : page D pad∈dom := uniformCompactDomain_own _ _
  intro c b
  exact ⟨q.1 _ _,fun f => no h ((original _).mpr ⟨legal,c,b,
    (Strategy.body_iff legal).mpr ((q.2 _ legal c).mp f)⟩)⟩

end
end KnotRoundTrip.Next.Shore.Cut
