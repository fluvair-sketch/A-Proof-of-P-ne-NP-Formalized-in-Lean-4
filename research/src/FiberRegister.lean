import FiberHem

/-! Contrast only. This does NOT solve the one-turn ordinary seal.
Double pass with a one-bit register. The register starts at zero.
The address changes side, and even the raw certificate payload survives.
The map is an involution and the bit is cleared after the SECOND turn. -/
namespace BarrierRoundTrip.Thread.Hem
open Complexity
open Stars (W live vertex)
open Shores (side span payload)
open scoped Classical
noncomputable section

def mid (a : W) := (a.drop 1).take (a.length-2)
def raw (a : W) (r : Bool) : W × Bool :=
  (addr (!side a) (mid a) (side a ^^ r),side a.reverse ^^ (!side a))
def step (s : W × Bool) := if 2 ≤ s.1.length then raw s.1 s.2 else s

@[simp] theorem center (c : Bool) (p : W) (d : Bool) : mid (addr c p d) = p := by
  rw [mid,size,Nat.add_sub_cancel]
  change (p++[d]).take p.length=p
  exact List.take_left

theorem show_step (c : Bool) (p : W) (d r : Bool) :
    step (addr c p d,r) = (addr (!c) p (c ^^ r), d ^^ (!c)) := by
  simp [step,raw]

theorem squared : Function.Involutive step := by
  rintro ⟨a,r⟩
  by_cases n : 2 ≤ a.length
  · obtain ⟨c,p,d,rfl⟩ := apart a n
    rw [show_step,show_step]
    cases c <;> cases d <;> cases r <;> rfl
  · simp [step,n]

theorem moving {x a : W} (q : a ∈ ports x) (r : Bool) :
    let s := step (a,r)
    s.1 ∈ ports x ∧ side s.1 = !side a ∧ payload s.1 = payload a ∧
      (s.2 = true ↔ side a=side a.reverse) := by
  obtain ⟨c,p,d,rfl⟩ := apart a (by rw [allowed.mp q,span];omega)
  rw [show_step]
  refine ⟨allowed.mpr ?_,rfl,same_payload (even_part q) _ _ _ _,?_⟩
  · rw [← allowed.mp q];simp
  · simp only [first,last]
    cases c <;> cases d <;> decide

theorem safe {x y a : W} (b : Built x y) (q : a ∈ ports x) :
    live y (step (a,false)).1 := by
  apply clear b (moving q _).1
  obtain ⟨c,p,d,rfl⟩ := apart a (by rw [allowed.mp q,span];omega)
  rw [show_step]
  simp only [first,last,Bool.xor_false]
  cases c <;> decide

/-- The very vacancy formerly hit by flip is never hit on this lap.
At the end of the next lap the complete original address is recovered. -/
theorem trajectory {x y a : W} (b : Built x y) (yes : live y a) :
    let s := step (a,false)
    live y s.1 ∧ side s.1 = !side a ∧ payload s.1=payload a ∧
      (verifies x s.1 ↔ verifies x a) ∧ step s = (a,false) := by
  have q := allowed.mpr ((b.2.1 _).mp (valid_live yes))
  obtain ⟨_,e,p,_⟩ := moving q false
  exact ⟨safe b q,e,p,by rw [verifies,verifies,p],squared _⟩

/-- The old escape source has unequal end bits, so the first lap does
not need to leave the flag set THERE. Some different source must pay. -/
theorem escaped_safe {x y h : W} (b : Built x y) (u : Shores.hole y h) :
    escapes y flip (flip h) ∧ live y (step (flip h,false)).1 ∧
      (step (flip h,false)).2 = false ∧ (step (flip h,false)).1 ≠ h := by
  have yes := safe b (Splice.ports_at b u).2
  refine ⟨(directed b u _).1.mpr rfl,yes,?_,fun e => u.2 (e ▸ yes)⟩
  have eq := diagonal b u
  obtain ⟨c,p,d,rfl⟩ := apart h (by rw [(b.2.1 _).mp u.1,span];omega)
  rw [first,last] at eq
  subst d
  change (step (addr (!c) p c,false)).2=false
  rw [show_step]
  cases c <;> rfl

/-- Whenever an arbitrary implementation is lossless and changes side,
it must distinguish two live sources by its auxiliary state. -/
theorem memory_required {x y h : W} (b : Built x y) (u : Shores.hole y h)
    {M : Type} (F : W → W × M)
    (recover : ∀ a d, live y a → live y d → F a=F d → a=d)
    (pass : ∀ a, live y a → live y (F a).1)
    (turn : ∀ a, live y a → side (F a).1 = !side a) :
    ∃ a d, live y a ∧ live y d ∧ (F a).1=(F d).1 ∧ (F a).2≠(F d).2 := by
  have cross (a : W) (q : a ∈ Crossing.fromSide x h) : side (F a).1 = side h :=
    (turn a (Crossing.source_live b u q)).trans
      ((by decide : ∀ i j : Bool, i ≠ j → (!i)=j) _ _ (Finset.mem_filter.mp q).2)
  rcases Crossing.dichotomy b u (fun a => (F a).1) cross with ⟨a,_,hit⟩|⟨a,q,d,p,ne,e,_⟩
  · exact (hit.2 (pass a hit.1)).elim
  · have aa := Crossing.source_live b u q
    have dd := Crossing.source_live b u p
    exact ⟨a,d,aa,dd,e,fun same => ne (recover _ _ aa dd (Prod.ext e same))⟩

theorem collision {x y h : W} (b : Built x y) (u : Shores.hole y h) :
    ∃ a d, live y a ∧ live y d ∧ (step (a,false)).1=(step (d,false)).1 ∧
      (step (a,false)).2 ≠ (step (d,false)).2 := by
  apply memory_required b u (fun a => step (a,false))
  · intro a d _ _ e; exact congrArg Prod.fst (squared.injective e)
  · exact fun a yes => (trajectory b yes).1
  · exact fun a yes => (trajectory b yes).2.1

/-- The same construction is not safe with an arbitrary initial flag.
Its unique preimage of the empty port with flag false starts live. -/
theorem dirty {x y h : W} (b : Built x y) (u : Shores.hole y h) :
    ∃ a, live y a ∧ step (a,true)=(h,false) := by
  have q := (Splice.ports_at b u).1
  have flag := (moving q false).2.2.2.mpr (diagonal b u)
  refine ⟨_,safe b q,?_⟩
  rw [← flag,Prod.mk.eta,squared]

end
end BarrierRoundTrip.Thread.Hem
#print axioms BarrierRoundTrip.Thread.Hem.squared
#print axioms BarrierRoundTrip.Thread.Hem.trajectory
#print axioms BarrierRoundTrip.Thread.Hem.escaped_safe
#print axioms BarrierRoundTrip.Thread.Hem.memory_required
#print axioms BarrierRoundTrip.Thread.Hem.collision
#print axioms BarrierRoundTrip.Thread.Hem.dirty
