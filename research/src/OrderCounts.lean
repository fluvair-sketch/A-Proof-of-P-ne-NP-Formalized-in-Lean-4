import OrderRecords

/-! Same program D(z,a) across both boards. The literal ten-address
experiment is the case n=9. Smaller and larger stresses use exactly
the same construction. -/
namespace KnotRoundTrip.Next.Spot.Ordered
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Elevator.Middle (W)
open Thread (Public Built best candidate)
open Shores (payload span)
open Register (Gate)
open scoped Classical
noncomputable section

def set (n : ℕ) (z : W) := (range (n+1)).image (name z)
def gate (n : ℕ) : Gate := fun z a => decide (a∈set n z)
def atZ (n : ℕ) (z : W) := Center.atCenter (gate n) z
def expected (n : ℕ) (z : W) (d s : Bool) :=
  let all := set n z ×ˢ (univ : Finset Bool)
  if d && s then all.erase (name z 0,true) else all

theorem wires_fp (i : ℕ) : (fun z => sample z i)∈FP := by
  cases i with
  | zero => exact constFn_mem_FP _
  | succ i =>
    have h := ((start_fp.add (UnaryFn.const i)).sub (UnaryFn.const 3)).replicate_mem_FP false
    have a := Cobham.appendFn_mem_FP (constFn_mem_FP ticket)
      (Cobham.appendFn_mem_FP h (constFn_mem_FP [true]))
    exact a

theorem names_fp (i : ℕ) : (fun z => name z i)∈FP := Carrier.address_fp (quick false) (wires_fp i)

theorem public_gate (n : ℕ) : Public (gate n) := by
  have h (S : Finset ℕ) :
      FPPred (fun z => pairSnd z∈S.image (name (pairFst z))) := by
    induction S using Finset.induction_on with
    | empty => exact (FPPred.const False).of_iff fun _ => by simp
    | insert a S _ ih =>
      have t := Board.eq_fp pairSnd_mem_FP (mem_FP_comp pairFst_mem_FP (names_fp a))
      exact (t.or ih).of_iff fun z => by simp
  exact (h _).of_iff fun _ => decide_eq_true_iff.symm

theorem size (n : ℕ) (z : W) : (set n z).card=n+1 := by
  have t : Function.Injective (name z) := by
    intro i j e
    have eq := congrArg payload e
    rw [name,name,Shape.decoded,Shape.decoded] at eq
    exact inject z eq
  rw [set,card_image_of_injective _ t,card_range]

variable {n : ℕ} {w : W} {g c : W → W}
theorem top (w : W) (d : Bool) :
    best (code d (Free.board w)) (name (Free.board w) 0) := by
  have h := valid_both d w
  rw [unchanged_top] at h;exact h

theorem good (bound : n≤w.length+1) (d : Bool) (a : W) (h : a∈set n (Free.board w)) :
    candidate (code d (Free.board w)) a := by
  obtain ⟨i,t,rfl⟩ := mem_image.mp h
  have p := mem_range.mp t
  have e : span (code false (Free.board w))=span (code d (Free.board w)) := by
    simp only [span,len]
  rw [name,e]
  exact Shape.accepted (is_witness (w:=w) d (by omega))

theorem safe (b : ∀ x, Built x (g x)) (n : ℕ) (w : W) (d : Bool) :
    let z := Free.board w
    let x := code d z
    Plain.sound x (g x) (gate n z) := by
  let x := code d (Free.board w)
  change Plain.sound x (g x) (gate n (Free.board w))
  intro a m v
  apply ((b x).2.2 _ (((b x).2.1 _).mpr (Thread.allowed.mp m))).mpr
  intro t
  have e := (Thread.max_unique _).unique (top w d) t
  exact (of_decide_eq_false v) (mem_image.mpr ⟨0,mem_range.mpr (Nat.succ_pos _),e⟩)

theorem counts (b : ∀ x, Built x (g x)) (p : ∀ x, Positive.compiled x (c x))
    (bound : n≤w.length+1) (d : Bool) :
    let z := Free.board w
    let x := code d z
    let D := atZ n z
    Plain.price x (g x) (gate n z)=2*n+1 ∧
    Reverse.Counts D x (c x) (2*n+1) ∧
    (∀ j k, Reverse.slots D x (c x) j k=expected n z j k) ∧
    (∀ a, Reverse.missing D x a ↔ a=name z 0) := by
  let z := Free.board w
  let x := code d z
  let D := atZ n z
  have s : Plain.sound x (g x) (D x) := safe b n w d
  have m : Reverse.firstSet D x=set n z := by
    ext a
    rw [Reverse.first_mem,Reverse.selected]
    change decide (a∈set n z)=true ∧ candidate x a ↔ _
    rw [decide_eq_true_iff]
    exact and_iff_left_of_imp (good bound d a)
  have norm : Reverse.norm D x=gate n z := by
    funext a;apply Bool.eq_iff_iff.mpr
    rw [Reverse.normalized,←Reverse.first_mem,m,gate,decide_eq_true_iff]
  have u : (Reverse.firstSet D x).card=n+1 := by rw [m,size]
  obtain ⟨l,_,v,_⟩ := Reverse.original (b x) s
  have r : Plain.price x (g x) (Reverse.norm D x)=2*n+1 := by omega
  have all (j k : Bool) (e : (j && k)=false) :
      Reverse.slots D x (c x) j k=set n z ×ˢ (univ : Finset Bool) := by
    rw [Reverse.ordinary (p _) D j k e,m]
  refine ⟨norm ▸ r,Reverse.count_at (p x) (b x) s r,?_,?_⟩
  · intro j k
    by_cases e : (j && k)=false
    · rw [expected,e];exact all _ _ e
    obtain ⟨rfl,rfl⟩ := Bool.and_eq_true_iff.mp (Bool.eq_true_of_not_eq_false e)
    have h := Reverse.lose_one (p x) (b x) s (top w d)
    change Reverse.slots D x (c x) true true=(set n z ×ˢ (univ : Finset Bool)).erase (name z 0,true)
    rw [←all true false rfl,h.1,erase_insert h.2.1]
  intro a
  exact (Reverse.obligatory (b x) s).trans ⟨fun h => (Thread.max_unique _).unique h (top w d),
    fun e => e.symm ▸ top w d⟩

end
end KnotRoundTrip.Next.Spot.Ordered
