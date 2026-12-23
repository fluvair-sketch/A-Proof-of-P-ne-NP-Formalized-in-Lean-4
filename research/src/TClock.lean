import TLower
import PNP.MarkedSweep

/-! Return to the original complexity classes. Every public gate has
a single polynomially clocked physical implementation. At the very same
time, there is a uniform public gate which on the new family always
takes the costly time branch of the theorem. This tests the quantifier
over arbitrary polynomial clocks. -/
namespace KnotRoundTrip.Next.Tape
open PNP.ClockBridge
open PNP.TriangleSimulation (orbit)
open Complexity BarrierRoundTrip
open Stars (W)
open Register (Gate)
open Fan (Row Plan count input label substantial old)
open scoped Classical
noncomputable section

variable {P : OneHead} {D : Gate}

def clocked (P : OneHead) (D : Gate) (e : ℕ) :=
  ∀ x a : W, ∃ r≤((pair x a).length+2)^e, done P D x a r

theorem compiler (p : Thread.Public D) :
    ∃ (P : OneHead) (e : ℕ), 0<e ∧ clocked P D e := by
  let L : Language := {w | D (pairFst w) (pairSnd w)=true}
  have h : L∈Complexity.P := FPPred.mem_P p
  obtain ⟨_,k,M,T,hdec,htime⟩ := Set.mem_iUnion.mp h
  obtain ⟨M₁,h₁⟩ := M.exists_singleTape_decidesInTime hdec
  obtain ⟨P,hP⟩ := PNP.ClockBridge.markedSweep M₁
  have hb := NTM.singleTapeSimTime_bigO (k:=k) htime
  obtain ⟨e,pos,limit⟩ := shifted_clock (NTM.singleTapeSimTime_bigO (k:=0) hb)
  refine ⟨P,e,pos,fun x a => ?_⟩
  let w := pair x a
  obtain ⟨c,t,ht,hr,hh,yes,no⟩ := h₁ w
  obtain ⟨s,hs,_,hout⟩ := hP w t c hr hh
  have rule : w∈L ↔ D x a=true := by simp [w,L]
  refine ⟨s,hs.trans (le_trans ?_ (limit w.length)),?_⟩
  · change 16*(t+1)^2≤16*(NTM.singleTapeSimTime k T w.length+w.length+1)^2
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  have bit : decide (c.output.cells 1=Γ.one)=D x a := by
    cases val : D x a
    · have q : w∉L := mt rule.mp (by simp [val])
      simp [no q]
    simp [yes (rule.mpr val)]
  exact hout.trans (congrArg some bit)

theorem works {e : ℕ} (h : clocked P D e) : realizes P D := by
  intro x a
  obtain ⟨r,_,t⟩ := h x a
  exact ⟨r,t⟩

def level (r : ℕ) := 2*(r*r)
def depth (P : OneHead) (r : ℕ) := (r*r)/(P.states+1)

theorem budget (P : OneHead) :
    ∃ B, ∀ r≥B, 0<level r ∧ records P (level r) (depth P r)*(4*level r)<2^level r := by
  have a : UnaryFn (fun z : W => level z.length) := Wide.index_fp
  have y : UnaryFn (fun z : W => Fan.width (level z.length)) :=
    (a.add (UnaryFn.const 1)).add ((UnaryFn.const 8).mul a)
  have b : UnaryFn (fun z : W => count (level z.length)) := ((UnaryFn.const 4).mul a).mul y
  have f : UnaryFn (fun z : W => spanGap (count (level z.length))) :=
    (UnaryFn.const 80).mul (b.pow_const 3)
  have w := (f.mul ((UnaryFn.const 4).mul a)).add (UnaryFn.const 1)
  obtain ⟨B,h⟩ := VerifierLift.Anchor.reserve w
  refine ⟨B+1,fun r l => ?_⟩
  have t := h (List.replicate r true) (by rw [List.length_replicate];omega)
  simp only [List.length_replicate,VerifierLift.Anchor.count] at t
  have v : (P.states+1)^depth P r ≤ 2^(r*r) := by
    calc
      _ ≤ (2^(P.states+1))^depth P r := Nat.pow_le_pow_left Nat.lt_two_pow_self.le _
      _ ≤ 2^(r*r) := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by decide) (Nat.mul_div_le _ _)
  have u : spanGap (count (level r))*(4*level r)<2^(r*r) := t
  refine ⟨Nat.mul_pos (by decide) (Nat.mul_pos (by omega) (by omega)),?_⟩
  rw [records,mul_right_comm]
  exact (Nat.mul_le_mul_left _ v).trans_lt
    ((Nat.mul_lt_mul_of_pos_right u (Nat.two_pow_pos (r*r))).trans_eq
      (by rw [← pow_add];unfold level;rw [two_mul]))

theorem cost (P : OneHead) (r : ℕ) :
    level r < 2*(P.states+1)*(depth P r+1) := by
  unfold level depth
  rw [mul_assoc]
  exact Nat.mul_lt_mul_of_pos_left (Nat.lt_mul_div_succ _ (Nat.succ_pos _)) (by decide)

/-- This is an unconditional theorem about *one* clock and all lengths.
The upper bound and lower bound on this physical machine coexist. -/
theorem coexist :
    ∃ (P : OneHead) (e B : ℕ), 0<e ∧ clocked P Fan.scan e ∧
    ∀ r≥B, ∃ (v : Row (level r)) (p : Plan (level r)) (s : ℕ),
      done P Fan.scan (input v p) (label v) s ∧
      fullSize (level r)*level r < 220*(P.states+1)*s ∧
      s≤(fullSize (level r)+2)^e ∧
      ∀ g : W → W, (∀ x, Thread.Built x (g x)) →
        Plain.price (input v p) (g (input v p)) (Fan.scan (input v p))=1 ∧
        ∀ i, TwistWord.gain (input v p) (g (input v p)) Fan.scan i=0 := by
  obtain ⟨P,e,ep,h⟩ := compiler Fan.scan_fp
  obtain ⟨B,j⟩ := budget P
  refine ⟨P,e,B,ep,h,fun r br => ?_⟩
  obtain ⟨pos,space⟩ := j r br
  obtain ⟨v,p,_,high⟩ := exact_time (works h) pos _ space
  obtain ⟨s,f,m⟩ := h (input v p) (label v)
  rw [length] at f
  refine ⟨v,p,s,m,?_,f,fun g b => ?_⟩
  · obtain ⟨g,_,b⟩ := Thread.build
    rw [done,Fan.honest b (fun _ => Fan.scan_safe (b _)) v p] at m
    have c := (high s m).2.2
    have t := cost P r
    have l : 0<fullSize (level r) := by unfold fullSize;omega
    calc
      _ < fullSize (level r)*(2*(P.states+1)*(depth P r+1)) := Nat.mul_lt_mul_of_pos_left t l
      _ = (2*(P.states+1))*(fullSize (level r)*(depth P r+1)) := by ring
      _ ≤ (2*(P.states+1))*(110*s) := Nat.mul_le_mul_left _ c
      _ = _ := by ring
  obtain ⟨a,k⟩ := Fan.contrast (Fan.make v p) (b _)
  exact ⟨a,fun i => (k i).1⟩

end
end KnotRoundTrip.Next.Tape
