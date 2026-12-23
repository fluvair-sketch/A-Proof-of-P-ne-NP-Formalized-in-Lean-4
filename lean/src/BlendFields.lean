import BlendStation

/-! Only the high bit of each target's tape label is needed
in addition to the clock and the two low state digits. The
orientation switches are ordinary one-gate constants. -/
namespace KnotRoundTrip.Next.Shore.Blend
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant (Packet)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (prior prior_at heads_available Old heads letters)
open Pick (desc page arity)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF} {C : RawCircuit}
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open Pick (checkList clockBit reading satisfies bit stream)
variable {f g : ℕ → Pick.Block} {a d : BoolFormula} {l h : Bool}

def split (w : ℕ) (a d : BoolFormula) :=
  disj (conj (conj (neg (var (5*w))) (var (6*w+1))) a)
       (conj (conj (var (5*w)) (neg (var (6*w+1)))) d)
def guards (w : ℕ) (a d : BoolFormula) :=
  conj (neg (var (2*w-1))) (disj (neg (var (2*w-2))) (split w a d))

theorem tags (q : Meta (desc n).toTM.Q) (x : Addr) (v : Ink) :
    atBit (query (desc n) w t q x v) (5*w)=lane (x 0) ∧
    atBit (query (desc n) w t q x v) (6*w+1)=lane (x 1) := by
  have h (p : Writable) (z : Bits) :
      (keepAddressBits w p++z)[0]?.getD false=lane p := by cases p <;> rfl
  rw [format]
  simp only [atBit,List.append_assoc,List.getElem?_append_right (show
    (typedInvHeader (desc n) w t q).length≤5*w by rw [head_size])]
  have r : (typedInvHeader (desc n) w t q).length=5*w := head_size q
  rw [r,Nat.sub_self,h,List.getElem?_append_right (by omega),r,
    List.getElem?_append_right (by rw [address_size];omega),address_size,
    show 6*w+1-5*w-(w+1)=0 by omega,h]
  exact ⟨rfl,rfl⟩

theorem choose (x : Bool) (y : Bool) (u v : Bool) :
    (((!x && y) && u) || ((x && !y) && v))=true ↔
      x≠y ∧ (if x then v else u)=true := by
  cases x <;> cases y <;> simp

theorem options (q : Meta (desc n).toTM.Q) (x : Addr) (v : Ink)
    (la : ∀ i∈a.vars, i<w) (ld : ∀ i∈d.vars, i<w) :
    (split w a d).eval (atBit (query (desc n) w t q x v))=true ↔
      lane (x 0)≠lane (x 1) ∧
        (if lane (x 0) then d.eval (clockBit w t) else a.eval (clockBit w t))=true := by
  have ea := Pick.agree (a:=a) fun i k => Pick.front (t:=t) q x v (la i k)
  have ed := Pick.agree (a:=d) fun i k => Pick.front (t:=t) q x v (ld i k)
  obtain ⟨p,g⟩ := tags (w:=w) (t:=t) q x v
  simp only [split,BoolFormula.eval,ea,ed,p,g]
  apply choose

theorem control (k : ℕ) (e : k<3) (b : Bool) :
    (!atBit (Nat.toBits 2 k) 1 && (!atBit (Nat.toBits 2 k) 0 || b))=true ↔
      k=0 ∨ k=2 ∧ b=true := by
  rcases (show k=0 ∨ k=1 ∨ k=2 by omega) with e|e|e <;> rw [e] <;> cases b <;> decide

theorem reading_ok (q : Meta (desc n).toTM.Q) (x : Addr) (v : Ink)
    (e : 2≤w) (la : ∀ i∈a.vars, i<w) (ld : ∀ i∈d.vars, i<w) :
    (guards w a d).eval (atBit (query (desc n) w t q x v))=true ↔
      permits (fun b t => (if b then d.eval (clockBit w t) else a.eval (clockBit w t))=true)
        t q.state.val x := by
  simp only [guards,BoolFormula.eval]
  rw [show 2*w-1=w+(w-2+1) by omega,show 2*w-2=w+(w-2+0) by omega,
    Pick.number q x v (by omega),Pick.number q x v (by omega),Pick.last _ _ _ e,Pick.last _ _ _ e,
    control _ q.state.isLt,options q x v la ld]
  rfl

end
end KnotRoundTrip.Next.Shore.Blend
