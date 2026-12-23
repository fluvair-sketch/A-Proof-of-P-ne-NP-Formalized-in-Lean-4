import ThirdPrint

/-! A fully priced specialization. A bit of the native state is read
before any row is examined. A selected class of states is invariant
and cannot create an output ONE from a non-ONE. The work tape may
contain arbitrary ONE symbols. All other states and all their raw
actions are still present in the checker. -/
namespace CoastlineQ.NativeJoin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section
variable {M : TM 1} {c : Cfg 1 M.Q} {P : M.Q → Bool}

def gateState (M : TM 1) (P : M.Q → Bool) : Stage M.Q := fun _ m => P m.state
def admitted (M : TM 1) (P : M.Q → Bool) : BoolInv 2 M.Q := fun _ m _ _ => P m.state

structure Closed (M : TM 1) (P : M.Q → Bool) : Prop where
  stop : P M.qhalt=true
  stable : ∀ (q : M.Q) (x a b : Γ), P q=true → q≠M.qhalt →
    P (M.δ q x (fun _ => a) b).1=true ∧
    (b≠Γ.one → (M.δ q x (fun _ => a) b).2.2.1.toΓ≠Γ.one)

theorem state_source (law : Closed M P) (beginning : P c.state=true)
    (init : ∀ h, c.output.cells h≠Γ.one) (d : ℕ) :
    Source M c d (admitted M P) (gateState M P) := by
  refine ⟨fun _ _ => beginning,?_,fun _ => init,?_,?_,?_⟩
  · intro t _ m a v go inj _ old
    have e : P m.state=true := old Sum.inl (fun _ _ h => h) inj
    exact (law.stable m.state (c.input.cells m.inputHead) (v (.inr false)) (v (.inr true)) e go).1
  · intro t _ m halt
    rw [gateState,halt];exact law.stop
  · intro t _ m w o go _ active _
    obtain ⟨e,k⟩ := (late_iff _ _ _ _ _ _).mp active
    have no : o≠Γ.one := (pair_iff _ _).mp (k e) 1 m.outHead rfl
    exact (law.stable _ (c.input.cells m.inputHead) w o e go).2 no
  · intro t _ m a v _ _ _ old off
    have e : P m.state=true := heads_available old
    exact False.elim ((Bool.eq_false_iff.mp off) e)

def evenState (D : TMDesc) (s : D.toTM.Q) : Bool := !(s.val%2 == 1)
def testState (w : ℕ) : RawCircuit := [⟨.or,2*w-1,2*w-1,true,true⟩]
def root (w : ℕ) := width w+1-1
def printed (w : ℕ) := finish (testState w) w (root w) (root w)

theorem lastDigit (w v : ℕ) : (Nat.toBits (w+1) v)[w]?=some (v%2 == 1) := by
  induction w with
  | zero => simp [Nat.toBits]
  | succ w ih => rw [Nat.toBits,List.getElem?_cons_succ];exact ih

theorem state_bit (D : TMDesc) {w : ℕ} (pos : 0<w) (t : ℕ)
    (m : Meta D.toTM.Q) (a : Loc) (v : Ink) :
    (query D w t m a v)[2*w-1]?=some (m.state.val%2 == 1) := by
  rw [format,typedInvHeader]
  simp only [List.append_assoc]
  rw [index_right _ _ _ (w-1) (by rw [Nat.length_toBits];omega),
    List.getElem?_append_left (by rw [Nat.length_toBits];omega)]
  cases w with
  | zero => omega
  | succ w => exact lastDigit w _

theorem root_bit (w : ℕ) {x : Bits} (l : x.length=width w) {b : Bool}
    (value : x[2*w-1]?=some b) : pin (testState w) (root w) x=(!b) := by
  have e : RawCircuit.evalAux? (testState w) x.toArray =
      some (x.toArray.push (!b)) := by
    have get : x.toArray[2*w-1]?=some b := by simpa using value
    cases b <;> simp [testState,RawCircuit.evalAux?,get,RawGate.eval]
  have p : root w=x.toArray.size := by simp [root,l]
  rw [pin,e,Option.bind_some,Array.getElem?_push,ite_eq_left p];rfl

theorem state_layout (D : TMDesc) {w : ℕ} (p : 0<w) :
    Layout D w (testState w) (root w) (root w) (gateState D.toTM (evenState D)) := by
  have enough : root w<width w+(testState w).length := by simp [root,testState]
  refine ⟨?_,enough,enough,fun t m a v => root_bit _ (fixed _ _ _) (state_bit D p _ _ _ _)⟩
  intro i
  have z : i.val=0 := by have lt : i.val<1 := i.isLt;omega
  have e : i=⟨0,by simp [testState]⟩ := Fin.ext z
  rw [e]
  change 2*w-1<width w+0 ∧ 2*w-1<width w+0
  unfold width;omega

theorem state_price {w : ℕ} (p : 0<w) : (printed w).encode.length=99*w+131 := by
  rw [printed,cost]
  simp only [root,width,testState,RawCircuit.encode,List.length_append,List.length_cons,
    List.length_nil,List.flatMap_cons,List.flatMap_nil,RawGate.encode,NatCode.encode,
    List.length_replicate]
  omega

theorem issue (D : TMDesc) {w : ℕ} (p : 0<w) (c : Cfg 1 D.toTM.Q) (d : ℕ)
    (state : ℕ → Option D.toTM.Q) (packet : Bits)
    (s : Closed D.toTM (evenState D)) (start : evenState D c.state=true)
    (init : ∀ h, c.output.cells h≠Γ.one) (budget : 99*w+131≤packet.length^3) :
    RawCircuit.decode? (printed w).encode=some (printed w) ∧
    accepts D w c d state 2 packet (printed w) := by
  apply guard _ _ _ _ _ _ _ _ _ _ (state_layout D p)
  · have e : arm D w (testState w) (root w)=admitted D.toTM (evenState D) := by
      funext t m a v
      exact (state_layout D p).common t m a v
    rw [e]
    exact state_source s start init d
  · rw [←cost,←printed,state_price p]
    exact budget

theorem allowance {N : ℕ} (large : 16≤N) : 99*(2*N+3)+131≤N^3 := by
  have u := Nat.mul_le_mul large large
  have t := Nat.mul_le_mul_left N u
  rw [show N^3=N*(N*N) by rw [pow_succ',pow_two]]
  omega

end
end CoastlineQ.NativeJoin
#print axioms CoastlineQ.NativeJoin.state_source
#print axioms CoastlineQ.NativeJoin.issue
#print axioms CoastlineQ.NativeJoin.allowance
