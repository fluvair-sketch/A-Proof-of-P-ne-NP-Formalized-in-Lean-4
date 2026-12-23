import PickRows

/-! A syntactic guard with one freely chosen Boolean subformula.
It reads only time and the last two state bits. The sentinel value 2
is never identified with state zero. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native Coast.Table
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i m : ℕ} {a : BoolFormula}

def clockBit (w t i : ℕ) := atBit (Nat.toBits w t) i
def permit (w : ℕ) (a : BoolFormula) :=
  conj (disj a (neg (var (2*w-1)))) (neg (var (2*w-2)))

theorem permit_size (w : ℕ) (a : BoolFormula) : (permit w a).size=a.size+6 := by
  simp [permit,BoolFormula.size]

theorem tail (u i : ℕ) : (Nat.toBits (i+2) u).drop i=Nat.toBits 2 u := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [show i+1+2=i+2+1 from rfl,Nat.toBits,List.drop_succ_cons]; exact ih

theorem last (w u j : ℕ) (l : 2≤w) :
    clockBit w u (w-2+j)=atBit (Nat.toBits 2 u) j := by
  have v := tail u (w-2)
  rw [Nat.sub_add_cancel l] at v
  rw [clockBit,←v,atBit,atBit,List.getElem?_drop]

theorem agree {g f : ℕ → Bool} (h : ∀ i∈a.vars, g i=f i) :
    a.eval g=a.eval f := by
  induction a with
  | var i => exact h i (Finset.mem_singleton_self i)
  | fls | tru => rfl
  | neg a ih => exact congrArg Bool.not (ih h)
  | conj a b ih jh | disj a b ih jh =>
    simp only [BoolFormula.vars,Finset.mem_union] at h
    simp only [BoolFormula.eval,ih (fun i j => h i (Or.inl j)),jh (fun i j => h i (Or.inr j))]

theorem front (m : Meta (desc n).toTM.Q) (x : Addr) (v : Ink) (l : i<w) :
    atBit (query (desc n) w t m x v) i=clockBit w t i := by
  rw [format,typedInvHeader]
  simp only [List.append_assoc,atBit,clockBit]
  rw [List.getElem?_append_left (by rw [Nat.length_toBits];exact l)]

theorem number (m : Meta (desc n).toTM.Q) (x : Addr) (v : Ink) (l : i<w) :
    atBit (query (desc n) w t m x v) (w+i)=clockBit w m.state.val i := by
  rw [format,typedInvHeader]
  simp only [List.append_assoc,atBit,clockBit]
  rw [List.getElem?_append_right (by rw [Nat.length_toBits];omega),
    Nat.length_toBits,Nat.add_sub_cancel_left,
    List.getElem?_append_left (by rw [Nat.length_toBits];exact l)]

theorem truth (m : Meta (desc n).toTM.Q) (x : Addr) (v : Ink)
    (l : 2≤w) (h : ∀ i∈a.vars, i<w) :
    (permit w a).eval (atBit (query (desc n) w t m x v))=true ↔
    m.state=(desc n).toTM.qstart ∨ (m.state=(desc n).toTM.qhalt ∧
    a.eval (clockBit w t)=true) := by
  have f := agree (a:=a) fun i k => front (t:=t) m x v (h i k)
  simp only [permit,BoolFormula.eval,f]
  rw [show 2*w-1=w+(w-2+1) by omega,show 2*w-2=w+(w-2+0) by omega,
    number m x v (by omega),number m x v (by omega),last _ _ _ l,last _ _ _ l]
  have ext (q r : (desc n).toTM.Q) : q=r ↔ q.val=r.val := ⟨congrArg Fin.val,Fin.ext⟩
  rw [ext m.state _,ext m.state _]
  have ub : m.state.val<3 := m.state.isLt
  change _ ↔ m.state.val=0 ∨ (m.state.val=1 ∧ _)
  rcases (show m.state.val=0 ∨ m.state.val=1 ∨ m.state.val=2 by omega) with p|p|p <;>
    rw [p] <;> cases a.eval (clockBit w t) <;> decide

def write (w : ℕ) (a : BoolFormula) : RawCircuit :=
  (permit w a).compileRaw (Coast.Native.width w)

theorem print (l : 2≤w) (h : ∀ i∈a.vars,i<w) :
    (write w a).WellFormed (Coast.Native.width w) ∧
    (write w a).encode.length≤price (Coast.Native.width w) (a.size+6) ∧
    ∀ x : Bits, x.length=Coast.Native.width w →
      (write w a).eval? x=some ((permit w a).eval (atBit x)) := by
  let u := Coast.Native.width w
  have fitsAll (S : Finset Bits) : Coast.Table.fits u S (fun x => (permit w a).eval (atBit x)) (permit w a) := by
    refine ⟨fun i k => ?_,fun _ _ => rfl⟩
    simp only [permit,BoolFormula.vars,Finset.mem_union,Finset.mem_singleton] at k
    unfold u Coast.Native.width
    rcases k with (p|p)|p
    · have := h i p;omega
    · omega
    omega
  have pos : 0<u := by unfold u Coast.Native.width;omega
  obtain ⟨r,p,_⟩ := compiled pos _ (fitsAll ∅)
  rw [permit_size] at p
  exact ⟨r,p,fun x e => (compiled pos _ (fitsAll {x})).2.2 x (Finset.mem_singleton_self _) e⟩

theorem machine (n : ℕ) (h : ∀ i∈a.vars, i<wires (desc n)) :
    Models n (fun t => a.eval (clockBit (wires (desc n)) t)=true) (write (wires (desc n)) a) := by
  have l : 2≤wires (desc n) := by unfold wires;omega
  intro t m x v
  change ((write _ _).eval? (query (desc n) _ _ _ _ _)).getD false=true ↔ _
  rw [(print l h).2.2 _ (fixed m x v)]
  exact truth m x v l h

end
end KnotRoundTrip.Next.Shore.Pick
