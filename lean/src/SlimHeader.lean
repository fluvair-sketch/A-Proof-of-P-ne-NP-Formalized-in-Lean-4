import SlimLayout

/-! Compare the three heads, time and both slot positions at
their true primary-wire offsets. One comparison per predicate. -/
namespace KnotRoundTrip.Next.Shore.Slim
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open Coast.Table (atBit)
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open BoolFormula (var conj disj neg tru fls)
open scoped Classical
noncomputable section
variable {D : TMDesc} {n k j w u x H : ℕ} {X : Type}

def valid (u H : ℕ) (D : TMDesc) : Check D := fun t m _ _ => t≤H ∧ metaAtMost (2^u-1) m
def limit (w : ℕ) := 3*w+1
def addrTest (u : ℕ) (i : Fin 2) (D : TMDesc) : Check D :=
  fun _ _ a _ => addressAtMost (2^u-1) (a i)

theorem evaluate (z y : Bits) (l : x<2^w) (p : u≤w) :
    (Words.cmp false z.length (Nat.toBits w (2^u-1))).eval
      (atBit (z++Nat.toBits w x++y))=true ↔ x≤2^u-1 := by
  have b : 2^u-1<2^w := lt_of_lt_of_le
    (Nat.sub_lt (Nat.two_pow_pos _) (by decide)) (Nat.pow_le_pow_right (by decide) p)
  simpa only [Bool.false_eq_true,ite_false,Nat.fromBits_toBits b,Nat.fromBits_toBits l] using
    Words.eval false z (Nat.toBits w x) (Nat.toBits w (2^u-1)) y (by simp [Nat.length_toBits])
theorem get {f : ℕ → Meta D.toTM.Q → Addr → Ink → ℕ} (p : u≤w)
    (l : j+w≤Coast.Native.width w)
    (h : ∀ t m a v, NativeFits w t m a →
      let i := f t m a v
      i<2^w ∧ ∃ z y : Bits, j=z.length ∧ query D w t m a v=z++Nat.toBits w i++y) :
    Tests D w (limit w) (fun t m a v => f t m a v≤2^u-1) := by
  refine ⟨Words.cmp false j (Nat.toBits w (2^u-1)),?_,?_,fun t m a v fit => ?_⟩
  · intro i g
    have e := Words.shape g
    rw [Nat.length_toBits] at e;omega
  · simpa only [limit,Nat.length_toBits] using Words.cost false j (Nat.toBits w (2^u-1))
  obtain ⟨a,z,y,b,c⟩ := h t m a v fit
  rw [b,c];exact evaluate _ _ a p

def rest (w : ℕ) (a : Addr) (v : Ink) := (keepAddressBits w (a 0)++keepAddressBits w (a 1))++
    (initialValueBits (v 0)++initialValueBits (v 1))
theorem tests (D : TMDesc) (p : u≤w) (k : H<2^w) :
    Tests D w (4*limit w+3) (valid u H D) := by
  have x : Tests D w (limit w) (fun _ m _ _ => m.inputHead≤2^u-1) := by
    refine get (j:=2*w) (f:=fun _ m _ _ => m.inputHead) p (by unfold Coast.Native.width;omega) ?_
    intro t m a v l
    refine ⟨l.2.1,Nat.toBits w t++Nat.toBits w m.state.val,
      Nat.toBits w m.workHead++Nat.toBits w m.outHead++rest w a v,?_,?_⟩
    · simp only [List.length_append,Nat.length_toBits];omega
    simp only [format,typedInvHeader,rest,List.append_assoc]
  have y : Tests D w (limit w) (fun _ m _ _ => m.workHead≤2^u-1) := by
    refine get (j:=3*w) (f:=fun _ m _ _ => m.workHead) p (by unfold Coast.Native.width;omega) ?_
    intro t m a v l
    refine ⟨l.2.2.1,Nat.toBits w t++Nat.toBits w m.state.val++Nat.toBits w m.inputHead,
      Nat.toBits w m.outHead++rest w a v,?_,?_⟩
    · simp only [List.length_append,Nat.length_toBits];omega
    simp only [format,typedInvHeader,rest,List.append_assoc]
  have z : Tests D w (limit w) (fun _ m _ _ => m.outHead≤2^u-1) := by
    refine get (j:=4*w) (f:=fun _ m _ _ => m.outHead) p (by unfold Coast.Native.width;omega) ?_
    intro t m a v l
    refine ⟨l.2.2.2.1,Nat.toBits w t++Nat.toBits w m.state.val++Nat.toBits w m.inputHead++
      Nat.toBits w m.workHead,rest w a v,?_,?_⟩
    · simp only [List.length_append,Nat.length_toBits];omega
    simp only [format,typedInvHeader,rest,List.append_assoc]
  exact ((Clip.front D k).both (x.both (y.both z))).adjust (by unfold limit;omega)
    (fun _ _ _ _ => Iff.rfl)

theorem position (D : TMDesc) (p : u≤w) (i : Fin 2) :
    Tests D w (limit w) (addrTest u i D) := by
  have val (j : ℕ) (a : Writable) : addressAtMost j a ↔ Verdict.num a≤j := by
    cases a <;> rfl
  refine (get (j:=if i=0 then 5*w+1 else 6*w+2)
    (D:=D) (f:=fun _ _ a _ => Verdict.num (a i)) p
    (by unfold Coast.Native.width;split <;> omega) ?_).adjust le_rfl (fun _ _ _ _ => (val _ _).symm)
  intro t m a v g
  have e := (val _ _).mp (g.2.2.2.2 i)
  have := Nat.two_pow_pos w
  refine ⟨by omega,?_⟩
  let H := typedInvHeader D w t m
  let V := initialValueBits (v 0)++initialValueBits (v 1)
  fin_cases i
  · refine ⟨H++[Verdict.flag (a 0)],keepAddressBits w (a 1)++V,?_,?_⟩
    · simp only [H,List.length_append,head_size,List.length_singleton];split <;> first | omega | contradiction
    simp only [format,H,V,Verdict.split,List.append_assoc];rfl
  refine ⟨H++keepAddressBits w (a 0)++[Verdict.flag (a 1)],V,?_,?_⟩
  · simp only [H,List.length_append,head_size,address_size,List.length_singleton];split <;> first | omega | contradiction
  simp only [format,H,V,Verdict.split,List.append_assoc];rfl

end
end KnotRoundTrip.Next.Shore.Slim
