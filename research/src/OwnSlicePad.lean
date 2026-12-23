import ThirdWires

/-! Equalize both the number of gates and the unary encoding length of a suffix.
    The last gate reads the old output twice, bypassing all the padding. -/
namespace CoastlineQ.Own.Slice.Pad
open Complexity Complexity.CircuitCode
open NativeJoin (stores from_pool push output)
noncomputable section

def count (k : ℕ) := 2*k+2

/-- Encoded suffix length, excluding the circuit's gate-count header. -/
def bits (w k d : ℕ) := 5*count k + 2*(k+1)*(w+d+k-1)

private def gate (i j : ℕ) : RawGate := ⟨.or,i,j,false,false⟩

private def refs : RawCircuit → ℕ
  | [] => 0
  | g :: C => g.input₀ + g.input₁ + refs C

private theorem refs_append (C F : RawCircuit) : refs (C ++ F) = refs C + refs F := by
  induction C with
  | nil => simp [refs]
  | cons g C ih => simp [refs,ih,Nat.add_assoc]

private theorem encoded (C : RawCircuit) :
    (C.flatMap RawGate.encode).length = 5*C.length + refs C := by
  induction C with
  | nil => simp [refs]
  | cons g C ih =>
    rw [List.flatMap_cons, List.length_append, ih, refs, List.length_cons]
    simp only [RawGate.encode, NatCode.encode, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
    omega

private theorem refs_bound {a L : ℕ} {C : RawCircuit}
    (ok : C.TopologicallyWellFormed a) (cap : a + C.length ≤ L + 1) :
    refs C ≤ 2*C.length*L := by
  induction C generalizing a with
  | nil => simp [refs]
  | cons g C ih =>
    obtain ⟨⟨left,right⟩,tail⟩ := (RawCircuit.topologicallyWellFormed_cons _ _ _).mp ok
    rw [List.length_cons] at cap
    have rest := ih tail (by omega)
    rw [refs, List.length_cons, Nat.mul_succ, Nat.add_mul]
    omega

/-- Each of the two indices of every dummy gate may independently range from 0 to L. -/
private theorem fill (n L m a : ℕ) (avail : L < a) (cap : m ≤ 2*n*L) :
    ∃ F : RawCircuit, F.length = n ∧ refs F = m ∧ F.TopologicallyWellFormed a := by
  induction n generalizing m a with
  | zero =>
    have hm : m = 0 := by simpa using cap
    exact ⟨[],rfl,hm.symm,fun i => Fin.elim0 i⟩
  | succ n ih =>
    rw [Nat.mul_succ, Nat.add_mul] at cap
    let i := min m L
    let j := min (m-i) L
    obtain ⟨F,len,cost,top⟩ := ih (m-i-j) (a+1) (by omega) (by omega)
    refine ⟨gate i j :: F,by simp [len],?_,?_⟩
    · change i+j+refs F = m
      omega
    · apply (RawCircuit.topologicallyWellFormed_cons _ _ _).mpr
      exact ⟨show i<a ∧ j<a from ⟨by omega,by omega⟩,top⟩

private theorem keep {C F : RawCircuit} {x : List Bool} {i : ℕ} {b : Bool}
    (h : stores C x i b) (ok : (C++F).TopologicallyWellFormed x.length) :
    stores (C++F) x i b := by
  obtain ⟨s,p,u⟩ := h
  have yes := (RawCircuit.evalAux?_isSome_iff (C++F) x.toArray).mpr (by simpa using ok)
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp yes
  refine ⟨z,hz,?_⟩
  rw [RawCircuit.evalAux?_append_internal,p] at hz
  change RawCircuit.evalAux? F s = some z at hz
  have lt : i < s.size := (Array.getElem?_eq_some_iff.mp u).choose
  exact (RawCircuit.evalAux?_preserves_prefix_internal hz lt).trans u

private theorem restore {C F : RawCircuit} {x : List Bool}
    (pos : 0 < x.length) (wf : C.WellFormed x.length)
    (ok : (C++F).TopologicallyWellFormed x.length) :
    let i := x.length+C.length-1
    RawCircuit.eval? ((C++F)++[gate i i]) x = C.eval? x := by
  intro i
  have old := from_pool wf.2 (show i < x.length+C.length by omega)
  have saved := keep old ok
  have result := output (push .or false false saved saved).2
  have dup (b : Bool) : (gate i i).eval b b = b := by cases b <;> rfl
  change RawCircuit.eval? ((C++F)++[gate i i]) x =
    some ((gate i i).eval (NativeJoin.pin C i x) (NativeJoin.pin C i x)) at result
  rw [result,dup]
  obtain ⟨s,p,u⟩ := old
  have ne : C.isEmpty = false := by simpa using wf.1
  simp [RawCircuit.eval?,ne,p,← u,i]

/-- Any well-formed continuation of at most k gates can be given the same two lengths.
    The prefix D and the evaluated Boolean are unchanged. -/
theorem pad (w k : ℕ) (pos : 0<w) (D U : RawCircuit) (wf : (D++U).WellFormed w)
    (le : U.length ≤ k) :
    ∃ V : RawCircuit, V.length = count k ∧
      (V.flatMap RawGate.encode).length = bits w k D.length ∧ (D++V).WellFormed w ∧
      ∀ x : List Bool, x.length = w → (D++V).eval? x = (D++U).eval? x := by
  let L := w + D.length + k - 1
  let i := w + (D++U).length - 1
  have hi : i ≤ L := by simp only [i,L,List.length_append]; omega
  have hu := ((RawCircuit.topologicallyWellFormed_append_internal _ _ _).mp wf.2).2
  have lim : refs U ≤ 2*k*L :=
    (refs_bound (L:=L) hu (by omega)).trans (Nat.mul_le_mul_right L (Nat.mul_le_mul_left 2 le))
  have cap : refs U + i + i ≤ 2*(k+1)*L := by
    rw [Nat.mul_succ,Nat.add_mul]
    omega
  obtain ⟨F,flen,frefs,ftop⟩ :=
    fill (k-U.length) 0 0 (w+(D++U).length) (by omega) (Nat.zero_le _)
  obtain ⟨G,glen,grefs,gtop⟩ :=
    fill (k+1) L (2*(k+1)*L-(refs U+i+i)) (w+(D++U).length+F.length)
      (by rw [List.length_append]; omega) (Nat.sub_le _ _)
  have ok : ((D++U)++(F++G)).TopologicallyWellFormed w :=
    (RawCircuit.topologicallyWellFormed_append_internal _ _ _).mpr
      ⟨wf.2,(RawCircuit.topologicallyWellFormed_append_internal _ _ _).mpr ⟨ftop,gtop⟩⟩
  let V := (U++(F++G))++[gate i i]
  have len : V.length = count k := by
    simp only [V,count,List.length_append,List.length_cons,List.length_nil]
    omega
  have join : D++V = ((D++U)++(F++G))++[gate i i] := by simp only [V,List.append_assoc]
  refine ⟨V,len,?_,?_,?_⟩
  · rw [encoded,len]
    change 5*count k + refs V = 5*count k + 2*(k+1)*L
    simp only [V,refs_append,refs,gate,frefs,grefs]
    omega
  · rw [join]
    refine ⟨by simp,(RawCircuit.topologicallyWellFormed_append_internal _ _ _).mpr ⟨ok,?_⟩⟩
    apply (RawCircuit.topologicallyWellFormed_cons _ _ _).mpr
    have lt : i < w + ((D++U)++(F++G)).length := by
      rw [List.length_append]
      omega
    exact ⟨⟨lt,lt⟩,fun j => Fin.elim0 j⟩
  · intro x hx
    subst w
    rw [join]
    exact restore pos wf ok

end
end CoastlineQ.Own.Slice.Pad
#print axioms CoastlineQ.Own.Slice.Pad.pad
