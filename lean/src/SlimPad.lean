import SlimReplay

/-! Padding a legal transition table by literal duplicates of one
of its rows. Lookup is first match. The interpreted TM is equal,
including its state space; the new short word is longer. -/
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
variable {M : TM 1} {z y : Bits}

def addCopies (D : TMDesc) (e : DescEntry) (n : ℕ) : TMDesc :=
  {D with entries := D.entries++List.replicate n e}
variable {e : DescEntry}

theorem lookup (h : e∈D.entries) (n : ℕ) : (addCopies D e n).lookup=D.lookup := by
  funext q a b c
  let p := fun t : DescEntry => t.q == q && t.si == a && t.sw == b && t.so == c
  have k : (D.entries++List.replicate n e).find? p=D.entries.find? p := by
    rw [List.find?_append]
    cases r : D.entries.find? p with
    | some x => rfl
    | none =>
      have u : (List.replicate n e).find? p=none := by
        refine List.find?_eq_none.mpr ?_
        intro x l
        rw [(List.mem_replicate.mp l).2]
        exact List.find?_eq_none.mp r _ h
      exact u
  simp only [TMDesc.lookup,addCopies]
  unfold p at k
  rw [k]
  rfl

theorem unchanged_machine (h : e∈D.entries) (n : ℕ) :
    (addCopies D e n).toTM=D.toTM := by
  have k := lookup h n
  unfold TMDesc.toTM
  simp only [k]
  rfl

theorem starts (p : Starts D) (h : e∈D.entries) (n : ℕ) : Starts (addCopies D e n) := by
  have sub (x : DescEntry) (l : x∈(addCopies D e n).entries) : x∈D.entries := by
    rcases List.mem_append.mp l with l|l
    · exact l
    rw [(List.mem_replicate.mp l).2];exact h
  refine ⟨⟨p.legal.qstart_lt,p.legal.qhalt_lt,
    fun x k => p.legal.entries_q_lt _ (sub x k),fun x k => p.legal.entries_q'_lt _ (sub x k)⟩,
    ?_,?_⟩
  · exact List.ne_nil_of_mem (List.mem_append_left _ h)
  rw [unchanged_machine h]; exact p.stationary

theorem digits (l : List Γw) : (l.flatMap Γw.encode).length=2*l.length := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [List.flatMap_cons,List.length_append,Γw.length_encode,ih,List.length_cons];omega
theorem entries (w : ℕ) (l : List DescEntry) :
    (l.flatMap fun x => x.syms w++[Γw.blank]).length=(2*w+17)*l.length := by
  induction l with
  | nil => simp
  | cons x t ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_append,DescEntry.syms_length,
      List.length_singleton,List.length_cons,Nat.mul_succ];omega
theorem extended (D : TMDesc) (e : DescEntry) (n : ℕ) :
    (encodeDesc (addCopies D e n)).length=(encodeDesc D).length+2*(2*D.w+17)*n := by
  simp only [encodeDesc,digits,TMDesc.syms,addCopies,List.length_append,entries,
    List.length_replicate]
  ring
theorem long (D : TMDesc) (e : DescEntry) (n : ℕ) : n≤N (addCopies D e n) := by
  rw [N,Coast.Native.short,pair_length,extended]
  nlinarith

theorem many (p : Starts D) (n : ℕ) :
    ∃ R : TMDesc, Starts R ∧ R.toTM=D.toTM ∧ R.w=D.w ∧ n≤N R := by
  obtain ⟨e,h⟩ := List.exists_mem_of_ne_nil _ p.live
  exact ⟨_,starts p h n,unchanged_machine h _,rfl,long _ _ _⟩

end
end KnotRoundTrip.Next.Shore.Slim
