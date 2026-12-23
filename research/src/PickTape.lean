import PickUniform

/-! Vary only the time field in an actual failed-row experiment.
Both the tag and every bit after the time field stay in place. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {a : BoolFormula} {x y r : Bits} {φ : CNF}

open Coast.Native (readNatField decodeTrialBits Trial)
def splice (w : ℕ) (r x : Bits) := r.take 2 ++ x ++ r.drop (2+w)

theorem size_splice (l : 2+w≤r.length) (a : x.length=w) :
    (splice w r x).length=r.length := by
  simp only [splice,List.length_append,List.length_take,List.length_drop,a];omega
theorem after (l : 2+w≤r.length) (a : x.length=w) (e : 2+w≤j) :
    (splice w r x).drop j=r.drop j := by
  have len : (r.take 2 ++ x).length=2+w := by rw [List.length_append,List.length_take,a];omega
  rw [splice,List.drop_append,List.drop_eq_nil_of_le (by omega : (r.take 2 ++ x).length≤j),
    List.nil_append,len,List.drop_drop,Nat.add_sub_of_le e]
theorem right (l : 2+w≤r.length) (a : x.length=w) (e : 2+w≤j) :
    (splice w r x)[j]?=r[j]? := by
  have h := congrArg (fun z : Bits => z[0]?) (after l a e)
  simpa only [List.getElem?_drop,Nat.add_zero] using h
theorem later (l : 2+w≤r.length) (a : x.length=w) (e : 2+w≤j) (d : ℕ) :
    readNatField (splice w r x) j d=readNatField r j d := by
  rw [readNatField,after l a e];rfl
theorem tag (l : 2+w≤r.length) :
    readNatField (splice w r x) 0 2=readNatField r 0 2 := by
  have h : (r.take 2).length=2 := by rw [List.length_take];omega
  simp only [readNatField,List.drop_zero,splice,List.append_assoc]
  rw [List.take_append_of_le_length (by omega : 2≤(r.take 2).length),List.take_take];rfl
theorem date (l : 2+w≤r.length) (a : x.length=w) :
    readNatField (splice w r x) 2 w=Nat.fromBits x := by
  have h : (r.take 2).length=2 := by rw [List.length_take];omega
  have t : (r.take 2 ++ (x ++ r.drop (2+w))).drop 2=x ++ r.drop (2+w) := by
    simpa only [h] using
      (List.drop_append_length (l₁:=r.take 2) (l₂:=x ++ r.drop (2+w)))
  rw [readNatField,splice,List.append_assoc,t,List.take_append_of_le_length a.ge,
    List.take_of_length_le a.le]

set_option maxHeartbeats 1200000 in
theorem stamp {Q : Type} {state : ℕ → Option Q} {h : Coast.Native.Meta Q}
    {u : Coast.Native.Addr} {v : Coast.Native.Ink}
    (l : 2+w≤r.length) (a : x.length=w)
    (e : decodeTrialBits w state r=some (.forbid t h u v)) :
    decodeTrialBits w state (splice w r x)=some (.forbid (Nat.fromBits x) h u v) := by
  unfold decodeTrialBits at e ⊢
  simp only [size_splice l a]
  split at e
  · simp at e
  next ok =>
    rw [ite_eq_right ok]
    dsimp only at e ⊢
    simp (disch := omega) only [tag l,date l a,later l a,right l a]
    split at e
    all_goals try simp at e
    all_goals cases d : state (readNatField r (2+w) w) <;> simp [d,Option.bind] at e ⊢
    exact ⟨e.2.1,e.2.2⟩

def shell (n : ℕ) (r : Bits) := r.length=Shore.width (page n) ∧ terminal n r 0

theorem frames (n : ℕ) : ∃ r, shell n r := addressed n 0 (Nat.zero_le _)
theorem patch (l : shell n r) (a : x.length=arity n) (b : Nat.fromBits x≤deadline (desc n)) :
    (splice (arity n) r x).length=Shore.width (page n) ∧
    terminal n (splice (arity n) r x) (Nat.fromBits x) := by
  obtain ⟨e,m,u,v,d,_,f,g⟩ := l
  have h : 2+arity n≤r.length := by
    rw [e,show Shore.width (page n)=Coast.Native.trialBitLength 2 (arity n) from shape _]
    unfold Coast.Native.trialBitLength;omega
  exact ⟨(size_splice h a).trans e,m,u,v,stamp h a d,b,f,g⟩

end
end KnotRoundTrip.Next.Shore.Pick
