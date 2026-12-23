import LeafBoard

/-! Syntax alone leaves only one bit at this particular cut.
The SAT implication also covers untyped or malformed opponents. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

theorem last_raw (a : Lit) : ∃ t b, a.encodeRaw=t++[b] := by
  have k := a.encodeRaw_length
  generalize a.encodeRaw=v at k ⊢
  induction v using List.reverseRecOn with
  | nil => simp at k
  | append_singleton t b => exact ⟨t,b,rfl⟩
theorem last_lit (c : Clause) (a : Lit) :
    ∃ t b, (c++[a] : Clause).encode++[true,false]=t++ending b := by
  have p : (c++[a] : Clause).encode=c.encode++Clause.encode [a] := by
    induction c with
    | nil => rfl
    | cons h c ih =>
      simp only [List.cons_append,Clause.encode_cons,ih,List.append_assoc]
  obtain ⟨w,b,h⟩ := last_raw a
  refine ⟨c.encode++doubleBits w,b,?_⟩
  rw [p,Clause.encode_cons,h]
  simp only [doubleBits,List.flatMap_append,List.append_assoc];rfl

theorem finish (t : CNF) {c : Clause} (h : c≠[]) :
    ∃ v b, (t++[c] : CNF).encode=v++ending b := by
  induction c using List.reverseRecOn with
  | nil => contradiction
  | append_singleton c a =>
    obtain ⟨y,b,e⟩ := last_lit c a
    refine ⟨t.encode++y,b,?_⟩
    rw [CNF.encode_append,CNF.encode_cons,CNF.encode_nil,List.append_nil,e,List.append_assoc]

theorem syntax_end (n : 6≤φ.encode.length) (h : φ.Is3CNF) :
    ∃ v b, φ.encode=v++ending b := by
  induction φ using List.reverseRecOn with
  | nil => simp at n
  | append_singleton t c =>
    have p := h c (List.mem_append_right _ List.mem_cons_self)
    exact finish _ (fun k => by rw [k] at p;contradiction)

theorem yes_end (n : 6≤w.length) (h : w∈SAT.language) :
    ∃ v b, w=v++ending b := by
  obtain ⟨φ,rfl,e⟩ := h
  rw [CNF.satisfiable_iff_functionSatisfiable_internal] at e
  obtain ⟨a,r⟩ := e
  induction φ using List.reverseRecOn with
  | nil => simp at n
  | append_singleton t c =>
    rw [Pinned.eval_append,Bool.and_eq_true] at r
    exact finish _ (fun k => by have f := r.2;rw [k] at f;contradiction)

theorem classify (l : v.length=(startWord u).length+6)
    (q : v.take (startWord u).length=startWord u)
    (e : ∃ t b, v=t++ending b) :
    ∃ d, v=word u d := by
  obtain ⟨t,b,rfl⟩ := e
  have p : (startWord u).length=t.length := by
    rw [List.length_append,show (ending b).length=6 from rfl] at l;omega
  rw [p,List.take_left] at q
  exact ⟨b,by rw [signed,q]⟩

theorem dbl : Function.Injective doubleBits := by
  intro x
  induction x with
  | nil =>
    intro y e
    cases y with
    | nil => rfl
    | cons h t => contradiction
  | cons b x ih =>
    intro y e
    cases y with
    | nil => contradiction
    | cons a y =>
      rw [SAT.doubleBits_cons,SAT.doubleBits_cons,List.cons.injEq,List.cons.injEq] at e
      rw [e.1,ih e.2.2]
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
