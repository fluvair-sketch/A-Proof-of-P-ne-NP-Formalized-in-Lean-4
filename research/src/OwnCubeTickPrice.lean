import OwnCubeTickView
import OwnCubeHole

/-! The three-tick observation can be supplied for free.
On the comparison source the remaining exact deterministic
query cost is precisely the number of free payload bits and
is attained by an ordinary left-to-right scan. -/
namespace CoastlineQ.Own.Cube.Ticks
open KnotRoundTrip.Next Coast.Native
open Saturation.Drop (Contract)
open Needle (Probe)
open scoped Classical
noncomputable section

variable {n d H : ℕ} {q : Polynomial ℕ} {w : Bits} {σ : Type}

/-- All choices of the original three probes have the same view.
No index of a padding is provided to the reader. -/
def Ready (q : Polynomial ℕ) (H n : ℕ) (V : Sample.View) :=
  ∀ w : Bits, w.length=n →
    (∃ i≥H, Shore.page Twins.source i=Cylinder.code Twins.source w ∧
       Nonempty (Sample Twins.source i)) ∧
    ∀ i, Shore.page Twins.source i=Cylinder.code Twins.source w →
      ∀ s : Sample Twins.source i, s.see q=V ∧ (s.Can q ↔ Twins.parity w=false)

theorem ready (contract : Contract q) (H : ℕ) :
    ∃ N, ∀ n≥N, ∃ V, Ready q H n V := by
  obtain ⟨N,get⟩ := Twins.realize H
  obtain ⟨K,build⟩ := make Twins.source
  refine ⟨max N K,fun n big => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp big
  have populate (w : Bits) (size : w.length=n) :
      ∃ i≥H, Shore.page Twins.source i=Cylinder.code Twins.source w ∧
        Nonempty (Sample Twins.source i) ∧ (Shore.page Twins.source i∈Shore.Q ↔ Twins.parity w=false) := by
    obtain ⟨i,u,page,_,truth,_⟩ := get w (a.trans_eq size.symm)
    have large : K≤(Shore.page Twins.source i).length := by rw [page,Cylinder.size,size];omega
    exact ⟨i,u,page,build i large (begins i),truth⟩
  obtain ⟨i,_,base,⟨s⟩,_⟩ := populate (List.replicate n false) (List.length_replicate ..)
  refine ⟨s.see q,fun w len => ?_⟩
  obtain ⟨j,v,other,nonempty,truth⟩ := populate w len
  refine ⟨⟨j,v,other,nonempty⟩,fun d eq sample => ⟨sample.same s contract ?_,?_⟩⟩
  · rw [Migrate.Same,eq,base,Cylinder.size,Cylinder.size,len,List.length_replicate]
  · exact (sample.data.iff contract).trans (by rw [eq,←other];exact truth)

def Answers (q : Polynomial ℕ) (H n : ℕ) (R : Sample.View → Probe σ Bool) (d : ℕ) :=
  ∀ w : Bits, w.length=n → ∀ i≥H, Shore.page Twins.source i=Cylinder.code Twins.source w →
    ∀ s : Sample Twins.source i,
      (R (s.see q)).answer w d=some (decide (s.Can q))

theorem recover {R : Sample.View → Probe σ Bool} {V : Sample.View}
    (stage : Ready q H n V) (correct : Answers q H n R d) (len : w.length=n) :
    (R V).answer w d=some (decide (Twins.parity w=false)) := by
  obtain ⟨⟨i,high,e,⟨s⟩⟩,all⟩ := stage w len
  have hit := correct w len i high e s
  obtain ⟨same,flag⟩ := all i e s
  rwa [same,decide_eq_decide.mpr flag] at hit

theorem every_bit {R : Sample.View → Probe σ Bool} {V : Sample.View}
    (stage : Ready q H n V) (correct : Answers q H n R d) (len : w.length=n) :
    Finset.range n⊆(R V).used w d := by
  intro i m
  have ok := (Finset.mem_range.mp m).trans_eq len.symm
  by_contra hidden
  have equal := (R V).agree (x:=w) (z:=Implicit.Edit w i) (t:=d)
    (fun j read => Hull.edit_same (j:=j) ok (fun e => hidden (e ▸ read)))
  have a := recover stage correct len
  have b := recover stage correct ((Implicit.edited ok).1.trans len)
  have same := Option.some.inj (b.symm.trans ((congrArg (R V).out equal).trans a))
  rw [(Hull.effect ok).1] at same
  cases Twins.parity w <;> simp at same

def scan (n : ℕ) : Probe Bits Bool where
  boot := []
  out s := if n≤s.length then some (decide (Twins.parity s=false)) else none
  ask s := s.length
  next s bit := s++[bit.getD false]

private theorem append_bit {i : ℕ} (lt : i<w.length) :
    w.take i++[w[i]?.getD false]=w.take (i+1) := by
  induction w generalizing i with
  | nil => simp at lt
  | cons b w ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.take_succ_cons,List.getElem?_cons_succ,List.cons_append]
      exact congrArg (List.cons b) (ih (by simpa using lt))

theorem scanned (len : w.length=n) (i : ℕ) (le : i≤n) :
    (scan n).state w i=w.take i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have small : i<n := le
    have before : i<w.length := small.trans_eq len.symm
    have seen : (w.take i).length=i := List.length_take_of_le before.le
    rw [Probe.state,ih small.le,Probe.step]
    simp only [scan,seen,ite_eq_right (not_le.mpr small)]
    exact append_bit before

theorem price {V : Sample.View} (stage : Ready q H n V) (d : ℕ) :
    (∃ (σ : Type) (R : Sample.View → Probe σ Bool), Answers q H n R d) ↔ n≤d := by
  constructor
  · rintro ⟨σ,R,solves⟩
    let w := List.replicate n false
    have bound := (Finset.card_le_card (every_bit (w:=w) stage solves (List.length_replicate ..))).trans
      ((R V).size _ _)
    rwa [Finset.card_range] at bound
  intro high
  refine ⟨Bits,fun _ => scan n,fun w len i _ e s => ?_⟩
  have correct := ((stage w len).2 i e s).2
  apply (scan n).frozen (t:=n) _ high
  rw [Probe.answer,scanned len n le_rfl,List.take_of_length_le len.le]
  simp only [scan,len,ite_eq_left le_rfl,decide_eq_decide.mpr correct]

end
end CoastlineQ.Own.Cube.Ticks
#print axioms CoastlineQ.Own.Cube.Ticks.ready
#print axioms CoastlineQ.Own.Cube.Ticks.every_bit
#print axioms CoastlineQ.Own.Cube.Ticks.price
