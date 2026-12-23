import OwnLongWalk
import OwnConeRateMany

/-! The original cubic budget, with no collapse assumption.
A small number of windows and an initial circuit fit together,
so some admissible root must retain an entire supported tree.
The depth can be chosen before the circuit and the windows. -/
namespace CoastlineQ.Own.Windows
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open scoped Classical
noncomputable section
variable {j : ℕ} (A : TM j) (x : Qualified A) {C : RawCircuit}

def covers (H : ℕ) (W : Finset ℕ) (C : RawCircuit) :=
  ∀ t, Time.late A x t → Time.word A (length A x) t∈allowed C →
    ∃ y∈W, y≤t ∧ t≤y+H

def survives (H : ℕ) (C : RawCircuit) :=
  ∃ t, Time.late A x t ∧ Time.word A (length A x) t∈allowed C ∧
    Time.word A (length A x) t∈layer (packet A x) (allowed C) H ∧
    Lineage.Ticket A x t H (allowed C) ∧
    Nonempty (Lineage.Walk (packet A x) (allowed C) t H
      (high (verdictAddr j)) ⟨Park.header A,ink⟩)

theorem extend {P : Packet} {S T : Set Bits}
    (incl : ∀ z, AllBack.typed P z → z∈S → z∈T)
    (h : ℕ) (z : Bits) (k : AllBack.typed P z) (v : z∈layer P S h) : z∈layer P T h := by
  induction h generalizing z with
  | zero => exact incl z k v
  | succ h ih =>
    change Forced P (layer P S h) z at v
    change Forced P (layer P T h) z
    cases v with
    | seed r a ok d p => exact .seed r a ok d p
    | step r t m a old ok d act prior =>
      exact .step r t m a old ok d act
        (AllBack.revise prior (fun f _ h => ih _ ⟨t,m,_,_,rfl⟩ h))

theorem total (norm : Reset.marked A) :
    ∃ k N, ∀ x : Qualified A, N≤length A x →
    ∀ (H : ℕ) (W : Finset ℕ) (C : RawCircuit),
      candidate (packet A x) C → covers A x H W C →
      2048*(C.length+k*((packet A x).w+1)+W.card*Box.price A x (2*H)+length A x+5)
        ≤Size.width (length A x) → survives A x H C := by
  obtain ⟨k,g,first⟩ := AllBack.pinned A norm
  obtain ⟨L,force⟩ := Time.together_late A norm
  refine ⟨k,max (max g L) (Time.ready j A),fun x large H W C cand cover fee => ?_⟩
  obtain ⟨l,wide⟩ := max_le_iff.mp large
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨D,ok,pin,short⟩ := first x a
  obtain ⟨F,v,s,e⟩ := merge (P:=packet A x) cand.1 ok.1
  have base : candidate (packet A x) F :=
    ⟨v,by rw [e];exact intersection cand.2 ok.2⟩
  have pinned : Cone.pinned A x F := by
    intro t m a u fit h
    rw [e,NativeJoin.meet,Bool.and_eq_true] at h
    exact pin _ _ _ _ fit h.2
  have sub : ∀ z, AllBack.typed (packet A x) z → z∈allowed F → z∈allowed C := by
    rintro _ ⟨t,m,a,u,rfl⟩ h
    change inv (packet A x) F t m a u=true at h
    rw [e,NativeJoin.meet,Bool.and_eq_true] at h
    exact h.1
  obtain ⟨G,good,cost,hits⟩ := Box.many A x H W base pinned
  have bill : 32*tally G≤Size.width (length A x) := by
    apply (AllBack.charged (Size.clock A x) good.1).trans
    omega
  have useG : Time.small A x ({()} : Finset Unit) (fun _ => G) :=
    ⟨fun _ _ => good,by simpa using bill⟩
  obtain ⟨t,r,_,all⟩ := force x b _ _ _ useG
  have fit := Time.fits A x wide _ r.2
  have hit := (hits _ _ _ ink fit).mp (all () (Finset.mem_singleton_self _))
  have typed : AllBack.typed (packet A x) (Time.word A (length A x) t) :=
    ⟨t,Park.header A,high (verdictAddr j),ink,rfl⟩
  have inside := sub _ typed hit.1
  obtain ⟨y,mem,left,right⟩ := cover t r inside
  have root : Cone.windows A x W H H (Time.word A (length A x) t) :=
    ⟨y,mem,Cone.window_root A x y H wide r.2 left right⟩
  have sup := extend sub H _ typed (hit.2 H le_rfl root)
  have closed : Own.closed (packet A x) (view (packet A x) (allowed C)) := by
    rw [encoded];exact cand.2
  have ticket := Lineage.ticket A x wide r.2 closed sup
  exact ⟨t,r,inside,sup,ticket,ticket.walk closed⟩

private theorem combine_bound {n k f g m H w U : ℕ} (clock : w=2*n+3)
    (localPrice : U*(H.size+1)≤f*((w+1)*(H.size+1)+(H+1)^5))
    (bill : Size.width n<2048*(g+k*(w+1)+m*U+n+5)) :
    Size.width n*(H.size+1)<2048*(4*k+6+4*f)*
      ((g+n+1)*(H.size+1)+m*((n+1)*(H.size+1)+(H+1)^5)) := by
  rw [clock] at localPrice bill
  have u : g+k*(2*n+3+1)+n+5≤(4*k+6)*(g+n+1) := by
    ring_nf;omega
  have v : (2*n+3+1)*(H.size+1)+(H+1)^5 ≤
      4*((n+1)*(H.size+1)+(H+1)^5) := by ring_nf;omega
  have a := Nat.mul_le_mul_right (H.size+1) u
  have b := Nat.mul_le_mul_left m (localPrice.trans (Nat.mul_le_mul_left _ v))
  apply (Nat.mul_lt_mul_of_pos_right bill (by omega : 0<H.size+1)).trans_le
  change _≤2048*(4*k+6+4*f)*((g+n+1)*(H.size+1)+m*((n+1)*(H.size+1)+(H+1)^5))
  rw [Nat.mul_assoc,Nat.mul_assoc 2048]
  apply Nat.mul_le_mul_left
  calc
    _ ≤ (4*k+6)*((g+n+1)*(H.size+1)) + 4*f*(m*((n+1)*(H.size+1)+(H+1)^5)) := by
      have ab := Nat.add_le_add a b
      ring_nf at ab ⊢
      exact ab
    _ ≤ _ := by ring_nf;omega

theorem numeric (norm : Reset.marked A) :
    ∃ K N, 0<K ∧ ∀ x : Qualified A, N≤length A x →
    ∀ (H : ℕ) (W : Finset ℕ) (C : RawCircuit),
      candidate (packet A x) C → covers A x H W C →
      ¬survives A x H C →
      Size.width (length A x)*(H.size+1) <
        K*((C.length+length A x+1)*(H.size+1)+
          W.card*((length A x+1)*(H.size+1)+(H+1)^5)) := by
  obtain ⟨k,N,h⟩ := total A norm
  let f := ConeRate.factor (Cone.base j) (machine A)
  refine ⟨2048*(4*k+6+4*f),N,by positivity,fun x l H W C ok cover fail => ?_⟩
  let n := length A x
  have bill : Size.width n<2048*(C.length+k*((packet A x).w+1)+W.card*Box.price A x (2*H)+n+5) :=
    lt_of_not_ge fun p => fail (h x l H W C ok cover p)
  have clock : (packet A x).w=2*n+3 := rfl
  have localPrice : Box.price A x (2*H)*(H.size+1) ≤
      f*(((packet A x).w+1)*(H.size+1)+(H+1)^5) :=
    ConeRate.rate _ _ _ _ _ le_rfl
  exact combine_bound clock localPrice bill

end
end CoastlineQ.Own.Windows
#print axioms CoastlineQ.Own.Windows.total
#print axioms CoastlineQ.Own.Windows.numeric
