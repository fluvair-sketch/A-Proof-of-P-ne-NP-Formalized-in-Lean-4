import CrossingPoint
import CrossingContact
import CrossingRow

/-! A single last conflict time, chosen before cofinally many lengths and every suffix. At the cut, the same yes packet has the entire past of every relevant no input. Its next observed symbol is different. The original bit budget never changes. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits

theorem cofinal_time (d : M.DecidesInTime Shore.Q T) (w : BigO T (·^a)) :
    ∃ b t, t<b ∧
      (∀ x : Bits, header M <+: x → samePast M (header M) x b ∧
        arrival M x ((header M).length+1) b) ∧
      ∀ L, ∃ n≥L, turning M n t := by
  obtain ⟨b,N,g,h⟩ := shared_cut d w
  let R := fun i => ∀ L : ℕ, ∃ n≥L, turning M n i
  suffices u : ∃ i : Fin b, R i from by
    obtain ⟨i,r⟩ := u
    exact ⟨b,i,i.isLt,g,r⟩
  by_contra! f
  have v (i : Fin b) : ∃ m : ℕ, ∀ n≥m, ¬turning M n i := by
    by_contra! q;exact f i q
  choose lim e using v
  let H := Finset.univ.sup lim
  obtain ⟨n,l,r⟩ := large_positive (max N H)
  obtain ⟨x,y⟩ := max_le_iff.mp l
  obtain ⟨u,k,a⟩ := h n x r
  let i : Fin b := ⟨u,k⟩
  exact e i n ((Finset.le_sup (f:=lim) (Finset.mem_univ i)).trans y) a

def cutsAt (M : TM j) (t : ℕ) (x y : Bits) :=
  x.length=y.length ∧ x∉Shore.Q ∧ y∈Shore.Q ∧ samePast M x y t ∧
  ¬current M x y t ∧
  (∀ v : Bits, v.length=x.length → joint M x v t → v∉Shore.Q) ∧
  arrival M x (pos M (header M) t) t ∧ pos M (header M) t≤(header M).length

theorem transfer_cut {B : ℕ} (l : t<B)
    (f : ∀ x : Bits, header M <+: x → samePast M (header M) x B ∧
      arrival M x ((header M).length+1) B)
    (h : turning M n t) (u : samePast M (header M) y t) (r : y∈Shore.Q) (m : y.length=n)
    (s : header M <+: x) (k : x.length=n) (v : x∉Shore.Q) :
    cutsAt M t x y := by
  obtain ⟨a,b⟩ := f x s
  have q : samePast M x y t := fun i d => (a i (by omega)).symm.trans (u i d)
  have gone (z : Bits) (len : z.length=x.length) (j : joint M x z t) : z∉Shore.Q := by
    intro yes
    have prev := (Elevator.Third.intersection M x z t).mp j
    exact h.2 ⟨z,yes,len.trans k,fun i d => (a i (by omega)).trans (prev i d)⟩
  have w := fresh h
  have hi (i) (_p : i≤t) := pos_eq M (before M a (by omega : i≤B))
  refine ⟨k.trans m.symm,v,r,q,fun p => gone y (m.trans k.symm) ⟨q,p⟩ r,gone,
    ⟨(hi _ le_rfl).symm,fun i g => ?_⟩,?_⟩
  · rw [←hi i g.le];exact w.2 _ g
  exact Nat.le_of_lt_succ ((hi _ le_rfl).trans_lt (b.2 t l))

set_option maxHeartbeats 700000 in
theorem crossing (e : Complexity.P=Complexity.NP) (d : M.DecidesInTime Shore.Q T)
    (w : BigO T (·^a)) :
    ∃ (F : Bits → Bits) (t B K C : ℕ), F∈FP ∧ 0<K ∧ 0<C ∧ t<B ∧
      ∀ L, ∃ n≥L, Cylinder.overhead M≤n ∧ ∃ y c : Bits, Full y c ∧ c.length≤n^3 ∧
        ∀ x∈Cylinder.block M n, x.length=n ∧ Point M F B K C x ∧ cutsAt M t x y ∧
          (∃ r : Bits, r.length=Shore.width x ∧
            (r.length=Shore.width y ∧ Shore.rawTest y c r=[true]) ∧ Shore.rawTest x c r≠[true] ∧
            Shore.rawTest x (F x) r=[true]) := by
  obtain ⟨F,B,K,C,N,p,h,g,H⟩ := black e d w
  obtain ⟨b,t,s,v,u⟩ := cofinal_time d w
  obtain ⟨n,l,_⟩ := u N
  obtain ⟨size,all⟩ := H n l
  have ss : t<B := by
    have a := (Cylinder.fraction M n size).2.1
    have block_pos : 0 < (Cylinder.block M n).card := (Nat.two_pow_pos _).trans_eq a.symm
    obtain ⟨x,xm⟩ := Finset.card_pos.mp block_pos
    have q := (all x xm).2.horizontal
    have eq := once (v x q.1).2 q.2.2.1
    exact s.trans_eq eq
  refine ⟨F,t,B,K,C,p,h,g,ss,fun L => ?_⟩
  obtain ⟨m,k,q⟩ := u (max L N)
  obtain ⟨i,j⟩ := max_le_iff.mp k
  obtain ⟨wide,f⟩ := H m j
  obtain ⟨y,pos,len,prev⟩ := q.1
  obtain ⟨dom,c,cheap,test⟩ := (Shore.original y).mp pos
  rw [len] at cheap
  refine ⟨m,i,wide,y,c,⟨dom,test⟩,cheap,fun x a => ?_⟩
  obtain ⟨b,pt⟩ := f x a
  have hit := transfer_cut s v q prev pos len pt.horizontal.1 b pt.vertical.1
  refine ⟨b,pt,hit,?_⟩
  have bad : ¬Coast.Good Shore.body Shore.width x c :=
    fun r => pt.vertical.1 ((Shore.original _).mpr ⟨pt.vertical.2.1.1.1,c,by rw [b];exact cheap,r⟩)
  unfold Coast.Good at bad
  push Not at bad
  obtain ⟨a,t,no⟩ := bad
  exact ⟨a,t,typed_both pt.vertical.2.1.1.1 pos hit.1 test t,fun b => no ((Shore.applies ..).mpr ⟨pt.vertical.2.1.1.1,b⟩),
    ((Shore.applies ..).mp (pt.vertical.2.1.1.2 _ t)).2⟩

end
end KnotRoundTrip.Next.Crossing
