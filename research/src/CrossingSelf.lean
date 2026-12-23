import CrossingReader

/-! Fix the observed description prefix before selecting an owner completion. Every full code on a compatible packet has a canonical last bit, hence the optimizing packet is itself in the same owner block. Its chosen code remains a minimizer at all later times on that very run. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
open PNPBlueprint.FixedAlternation.NativeSafety
variable {B K C : ℕ} {F J : Bits → Bits}

def panelAt (M : TM j) (n : ℕ) := pair (List.replicate n true) (header M)
theorem front (a : arrival M x ((header M).length+1) B) (r : header M <+: x) :
    state M x B=panelAt M x.length := by
  rw [state,panelAt,exposed,(old_cross M _ a).1,Nat.add_sub_cancel,
    ←List.prefix_iff_eq_take.mp r]
theorem trailing (u : Bits) (a : (u.reverse)[0]?.getD false=true) :
    ∃ w, u=w++[true] := by
  cases b : u.reverse with
  | nil => rw [b] at a;contradiction
  | cons i v =>
    rw [b] at a
    change i=true at a
    subst i
    have q := congrArg List.reverse b
    rw [List.reverse_reverse,List.reverse_cons] at q
    exact ⟨_,q⟩
theorem code_member (M : TM j) (s : Bits) :
    Cylinder.code M s∈Cylinder.block M (Cylinder.code M s).length := by
  rw [Cylinder.block,Cylinder.size,Nat.add_sub_cancel_left]
  exact Finset.mem_image_of_mem (Cylinder.code M) ((Coast.Native.words_iff s.length s).mpr rfl)

set_option maxHeartbeats 500000 in
theorem member (r : header M <+: y) (v : y∈Shore.dom) :
    y∈Cylinder.block M y.length := by
  obtain ⟨u,k⟩ := r
  have e : y=pair (Cylinder.desc M) u := k.symm
  have h : uniformCompactDomain y := v
  have last := h.2.2.2.1
  rw [e,pairSnd_pair] at last
  obtain ⟨w,d⟩ := trailing u last
  have b : y=Cylinder.code M w := e.trans (congrArg (pair (Cylinder.desc M)) d)
  rw [b]
  exact code_member M w

set_option maxHeartbeats 800000 in
theorem in_pool (pt : Point M F B K C x) (g : best M x B z) :
    pairFst z∈Cylinder.block M x.length ∧
    shortest (pairFst z) (pairSnd z) ∧
    (∀ t≥B, price M (pairFst z) t=(pairSnd z).length) ∧
    (∀ y : Bits, header M <+: y → y.length=x.length →
      ∀ c, Full y c → (pairSnd z).length≤c.length) := by
  obtain ⟨_,b,d,q,l⟩ := g
  have k := pt.horizontal.2.2.1
  have h := pt.horizontal.1
  have pre := (exactly_past k h b).mp d
  have m (y : Bits) (u : header M <+: y) (size : y.length=x.length)
      (c : Bits) (v : Full y c) : (pairSnd z).length≤c.length := by
    rw [l]
    exact smaller ⟨y,size,(exactly_past k h size).mpr u,c,v,le_rfl⟩
  have n := member pre q.1
  rw [b] at n
  refine ⟨n,⟨q,m _ pre b⟩,fun t s => ?_,m⟩
  have r : arrival M (pairFst z) ((header M).length+1) B :=
    (same_arrival k (by rw [spatial,(old_cross M _ k).1] at d;exact d)).2
  obtain ⟨y,v,j,c,a,g⟩ := paid q M t
  refine le_antisymm (smaller (candidate q M _)) ?_
  exact (m y ((exactly_past r pre v).mp (before M j s)) (v.trans b) c a).trans g

def printed (M : TM j) (J : Bits → Bits) (x : Bits) := J (panelAt M x.length)
theorem print_fp (M : TM j) (h : J∈FP) : printed M J∈FP :=
  mem_FP_comp (mem_FP_pair ((UnaryFn.length id_mem_FP).replicate_mem_FP true)
    (constFn_mem_FP (header M))) h

def seated (M : TM j) (B K C : ℕ) (F : Bits → Bits) (n : ℕ) (v : Bits) :=
  let x := pairFst v
  let c := pairSnd v
  v=pair x c ∧ x.length=n ∧ x∈Cylinder.block M n ∧ Point M F B K C x ∧
  shortest x c ∧ n^3<c.length ∧
  (∀ t≥B, price M x t=c.length) ∧
  (∀ y : Bits, header M <+: y → y.length=n → ∀ z, Full y z → c.length≤z.length)

set_option maxHeartbeats 900000 in
theorem select {n : ℕ}
    (available : Cylinder.overhead M≤n ∧ ∀ x∈Cylinder.block M n, x.length=n ∧ Point M F B K C x)
    (algorithm : ∀ x : Bits, Full x (F x) → ∀ t, best M x t (J (state M x t))) :
    seated M B K C F n (J (panelAt M n)) := by
  obtain ⟨wide,f⟩ := available
  have u := (Cylinder.fraction M n wide).2.1
  obtain ⟨x,d⟩ := Finset.card_pos.mp ((Nat.two_pow_pos _).trans_eq u.symm)
  obtain ⟨l,pt⟩ := f x d
  have k := algorithm x pt.vertical.2.1.1 B
  rw [front pt.horizontal.2.2.1 pt.horizontal.1,l] at k
  obtain ⟨m,a,w,h⟩ := in_pool pt k
  rw [l] at m h
  obtain ⟨b,p⟩ := f _ m
  have r := lt_of_not_ge (mt (charge a).mpr p.vertical.1)
  rw [b] at r
  exact ⟨k.1,b,m,p,a,r,w,h⟩

end
end KnotRoundTrip.Next.Crossing
