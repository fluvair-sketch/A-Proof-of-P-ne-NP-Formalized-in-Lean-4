import OwnMenuTwin

/-! One genuine transition versus one common, locally authorized
but unreachable transition. No change in the candidate language or
in the two observable addresses separates these two transition tests. -/
namespace CoastlineQ.Own.Menu
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next.Coast.Native (Bits)
open Quant Backward AllBack
open scoped Classical
noncomputable section

variable {j c n τ s B h b : ℕ} (A : TM j) (q v : (machine A).toTM.Q)
  (x : Qualified A) {T : ℕ → ℕ}

def branch (s h b : ℕ) :=
  ∀ dir, Nonempty (Lineage.Walk (packet A x) (jointly (packet A x) b) s h
      (addr j dir) ⟨metaAt A q,ink ((family A).packet x) dir⟩)

theorem walk (e : Entry A q x τ s B) (wide : Time.ready j A≤length A x)
    (sup : Menu.support A q x s h b) : branch A q x s h b := by
  intro dir
  have bound := fit A q x wide e.time dir
  have bad := absent A q x e s (addr j dir) (ink ((family A).packet x) dir)
  have ok := (Own.legal A x).2
  have le := Lineage.shallow (P:=packet A x)
    (n:=⟨metaAt A q,ink ((family A).packet x) dir⟩) ok.stateFits ok.space bound (sup dir) bad
  exact Lineage.walk ok.stateFits ok.space (joint_closed _ _) le e.time.le bound (sup dir) bad

def contrast (s h b m : ℕ) :=
  ∃ (z : Cfg 1 (machine A).toTM.Q) (r : Lineage.Row (packet A x)),
    Real A v x s z ∧ Write A q x s r ∧
    (∀ t a w, ¬ KnotRoundTrip.Next.Coast.Native.ActualTraceInv (k:=2)
      (machine A).toTM (packet A x).cfg t (metaAt A q) a w) ∧
    (∀ dir, nodeKey A v x s dir≠nodeKey A q x s dir) ∧
    (∀ C, candidate (packet A x) C → C.encode.length≤m →
      (∀ dir, Binary.observe C (nodeKey A v x s dir)=true ∧
        Binary.observe C (nodeKey A q x s dir)=true) ∧
      Lineage.Kept (packet A x) (allowed C) s 0 (addr j false) r ∧
        (r.post (addr j false)).key (s+1) (addr j false)∈allowed C) ∧
    Lineage.Kept (packet A x) (jointly (packet A x) b) s h (addr j false) r ∧
    (r.post (addr j false)).key (s+1) (addr j false)∈layer (packet A x) (jointly (packet A x) b) (h+1) ∧
    branch A q x s h b

theorem together (e : Entry A q x τ s B) (wide : Time.ready j A≤length A x)
    (ne : v≠q) (neg : ∃ z, Real A v x s z) (sup : Menu.support A q x s h b)
    {m : ℕ} (pay : ∀ k≤m, Contest.penalty (length A x) k≤B) : contrast A q v x s h b m := by
  obtain ⟨z,act⟩ := neg
  obtain ⟨r,u⟩ := write A q x e wide
  have deep := u.layers sup
  refine ⟨z,r,act,u,absent A q x e,different A q x v ne wide e.time,
    ?_,deep.1,deep.2,walk A q x e wide sup⟩
  intro C g short
  have fee := pay _ short
  exact ⟨fun dir => ⟨truth A v x act wide e.time C g dir,accepted A q e C g fee dir⟩,
    u.fiber e C g fee⟩

def statement (T : ℕ → ℕ) (c : ℕ) :=
  ∃ N, ∀ n≥N, n/2≤spare A T (pin q.val) n ∧
    ∀ y : Bits, y.length=spare A T (pin q.val) n →
    ∃ x : Qualified A, (family A).packet x=inputAt A T (pin q.val) n y ∧ length A x=n ∧
      Entry A q x (Contest.elapsed A T n-5) (moment A T n) (Contest.allowance c n) ∧
      contrast A q v x (moment A T n) (reach c n) (reach c n) (2^(n/(2*c)))

theorem across (fixed : Menu.Fixed A q T c) (neg : Zeros A v) (ne : v≠q) :
    statement A q v T c := by
  obtain ⟨k,M,filters⟩ := AllBack.pinned A fixed.norm
  obtain ⟨K,grant⟩ := AllBack.room fixed.positive (constant A k)
  obtain ⟨H,fee⟩ := Contest.room fixed.positive
  obtain ⟨N,get⟩ := fixed.common
  refine ⟨max (max M K) (max H (max N (Time.ready j A))),fun n l => ?_⟩
  obtain ⟨a,u⟩ := max_le_iff.mp l
  obtain ⟨p,r⟩ := max_le_iff.mp a
  obtain ⟨f,g⟩ := max_le_iff.mp u
  obtain ⟨z,w⟩ := max_le_iff.mp g
  obtain ⟨free,chosen⟩ := get n z
  refine ⟨free,fun y len => ?_⟩
  obtain ⟨x,word,size,e⟩ := chosen y len
  have wide := w.trans_eq size.symm
  obtain ⟨D,good,filter,small⟩ := filters x (p.trans_eq size.symm)
  have sup : Menu.support A q x (moment A T n) (reach c n) (reach c n) :=
    Menu.paid A q x good filter small e wide (by rw [size];exact grant n r)
  have event := real A q x v fixed.exactRun fixed.event neg e size
  exact ⟨x,word,size,e,together A q v x e wide ne event sup (by rw [size];exact fee n f)⟩

theorem main (eq : Complexity.P=Complexity.NP) :
    ∃ (j : ℕ) (A : TM j) (q v : (machine A).toTM.Q) (T : ℕ → ℕ) (c : ℕ),
      Menu.Fixed A q T c ∧ Zeros A v ∧ v≠q ∧ statement A q v T c ∧
      ∃ H, ∀ n≥H, 2^(n/(4*c))<T n ∧ T n≤2^(n/128) := by
  obtain ⟨k,M,t,d,f⟩ := fixed_state eq
  have g := fixed_zeros M
  have e := RealZero.ne M
  exact ⟨_,_,_,_,_,_,f,g,e,across _ _ _ f g e,f.cost⟩

end
end CoastlineQ.Own.Menu
#print axioms CoastlineQ.Own.Menu.walk
#print axioms CoastlineQ.Own.Menu.together
#print axioms CoastlineQ.Own.Menu.main
