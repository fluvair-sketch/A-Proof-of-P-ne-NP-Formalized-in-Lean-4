import CrossingCertificate

/-! Same short length, same program, same prefix history, same original budget. The last informative read changes the outer holonomy obstruction and K15 simultaneously. The inner system has the opposite quantifier. A common FP trivialization of the inner problems can coexist with a universal outer obstruction. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

variable {F J R I G D : Bits → Bits} {B K C : ℕ}
def shiftAt (I G D : Bits → Bits) (M : TM j) (x : Bits) (t : ℕ) :=
  ∀ i : ℕ,
    let z := outerAt G M x i (x.length^3)
    Board z ∧ (coherent z ↔ i≤t) ∧ (blocks z ↔ t < i) ∧
      (shown z ↔ t < i) ∧ (Fourth.slots z true=19 ↔ t < i) ∧
      (innerAll I D M x i (x.length^3) ↔ t < i) ∧
      ∀ r : ℤ, r≠0 → (Fourth.extensionAt z true r ↔ t < i)

theorem shift (p : individual I) (q : aggregate G) (w : readerFor D)
    (pt : Point M F B K C x) (d : delivered M F J R x t) :
    shiftAt I G D M x t := by
  obtain ⟨_,_,_,_,before,later,_⟩ := d
  intro i
  have r : x.length^3<price M x i ↔ t < i :=
    ⟨fun h => lt_of_not_ge fun l => Nat.not_le_of_lt h (before i l),
      fun h => (later i h).1⟩
  obtain ⟨a,b,c,g,k⟩ := price_signal pt.vertical.2.1.1 q M i (x.length^3)
  exact ⟨q.2.1 _,b.trans (by rw [←not_lt, r,not_lt]),a.trans r,c.trans r,g.trans r,
    (polarity p q w ..).symm.trans (a.trans r),fun _ v => (k _ v).trans r⟩

def stablePrice (I G D : Bits → Bits) (M : TM j) (B n : ℕ) (v : Bits) :=
  let x := pairFst v
  let c := pairSnd v
  n^3<c.length ∧ blocks (I (pair x c)) ∧ ∀ i≥B, ∀ b,
    let z := outerAt G M x i b
    (blocks z ↔ b<c.length) ∧ (coherent z ↔ c.length≤b) ∧
      (shown z ↔ b<c.length) ∧ (innerAll I D M x i b ↔ b<c.length)

theorem permanent (p : individual I) (q : aggregate G) (w : readerFor D)
    (c : seated M B K C F n x) : stablePrice I G D M B n x := by
  obtain ⟨_,_,_,_,h,l,g,_⟩ := c
  refine ⟨l,(p.2.2 ..).mpr h.1,fun i e b => ?_⟩
  obtain ⟨a,u,t,_⟩ := price_signal h.1 q M i b
  rw [g i e] at a u t
  exact ⟨a,u,t,(polarity p q w ..).symm.trans a⟩

def all_scales (M : TM j) :=
  ∃ (F J R I G D : Bits → Bits) (B K C N : ℕ),
    F∈FP ∧ J∈FP ∧ R∈FP ∧ printed M J∈FP ∧ contest R ∧ individual I ∧ aggregate G ∧
    readerFor D ∧ 0<K ∧ 0<C ∧
    ∀ n≥N, ∃ t, Trial M F J R B K C n t ∧
      stablePrice I G D M B n (J (panelAt M n)) ∧
      ∀ x∈Cylinder.block M n, shiftAt I G D M x t

set_option maxHeartbeats 900000 in
theorem at_black_point (e : Complexity.P=Complexity.NP)
    (d : M.DecidesInTime Shore.Q T) (s : BigO T (·^a)) :
    all_scales M := by
  obtain ⟨F,J,R,B,K,C,N,f,g,r,u,v,k,c,h⟩ := intersection e d s
  obtain ⟨I,p⟩ := inner
  obtain ⟨G,q⟩ := outer r v
  obtain ⟨D,w⟩ := choose_all e
  refine ⟨F,J,R,I,G,D,B,K,C,N,f,g,r,u,v,p,q,w,k,c,fun n l => ?_⟩
  obtain ⟨t,b⟩ := h n l
  refine ⟨t,b,permanent p q w b.2.2.1,fun x a => ?_⟩
  have elem := b.2.2.2 x a
  exact shift p q w elem.2.1 elem.2.2.2.1

theorem same_assumption (e : Complexity.P=Complexity.NP) :
    ∃ (j a : ℕ) (M : TM j), Bypass.timed M a ∧ all_scales M ∧
      (∃ G : ℕ → TM j, G 0=M ∧ (∀ k, Bypass.timed (G k) a) ∧
        (∀ k, ∃ c, Bypass.bound (G k) (G (k+1)) c) ∧ StrictMono (fun k => Bypass.shortOn (G k)) ∧
        ∀ m n : ℕ, m<n → header (G m)∈Bypass.shortOn (G n) ∧
          Bypass.apart (header (G m)) (header (G n))) := by
  obtain ⟨j,M,_,_,_,_,_,⟨a,T,d,f⟩,_⟩ := fixed_machine e
  exact ⟨j,a,M,⟨T,d,f⟩,at_black_point e d f,Bypass.sequence ⟨T,d,f⟩⟩

end
end KnotRoundTrip.Next.Crossing
