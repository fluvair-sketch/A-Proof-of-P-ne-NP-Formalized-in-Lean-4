import OwnCostFloor

/-! A uniform tradeoff for one and the same trace problem. The
circuit answering physical queries need not be uniform. We use
only its truth values on the fitted subdomain of a single packet. -/
namespace CoastlineQ.Own.TracePrice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native (Bits NativeFits ActualTraceInv query width)
open Quant Contest
open scoped Classical
noncomputable section

def Exact (A : TM j) (x : Qualified A) (G : RawCircuit) :=
  let P := packet A x
  ∀ t m a v, NativeFits P.w t m a →
    (inv P G t m a v=true ↔ ActualTraceInv P.D.toTM P.cfg t m a v)

def count (n : ℕ) := 16*n+29

variable {j c B n τ : ℕ} {A : TM j} {x : Qualified A}
    {T : ℕ → ℕ} {G : RawCircuit}

theorem pays (held : Lock A x τ B) (reads : Exact A x G) : B<G.encode.length := by
  have neg := (Own.legal A x).2
  obtain ⟨b,heads,bound⟩ := neg.space
  obtain ⟨t,f,r,h,q⟩ := neg.trace
  apply price_all A x (C:=G) held
  intro row _
  exact Coast.Native.indexedTrace_all_raw_tests _ _ _ _ _ _ _ _
    (inv (packet A x) G) (by decide : 0<2) heads bound r h q reads row

theorem gate_bill {w v : ℕ} (wf : G.WellFormed (width w))
    (size : G.length≤v+4) (eq : w=2*n+3) :
    G.encode.length≤2*(14*n+v+33)^2 := by
  apply (RawCircuit.encode_length_le _ _ G rfl wf.2).trans
  have h : width w+G.length+2≤14*n+v+33 := by unfold width;omega
  apply le_trans _ (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left h 2))
  nlinarith

def tiny (c m : ℕ) := 2^(m/(256*c))

theorem expense (pos : 0<c) :
    ∃ H, ∀ n≥H, 2*(14*n+tiny c (count n)+33)^2≤Contest.allowance c n := by
  obtain ⟨H,g⟩ := Growth.beats (4*c) (by omega) 64 1
  refine ⟨max H 2,fun n big => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp big
  let k := n/(4*c)
  have high : 64*(n+1)≤2^k := by simpa only [pow_one] using g n a
  have low : count n/(256*c)≤k := by
    let u := count n/(256*c)
    have e : 256*c*u≤count n := Nat.mul_div_le _ _
    have f : 4*c*u≤n := by unfold count at e;rw [Nat.mul_assoc] at e ⊢;omega
    exact (Nat.le_div_iff_mul_le (by omega : 0<4*c)).mpr
      ((Nat.mul_comm ..).trans_le f)
  have step : tiny c (count n)≤2^k := Nat.pow_le_pow_right (by decide) low
  have base : 3≤k := by
    by_contra! s
    have l := Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega : k≤2)
    omega
  have top : 2*k+3≤n/c := by
    have l : 4*k≤n/c := (Nat.le_div_iff_mul_le pos).mpr (by
      rw [show 4*k*c=k*(4*c) by ring]
      exact Nat.div_mul_le_self ..)
    omega
  calc
    _ ≤ 2*(2*2^k)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
    _ = 2^(2*k+3) := by rw [pow_add,Nat.mul_comm 2 k,pow_mul];ring
    _ ≤ 2^(n/c) := Nat.pow_le_pow_right (by decide) top
    _ ≤ _ := Nat.le_add_left .. 

theorem no_reader (h : Fixed j A T c) :
    ∃ N, ∀ n≥N, ∀ y : Bits, y.length=spare A T n →
      ∃ x : Qualified A, (family A).packet x=inputAt A T n y ∧ length A x=n ∧
        ∀ G : RawCircuit, G.WellFormed (width (packet A x).w) → Exact A x G →
          tiny c (count n)+4<G.length := by
  obtain ⟨H,u⟩ := expense h.positive
  obtain ⟨L,q⟩ := h.share
  refine ⟨max H L,fun n l y f => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp l
  obtain ⟨x,e,sz,d⟩ := (q n b).2 y f
  refine ⟨x,e,sz,fun G wf exactG => lt_of_not_ge fun cheap => ?_⟩
  have clk : (packet A x).w=2*n+3 := by rw [Size.clock,sz]
  exact Nat.not_le_of_lt (pays d exactG) ((gate_bill wf cheap clk).trans (u n a))

def Sliced (L : Language) :=
  ∀ (j : ℕ) (A : TM j) (x : Qualified A) t m a v,
    NativeFits (packet A x).w t m a →
    (pair ((family A).packet x) (query (machine A) (packet A x).w t m a v)∈L ↔
      ActualTraceInv (machine A).toTM (packet A x).cfg t m a v)

theorem hard {L : Language} (read : Sliced L) (h : Fixed j A T c) :
    ∃ N, ∀ n≥N, ∃ z : Bits, z.length=n ∧ ∀ G : RawCircuit,
      G.WellFormed (14*n+27) →
      (∀ q : Bits, q.length=14*n+27 → (Binary.observe G q=true ↔ pair z q∈L)) →
      tiny c (count n)+4<G.length := by
  obtain ⟨N,p⟩ := no_reader h
  refine ⟨N,fun n l => ?_⟩
  obtain ⟨x,_,eq,fail⟩ := p n l (List.replicate _ false) List.length_replicate
  have w : width (packet A x).w=14*n+27 := by
    rw [Size.clock A x,eq];unfold width;omega
  refine ⟨(family A).packet x,eq,fun C wf test => fail C (by rwa [w]) ?_⟩
  let P := packet A x
  intro t m a v valid
  exact (test _ ((Coast.Native.fixed (raw:=P.D) (w:=P.w) (t:=t) m a v).trans w)).trans
    (read j A x t m a v valid)

end
end CoastlineQ.Own.TracePrice
#print axioms CoastlineQ.Own.TracePrice.pays
#print axioms CoastlineQ.Own.TracePrice.no_reader
#print axioms CoastlineQ.Own.TracePrice.hard
