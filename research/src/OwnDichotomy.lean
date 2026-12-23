import OwnTraceAll
import OwnTracePad
import OwnRestrict

/-! A conditional, almost-everywhere lower bound on genuine
nonuniform fan-in-two circuits for a single fixed E language.
The implication is a dichotomy. It does not settle either side. -/
namespace CoastlineQ.Own.TracePrice
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next
open Coast.Native (Bits query)
open Quant Contest
open scoped Classical
noncomputable section

def prefixed (L : Language) (a : Bits) : Language := {x | a ++ x∈L}
abbrev sliceAt (r : ℕ) := prefixed TraceEval.Whole (TraceEval.head r)

private theorem reframe {L : Language} (pre : Bits) (h : ∀ (j : ℕ) (A : TM j) (p t : ℕ) m a v,
    Coast.Native.NativeFits (Shore.span A p) t m a →
    (pre ++ pair (Shore.page A p) (query (machine A) (Shore.span A p) t m a v)∈L ↔
      Coast.Native.ActualTraceInv (machine A).toTM
        (PNPBlueprint.FixedAlternation.rawCompilerCheckpoint A (Shore.suffix p)) t m a v)) : Sliced (prefixed L pre) := by
  intro j A x t m a v fit
  change Coast.Native.NativeFits (2*(Shore.page A x.val).length+3) t m a at fit
  change pre ++ pair (Shore.page A x.val)
    (query (machine A) (2*(Shore.page A x.val).length+3) t m a v)∈L ↔ _
  rw [←Shore.time_level] at fit ⊢
  exact h _ A x.val t m a v fit

theorem on_prefix (r : Fin 16) : Sliced (sliceAt r.val) :=
  reframe (L:=TraceEval.Whole) (TraceEval.head r) (fun _ A d _ _ _ v fit =>
    TraceEval.pad_iff A d r.val r.isLt (v:=v) fit)

theorem upper : singleExp TraceEval.Whole :=
  exponential TraceEval.pad_mem

/-- The cutoff precedes the universal choice of an ordinary circuit.
The prefix may depend on the input length. -/
theorem baseHard (collapse : Complexity.P=Complexity.NP) :
    ∃ d H : ℕ, 0<d ∧ ∀ m≥H, ∃ (pre : Bits) (w : ℕ), 0<w ∧ pre.length+w=m ∧
      ∀ G : RawCircuit, G.WellFormed w →
      (∀ q : Bits, q.length=w → (Binary.observe G q=true ↔ pre++q∈TraceEval.Whole)) →
      2^(m/d)+4<G.length := by
  obtain ⟨_,_,_,c,h⟩ := Contest.exponential collapse
  choose N bad using fun r : Fin 16 => hard (on_prefix r) h
  let H := Finset.univ.sup N
  refine ⟨512*c,16*H+33,Nat.mul_pos (by decide) h.positive,fun m l => ?_⟩
  obtain ⟨n,u,r,s,y,e⟩ := residue H m l
  let i : Fin 16 := ⟨r,s⟩
  have wide : N i≤n := (Finset.le_sup (f:=N) (Finset.mem_univ i)).trans u
  obtain ⟨z,len,b⟩ := bad i n wide
  let pre := TraceEval.head r ++ delimit z
  have eq : pre.length+(14*n+27)=m := by
    unfold pre; rw [List.length_append,TraceEval.head_length,delimit_length,len]
    unfold count at y
    omega
  refine ⟨pre,14*n+27,by omega,eq,fun G w test => ?_⟩
  apply lt_of_le_of_lt (Nat.add_le_add_right (move h.positive e) 4)
  apply b G w
  intro q a
  simpa only [sliceAt,prefixed,Set.mem_ofPred_eq,pre,pair,List.append_assoc,i] using test q a

def decidesAt {m k : ℕ} [NeZero m] (L : Language) (F : Circuit Basis.andOr2 m 1 k) :=
  ∀ x : Bits, ∀ h : x.length=m, F.eval (BitString.ofList x h) 0=true ↔ x∈L

def lower (L : Language) :=
  ∃ d H : ℕ, 0<d ∧ ∀ m≥H, ∀ [NeZero m] (k : ℕ) (F : Circuit Basis.andOr2 m 1 k),
    decidesAt L F → 2^(m/d)<F.size

theorem circuits (collapse : Complexity.P=Complexity.NP) : lower TraceEval.Whole := by
  obtain ⟨d,H,p,h⟩ := baseHard collapse
  refine ⟨d,H,p,fun m l _ k F ok => ?_⟩
  obtain ⟨pre,w,pos,len,b⟩ := h m l
  obtain ⟨G,well,fee,eq⟩ := Restrict.slice pre w pos len F
  have bill := b G well (fun x width => by
    rw [eq _ width]
    exact ok _ _)
  omega

theorem size (collapse : Complexity.P=Complexity.NP) :
    ∃ d H : ℕ, 0<d ∧ ∀ s, TraceEval.Whole∈Complexity.SIZE s →
      ∀ m≥H, 2^(m/d)<s m := by
  obtain ⟨d,H,p,h⟩ := baseHard collapse
  refine ⟨d,H,p,fun s ok m l => ?_⟩
  obtain ⟨pre,w,pos,len,b⟩ := h m l
  obtain ⟨G,well,fee,test⟩ := Restrict.prefix_family ok pre w pos
  rw [len] at fee
  have := b G well test
  omega

theorem outside (collapse : Complexity.P=Complexity.NP) :
    TraceEval.Whole∉Complexity.PPoly := by
  obtain ⟨d,H,p,h⟩ := size collapse
  intro poly
  obtain ⟨q,v⟩ := Set.mem_iUnion.mp poly
  have b : PolyBound (fun n => q.eval n) := ⟨q,fun _ => le_rfl⟩
  obtain ⟨K,a,cheap⟩ := b.exists_mul_pow_bound
  obtain ⟨N,f⟩ := Growth.beats d p K a
  exact Nat.not_le_of_lt (h _ v _ (le_max_left H N))
    ((cheap _).trans (f _ (le_max_right H N)))

theorem alternative : singleExp TraceEval.Whole ∧
    (Complexity.P≠Complexity.NP ∨ (lower TraceEval.Whole ∧ TraceEval.Whole∉Complexity.PPoly)) := by
  refine ⟨upper,?_⟩
  by_cases h : Complexity.P=Complexity.NP
  · exact .inr ⟨circuits h,outside h⟩
  exact .inl h

theorem transfer (h : ¬lower TraceEval.Whole) : PNP.ArithmeticTransfer.SourceTransfer := by
  intro supply
  exact (h (circuits (Source.supply supply))).elim

end
end CoastlineQ.Own.TracePrice
#print axioms CoastlineQ.Own.TracePrice.circuits
#print axioms CoastlineQ.Own.TracePrice.size
#print axioms CoastlineQ.Own.TracePrice.outside
#print axioms CoastlineQ.Own.TracePrice.alternative
#print axioms CoastlineQ.Own.TracePrice.transfer
