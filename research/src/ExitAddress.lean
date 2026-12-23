import ExitAlphabet

/-! Identify both physical marker positions and the real output
head. Comparisons are on stored bits; only decoded heads are
subsequently bounded and inverted. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

open Coast.Native
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant (Packet rows yes reader value)
open CoastlineQ.Quant
open CoastlineQ.NativeJoin (Loc Old prior heads_available prior_at)
variable {P : Packet} {F : Rule P.D.toTM} {r : Bits}

open BoolFormula (var tru fls conj disj neg)
open Coast.Table (atBit)
variable {D : TMDesc} {m : Meta D.toTM.Q} {a : Addr} {v : Ink}

def flag (x : Writable) : Bool := match x with | .work _ => false | .out _ => true
theorem split (x : Writable) (w : ℕ) :
    keepAddressBits w x=[flag x]++Nat.toBits w (num x) := by cases x <;> rfl
def belongs (w j i : ℕ) :=
  disj (neg (word j (initialValueBits Γ.start))) (word i (Nat.toBits w 0))
def pairOk (w : ℕ) :=
  conj (belongs w (7*w+2) (5*w+1)) (belongs w (7*w+4) (6*w+2))
def inputOk (P : Packet) (F : Rule P.D.toTM) :=
  conj (conj (testStates P.D P.w (states P.D F.valid))
    (disj (neg (testStates P.D P.w (states P.D F.armed)))
      (word (4*P.w) (Nat.toBits P.w 1)))) (pairOk P.w)

theorem at_one (D : TMDesc) (w t : ℕ) (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    (word (4*w) (Nat.toBits w 1)).eval (atBit (query D w t m a v))=true ↔
    Nat.toBits w m.outHead=Nat.toBits w 1 := by
  let first := Nat.toBits w t ++ Nat.toBits w m.state.val ++ Nat.toBits w m.inputHead ++
    Nat.toBits w m.workHead
  let tail := (keepAddressBits w (a 0) ++ keepAddressBits w (a 1)) ++
    (initialValueBits (v 0) ++ initialValueBits (v 1))
  apply field first _ tail
  · simp only [format,typedInvHeader,first,tail,List.append_assoc]
  · simp only [first,List.length_append,Nat.length_toBits];omega
  simp [Nat.length_toBits]

theorem pair_read (D : TMDesc) (w t : ℕ) (m : Meta D.toTM.Q) (a : Addr) (v : Ink) :
    (pairOk w).eval (atBit (query D w t m a v))=true ↔
    ∀ i, marker w (a i) (v i) := by
  let H := typedInvHeader D w t m
  let x := query D w t m a v
  let f := keepAddressBits w (a 0)
  let g := keepAddressBits w (a 1)
  let p := initialValueBits (v 0)
  let q := initialValueBits (v 1)
  have h : x=H++(f++g)++(p++q) := format m a v
  have hl : H.length=5*w := head_size m
  have hl₁ : f.length=w+1 := address_size _
  have hl₂ : g.length=w+1 := address_size _
  have pl : p.length=2 := val_size _
  have ql : q.length=2 := val_size _
  have u : (word (7*w+2) (initialValueBits Γ.start)).eval (atBit x)=true ↔ v 0=Γ.start := by
    refine (field (H++(f++g)) p q ?_ ?_ (pl.trans (val_size _).symm)).trans
      (symbols.eq_iff)
    · simp only [h,List.append_assoc]
    simp only [List.length_append];omega
  have b : (word (7*w+4) (initialValueBits Γ.start)).eval (atBit x)=true ↔ v 1=Γ.start := by
    refine (field (H++(f++g)++p) q [] ?_ ?_ (ql.trans (val_size _).symm)).trans
      (symbols.eq_iff)
    · simp only [h,List.append_assoc,List.append_nil]
    simp only [List.length_append];omega
  have l : (word (5*w+1) (Nat.toBits w 0)).eval (atBit x)=true ↔
      Nat.toBits w (num (a 0))=Nat.toBits w 0 := by
    apply field (H++[flag (a 0)]) _ (g++p++q)
    · simp only [h,f,split,List.append_assoc]
    · simp only [List.length_append,List.length_singleton];omega
    simp [Nat.length_toBits]
  have r : (word (6*w+2) (Nat.toBits w 0)).eval (atBit x)=true ↔
      Nat.toBits w (num (a 1))=Nat.toBits w 0 := by
    apply field (H++f++[flag (a 1)]) _ (p++q)
    · simp only [h,g,split,List.append_assoc]
    · simp only [List.length_append,List.length_singleton];omega
    simp [Nat.length_toBits]
  change (pairOk w).eval (atBit x)=true ↔ _
  simp only [pairOk,belongs,BoolFormula.eval,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',←Bool.not_eq_true,u,b,l,r,marker]
  constructor
  · rintro ⟨h,g⟩ i
    fin_cases i
    · exact h.resolve_left ∘ not_not.mpr
    exact g.resolve_left ∘ not_not.mpr
  exact fun s => ⟨imp_iff_not_or.mp (s 0),imp_iff_not_or.mp (s 1)⟩

theorem meets (h : Stop.Codec P) (F : Rule P.D.toTM) (t : ℕ)
    (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink) :
    (inputOk P F).eval (atBit (query P.D P.w t m a v))=true ↔ keep P F m a v := by
  simp only [inputOk,BoolFormula.eval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
    ←Bool.not_eq_true,check_states h.fit,at_one,pair_read,keep,and_assoc,imp_iff_not_or]

end
end KnotRoundTrip.Next.Shore.Verdict
