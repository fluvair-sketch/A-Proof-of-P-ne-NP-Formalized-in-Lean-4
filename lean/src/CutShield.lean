import CutRows

/-! A second, inexpensive predicate respects the actual prefix
and the physical finalizer even on counterfactual updates. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

variable {F : Verdict.Rule P.D.toTM}

structure Shield (P : Packet) (F : Verdict.Rule P.D.toTM) (j : ℕ)
    (A : BoolInv 2 P.D.toTM.Q) : Prop where
  control : ∀ t m a v, A t m a v=true → Verdict.keep P F m a v
  exact : ∀ t m a v, NativeFits P.w t m a → A t m a v=true → t≤j → Known P t m a v
  accepts : ∀ t m a v, t<2^P.w → Verdict.keep P F m a v →
    (t≤j → NativeFits P.w t m a ∧ Known P t m a v) → A t m a v=true

def bound (P : Packet) (u : ℕ) :=
  Verdict.scale P.D*(P.w+1)+Slim.count P.w u (2^u)+40*(P.w+1)

theorem timed (D : TMDesc) (w t j : ℕ) (u : t<2^w) (v : j<2^w)
    (m : Meta D.toTM.Q) (a : Addr) (z : Ink) :
    (Words.cmp false 0 (Nat.toBits w j)).eval (Coast.Table.atBit (query D w t m a z))=true ↔
    t≤j := by
  have l (x : Bits) : (Words.cmp false 0 (Nat.toBits w j)).eval
      (Coast.Table.atBit (Nat.toBits w t++x))=true ↔ t≤j := by
    simpa only [List.length_nil,List.nil_append,Nat.fromBits_toBits v,Nat.fromBits_toBits u,
      Bool.false_eq_true,ite_false] using
      Words.eval false [] (Nat.toBits w t) (Nat.toBits w j) x (by simp [Nat.length_toBits])
  simp only [format,typedInvHeader,List.append_assoc];exact l _

theorem circuit (h : Limited P B) (e : B+j<2^u) (q : Stop.Codec P)
    (fit : P.D.w<u+1) (l : u+1≤P.w) (F : Verdict.Rule P.D.toTM) :
    ∃ G : BoolFormula, Groups.legal (Coast.Native.width P.w) G ∧
      G.size+32*(P.w+1)≤bound P u ∧
      Shield P F j (reader P id (Groups.labels (Coast.Native.width P.w) G)) := by
  obtain ⟨X,r,p,s⟩ := across h e fit l
  let test := Words.cmp false 0 (Nat.toBits P.w j)
  let G := BoolFormula.conj (Verdict.inputOk P F) (.disj (.neg test) X)
  have good : Groups.legal (Coast.Native.width P.w) G := by
    intro i t
    simp only [G,BoolFormula.vars,Finset.mem_union] at t
    rcases t with v|v|v
    · exact Verdict.vars P F _ v
    · have z := Words.shape v
      rw [Nat.length_toBits] at z;unfold Coast.Native.width;omega
    exact r _ v
  have cost : test.size≤3*P.w+1 := by
    simpa only [Nat.length_toBits] using Words.cost false 0 (Nat.toBits P.w j)
  have len : G.size+32*(P.w+1)≤bound P u := by
    have := Verdict.size_bound P F
    simp only [G,BoolFormula.size,bound];omega
  have jlt : j<2^P.w := lt_of_lt_of_le (by omega : j<2^u)
    (Nat.pow_le_pow_right (by decide) (by omega))
  let S := Groups.labels (Coast.Native.width P.w) G
  have law (t) (m : Meta P.D.toTM.Q) (a : Addr) (v : Ink) :
      reader P id S t m a v=true ↔ Verdict.keep P F m a v ∧
        (test.eval (Coast.Table.atBit (query P.D P.w t m a v))=true →
        X.eval (Coast.Table.atBit (query P.D P.w t m a v))=true) := by
    rw [CoastlineQ.Quant.read,id_eq,Groups.mem,and_iff_right (fixed _ _ _)]
    simp only [G,BoolFormula.eval,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',
      ←Bool.not_eq_true,Verdict.meets q,imp_iff_not_or]
  refine ⟨G,good,len,⟨fun _ _ _ _ v => ((law _ _ _ _).mp v).1,?_,?_⟩⟩
  · intro t m a v f b k
    exact ((s _ _ _ _ f).mp (((law _ _ _ _).mp b).2
      ((timed _ _ _ _ f.1 jlt _ _ _).mpr k))).2
  intro t m a v f b k
  refine (law _ _ _ _).mpr ⟨b,fun w => ?_⟩
  have g := (timed _ _ _ _ f jlt m a v).mp w
  exact (s _ _ _ _ (k g).1).mpr ⟨g,(k g).2⟩

end
end KnotRoundTrip.Next.Shore.Cut
