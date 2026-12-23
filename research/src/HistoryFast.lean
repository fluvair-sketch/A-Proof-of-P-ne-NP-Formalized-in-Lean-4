import HistoryTrace
import Complexitylib.Classes.P.Cobham.Internal.Reverse

/-! A polynomial-time computation has a polynomial-time emitted
crossing word, even with nonmonotone output and transient reversals.
Conversely, an FP device emitting any genuine chronological word
determines the original truth value in ordinary P. -/
namespace KnotRoundTrip.Next.History
open Complexity
open scoped Classical
noncomputable section
open B2 (Diagram)
variable {r : ℕ} (M : TM r)

theorem observed {f : W → W} {n : W → ℕ} (u : f∈FP) (p : UnaryFn n) :
    FPPred (fun z => readStep M (M.toOracleTM.initCfg (f z)) (n z)=true) := by
  have o : Sparse.language dry∈P := Sparse.finite _ Set.finite_empty
  have k := Sparse.last_cell (book M) (Sparse.inactive o) (constFn_mem_FP []) u p
  exact k.of_iff (fun _ => decide_eq_true_iff.symm)

def segment (x : W) :=
  let v := readStep M (M.toOracleTM.initCfg (pairFst x))
  change (v (pairSnd x).length) (v ((pairSnd x).length+1))

theorem segment_fp : segment M∈FP := by
  have k := observed M pairFst_mem_FP UnaryFn.index
  have t := observed M pairFst_mem_FP (UnaryFn.index.add (UnaryFn.const 1))
  have a := t.ite_mem_FP (constFn_mem_FP []) (constFn_mem_FP [false])
  have b := t.ite_mem_FP (constFn_mem_FP [true]) (constFn_mem_FP [])
  refine mem_FP_of_eq (k.ite_mem_FP a b) ?_
  intro z
  dsimp only [segment,change]
  generalize (readStep M (M.toOracleTM.initCfg (pairFst z)) (pairSnd z).length)=u
  generalize (readStep M (M.toOracleTM.initCfg (pairFst z)) ((pairSnd z).length+1))=v
  cases u <;> cases v <;> rfl

theorem word_fp {n : W → ℕ} (p : UnaryFn n) : (fun x => rewind M x (n x))∈FP := by
  refine mem_FP_of_eq (flatMap_range_mem_FP (segment_fp M) p.mem_FP) ?_
  intro z
  simp only [List.length_replicate,rewind,events,segment,pairFst_pair,pairSnd_pair]

def kept (M : TM r) (T : ℕ → ℕ) :=
  ∃ f∈FP, ∀ x : W, presents M T x (f x)

theorem machine_word {L : Language} {T : ℕ → ℕ} {d : ℕ}
    (h : M.DecidesInTime L T) (q : BigO T (·^d)) : kept M T := by
  obtain ⟨k,_,v⟩ := PNP.ClockBridge.shifted_clock q
  have n : UnaryFn (fun x : W => (x.length+2)^k) :=
    ((UnaryFn.length id_mem_FP).add (UnaryFn.const 2)).pow_const k
  refine ⟨_,word_fp M n,fun x => ?_⟩
  obtain ⟨y,t,p,c,u,_⟩ := h x
  exact ⟨y,t,p,recorded M c u (p.trans (v _)),u⟩

def endBit (b : Bool) (w : Diagram) := w.reverse.head?.getD b
theorem update_end (a b : Bool) (w : Diagram) :
    endBit a (change a b++w)=endBit b w := by
  rw [endBit,List.reverse_append,endBit]
  cases w.reverse <;> cases a <;> cases b <;> rfl

theorem last {x y : Cfg r M.Q} {n : ℕ} {d : Diagram} (t : Trace M n x y d) :
    endBit (bit x) d=bit y := by
  induction t with
  | stop => rfl
  | tick _ _ ih => rw [update_end];exact ih

theorem agrees {L : Language} {T : ℕ → ℕ} (h : M.DecidesInTime L T)
    {x : W} {d : Diagram} (p : presents M T x d) :
    (endBit false d=true ↔ x∈L) ∧ B2.exp d=(if x∈L then 1 else 0) := by
  obtain ⟨y,k,_,t,f⟩ := p
  obtain ⟨z,n,_,b,g,a,v⟩ := h x
  have m := measured t
  have c := le_antisymm (M.reachesIn_le_halt m.1 b g) (M.reachesIn_le_halt b m.1 f)
  subst n
  have e := TM.reachesIn_right_unique m.1 b
  subst z
  have j := last M t
  have l := m.2.2
  rw [start] at j l
  rw [j,l]
  by_cases p : x∈L
  · simp [p,value,bit,a p]
  simp [p,value,bit,v p]

theorem necessary {L : Language} {T : ℕ → ℕ} (h : M.DecidesInTime L T)
    (f : kept M T) : L∈P := by
  obtain ⟨F,c,v⟩ := f
  have a := FPPred.getBit (mem_FP_comp c reverse_mem_FP) (UnaryFn.const 0)
  apply FPPred.mem_P
  refine a.of_iff (q:=fun x => x∈L) ?_
  intro x
  have p := (agrees M h (v x)).1
  unfold endBit at p
  change ((F x).reverse[0]?).getD false=true ↔ _
  cases r : (F x).reverse <;> rw [r] at p <;> exact p

end
end KnotRoundTrip.Next.History
