import QuantStopCompile

/-! Local problems on unrestricted shared-gate circuits. The only
common interface is the original query spelling. Before halt the
meaning of the original invariant is unchanged. At halt just the
single forbidden output position is tested. -/
namespace CoastlineQ.Quant.Raw
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast
open Native (width Bits invariantOfCode)
open scoped Classical
noncomputable section
variable {P : Packet} {C : RawCircuit} {i : QuantOrigin.Key P.D.toTM} {n m : ℕ}

def labels (w : ℕ) (C : RawCircuit) :=
  (Native.words w).filter fun x => Binary.observe C x=true
theorem mem {x : Bits} {w : ℕ} :
    x∈labels w C ↔ x.length=w ∧ Binary.observe C x=true := by
  rw [labels,Finset.mem_filter,Native.words_iff]

theorem observe {x : Bits} {w : ℕ} (l : x.length=w) :
    value id (labels w C) x=Binary.observe C x := by
  apply Bool.eq_iff_iff.mpr
  rw [value_iff,id_eq,mem,and_iff_right l]

def solves (P : Packet) (i : QuantOrigin.Key P.D.toTM) (C : RawCircuit) :=
  C.WellFormed (width P.w) ∧ Stop.good P id (labels (width P.w) C) i

def fits (P : Packet) (i : QuantOrigin.Key P.D.toTM) (b : ℕ) :=
  ∃ C, solves P i C ∧ C.encode.length≤b
def fitsGates (P : Packet) (i : QuantOrigin.Key P.D.toTM) (b : ℕ) :=
  ∃ C, solves P i C ∧ C.length≤b

theorem equal {D : RawCircuit} (h : ∀ x, x.length=width P.w → D.eval? x=C.eval? x) :
    labels (width P.w) D=labels (width P.w) C := by
  ext x
  rw [mem,mem]
  exact and_congr_right fun l => by rw [Binary.observe,Binary.observe,h x l]

theorem any_exit (codec : Stop.Codec P) (wf : C.WellFormed (width P.w))
    (all : ∀ r∈rows P, Native.clears P.D P.w P.d P.cfg P.state C r) :
    ∀ i, solves P i C := by
  have e : invariantOfCode (k:=2) P.D P.w C=reader P id (labels (width P.w) C) := by
    funext t m a v
    exact (observe (C:=C) (Native.fixed (raw:=P.D) (w:=P.w) (t:=t) m a v)).symm
  have test (r) (l : r∈rows P) : yes P id r (labels (width P.w) C) := by
    have q := all r l
    rw [Native.clears,e] at q
    exact q
  exact fun k => ⟨wf,Stop.actual codec test k⟩

theorem lower (codec : Stop.Codec P) (h : Binary.works P n) (i) : fits P i (n^3) := by
  obtain ⟨C,w,t⟩ := h
  exact ⟨_,any_exit codec w.1 t i,w.2⟩

/-- For a genuine non-ONE terminating checkpoint, the local tasks
are finitely soluble, independently of any prescribed bit budget. -/
theorem finite (codec : Stop.Codec P)
    (h : Native.Negative P.D P.w P.d P.cfg) :
    ∃ C, ∀ i, solves P i C := by
  let S := Native.words (Native.trialBitLength 2 P.w)
  obtain ⟨C,w,_,ok⟩ := Native.finite h P.state S (Nat.succ_pos S.card) (Nat.le_succ _)
  exact ⟨C,any_exit codec w (fun _ l => ok _ ((Native.words_iff _ _).mpr l))⟩

theorem start_safe (h : Native.Negative P.D P.w P.d P.cfg) : Stop.safeStart P := by
  obtain ⟨T,f,p,_,no⟩ := h.trace
  intro halt a inject
  have e : P.cfg=f := by
    cases p with
    | zero => rfl
    | step s rest => exact False.elim (P.D.toTM.state_ne_qhalt_of_step s halt)
  apply Bool.eq_false_iff.mpr
  intro bad
  obtain ⟨k,l,u⟩ := (Native.dangerB_correct _ _).mp bad
  change Native.viewCell P.cfg (a k)=Γ.one at u
  rw [l,e] at u
  exact no u

theorem render (w : ℕ) (f : BoolFormula) (pos : 0<w) (ok : Groups.legal w f) :
    (f.compileRaw w).WellFormed w ∧
    (f.compileRaw w).length=f.size ∧
    ∀ x : Bits, x.length=w → Binary.observe (f.compileRaw w) x=f.eval (Table.atBit x) := by
  have fit (x : Bits) : Table.fits w {x} (fun y => f.eval (Table.atBit y)) f :=
    ⟨ok,fun _ _ => rfl⟩
  refine ⟨(Table.compiled pos _ (fit [])).1,f.length_compileRaw w,fun x l => ?_⟩
  rw [Binary.observe,(Table.compiled pos _ (fit x)).2.2 x (Finset.mem_singleton_self _) l]
  rfl

/-- Two fixed terminal selectors, independent of the locally
chosen circuits. The first ignores nonterminal inputs. The second
is true on all nonterminal inputs. -/
theorem terminal_controls (P : Packet) (fit : P.D.w<P.w) (b : Bool) :
    ∃ C : RawCircuit, C.WellFormed (width P.w) ∧ C.length≤1+32*(P.w+1) ∧
      ∀ t m (a : Native.Addr) (v : Native.Ink),
       (∀ j, Native.addressAtMost (2^P.w-1) (a j)) →
        Binary.observe C (Native.query P.D P.w t m a v)=
          (if m.state=P.D.toTM.qhalt then !(Native.dangerB a v) else b) := by
  let f : BoolFormula := if b then .tru else .fls
  have small : f.size=1 := by cases b <;> rfl
  have legal : Groups.legal (width P.w) f := by
    cases b <;> simp [f,Groups.legal,BoolFormula.vars]
  let r := StopPrint.finish P.D P.w f
  obtain ⟨wf,count,test⟩ := render _ r (by unfold width;omega) (StopPrint.shape legal)
  refine ⟨_,wf,count.trans_le ((StopPrint.cost _ _ _).trans_eq (by rw [small])),?_⟩
  intro t m a v cap
  rw [test _ (Native.fixed _ _ _),show r=StopPrint.finish _ _ _ from rfl,
    StopPrint.eval P.D fit f t m a v cap]
  have e (x) : f.eval x=b := by cases b <;> rfl
  rw [e]

end
end CoastlineQ.Quant.Raw
#print axioms CoastlineQ.Quant.Raw.any_exit
#print axioms CoastlineQ.Quant.Raw.finite
#print axioms CoastlineQ.Quant.Raw.terminal_controls
