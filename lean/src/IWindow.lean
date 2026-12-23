import ERead
import EObserved
import GTruth

/-! A single-copy constant-width alternative for the physical
experiment. Duplicating a whole input across a cut would invalidate
the splice. This layout uses exactly one shifted copy of the source.
All eight prefix positions, the branch, and the sentinel live on the
same board as the address tested by the public gate. -/
namespace KnotRoundTrip.Next.Floor
open Complexity Complexity.SAT BarrierRoundTrip
open LivePairs LiveFork EqualReturn
open Ports (Bits tile)
open scoped Classical
noncomputable section

def imp (i j : ℕ) : Clause := [Lit.negVar i,Lit.pos j,Lit.pos j]
def panel : CNF := [imp 4 8,imp 8 4,imp 8 10,imp 10 8,imp 0 10,imp 6 9]
def align (n : ℕ) : CNF := if n%4=2 then [] else Ports.clasp
def board (φ : CNF) := panel ++ ((φ.mapVar (·+10)) ++ align φ.encode.length)
def print (x : Bits) := panel.encode ++ (CodeWindows.shift 10 x ++ (align x.length).encode)
def ask (x : Bits) (i : Bool) : Query := (print x,tile i)

theorem poly : print∈FP := by
  have bit := FPPred.eq ((UnaryFn.length id_mem_FP).mod (UnaryFn.const 4)) (UnaryFn.const 2)
  have cap : (fun z : Bits => (align z.length).encode)∈FP := by
    refine mem_FP_of_eq (bit.ite_mem_FP (constFn_mem_FP []) (constFn_mem_FP Ports.clasp.encode)) ?_
    intro z;unfold align;simp only [id_eq];split <;> rfl
  exact Cobham.appendFn_mem_FP (constFn_mem_FP _)
    (Cobham.appendFn_mem_FP (CodeWindows.shift_fp (UnaryFn.const 10) id_mem_FP) cap)

theorem built {x : Bits} {φ : CNF} (e : x=φ.encode) : print x=(board φ).encode := by
  subst x;simp only [print,board,CNF.encode_append,CodeWindows.shift_formula]

theorem typed {φ : CNF} (h : φ.Is3CNF) : (board φ).Is3CNF := by
  have whole (p q : CNF) (a : p.Is3CNF) (b : q.Is3CNF) : (p++q).Is3CNF :=
    fun c m => (List.mem_append.mp m).elim (a c) (b c)
  refine whole _ _ (by simp [panel,imp]) (whole _ _ (h.mapVar _) ?_)
  unfold align;split <;> simp [Ports.clasp]

theorem shift_length (φ : CNF) (h : φ.Is3CNF) :
    (φ.mapVar (·+10)).encode.length=φ.encode.length+60*φ.length := by
  induction φ with
  | nil => rfl
  | cons c t ih =>
    obtain ⟨l,r⟩ := CNF.is3CNF_cons.mp h
    have each (d : Clause) :
        (d.mapVar (·+10)).encode.length=d.encode.length+20*d.length := by
      induction d with
      | nil => rfl
      | cons v d th =>
        change (Clause.encode (v.mapVar (·+10)::Clause.mapVar (·+10) d)).length=_
        rw [Clause.encode_cons,Clause.encode_cons]
        simp only [List.length_append,Lit.encodeRaw_length,doubleBits_length,th,
          List.length_cons,Lit.mapVar]
        omega
    rw [CNF.mapVar_cons,CNF.encode_cons,CNF.encode_cons]
    simp only [List.length_append,each,ih r,l,List.length_cons];omega

theorem panel_length : panel.encode.length=352 := by
  simp [panel,imp,CNF.length_encode,Clause.length_encode,Lit.negVar,Lit.pos]
theorem tail_len (m : ℕ) : (align m).encode.length=if m%4=2 then 0 else 14 := by
  unfold align;split <;> rfl
theorem space (φ : CNF) (h : φ.Is3CNF) :
    (board φ).encode.length=352+(φ.encode.length+60*φ.length+(align φ.encode.length).encode.length) := by
  rw [board,CNF.encode_append,CNF.encode_append,List.length_append,List.length_append,
      panel_length,shift_length φ h]

variable {x w : Bits} {φ : CNF}
theorem alignment (e : x=φ.encode) (h : φ.Is3CNF) : (print x).length%4=2 := by
  rw [built e,space _ h,tail_len]
  have p := Ports.even φ
  split <;> omega

theorem room (e : x=φ.encode) (h : φ.Is3CNF) : 10+x.length ≤ (print x).length := by
  rw [built e,space _ h,e];omega

structure Allowed (w : Bits) : Prop where
  mark : Assignment.get w 4=Assignment.get w 8
  copy : Assignment.get w 8=Assignment.get w 10
  active : Assignment.get w 0=true → Assignment.get w 10=true
  sentry : Assignment.get w 6=true → Assignment.get w 9=true

theorem valid (w : Bits) : CNF.eval w panel=true ↔ Allowed w := by
  have check (i j : ℕ) : Clause.eval w (imp i j)=true ↔
      (Assignment.get w i=true → Assignment.get w j=true) := by
    simp only [imp,Clause.eval,List.any_cons,List.any_nil,Lit.eval,Lit.pos,Lit.negVar]
    cases Assignment.get w i <;> cases Assignment.get w j <;> decide
  simp only [panel,CNF.eval_cons,CNF.eval_nil,Bool.and_eq_true,check,and_true]
  constructor
  · rintro ⟨a,b,c,d,f,g⟩
    exact ⟨Bool.eq_iff_iff.mpr ⟨a,b⟩,Bool.eq_iff_iff.mpr ⟨c,d⟩,f,g⟩
  intro a
  have u := Bool.eq_iff_iff.mp a.mark
  have v := Bool.eq_iff_iff.mp a.copy
  exact ⟨u.mp,u.mpr,v.mp,v.mpr,a.active,a.sentry⟩

theorem eval (φ : CNF) (w : Bits) :
    CNF.eval w (board φ)=true ↔ Allowed w ∧ CNF.eval w (φ.mapVar (·+10))=true := by
  have good : CNF.eval w (align φ.encode.length)=true := by
    unfold align
    split
    · rfl
    cases e : Assignment.get w 0 <;> simp [Ports.clasp,Clause.eval,Lit.eval,Lit.pos,Lit.negVar,e]
  rw [board,CNF.eval_append,CNF.eval_append,good,Bool.and_true,Bool.and_eq_true,valid]

theorem physical (e : x=φ.encode) (h : φ.Is3CNF) (i j : Bool) :
    Physical (ask x i) (ask x j) ∧ exposed 2 (ask x i)=exposed 2 (ask x j) :=
  ⟨Ports.smooth (u:=[i]) (v:=[j]) rfl _,
    Ports.visible (u:=[i]) (v:=[j]) (alignment e h) rfl⟩

end
end KnotRoundTrip.Next.Floor
