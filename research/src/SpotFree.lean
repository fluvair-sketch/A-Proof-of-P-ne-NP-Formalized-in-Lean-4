import SpotProgram
import RowCodec

/-! A nonconstant, unbounded FP control with arbitrarily many
distinct requests. Each auxiliary source is an exact three-literal
formula, beginning with a forced negative literal. No precomputed
table or finite exception list is used. -/
namespace KnotRoundTrip.Next.Spot.Free
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open NameSwap (panel pivot pivot_spec)
open Guard (pin guarded prepend counter out)
open scoped Classical
noncomputable section

def row (b : Bool) : Clause := [Lit.negVar 0,Lit.negVar 0,⟨b,0⟩]
def source (w : W) : CNF := row false::w.map row
def code (w : W) := (source w).encode
def board (w : W) := panel (code w)

theorem inject : Function.Injective code := by
  intro x y e
  have h := (List.cons.inj (CNF.encode_injective e)).2
  have r : Function.Injective row := by intro a b;cases a <;> cases b <;> decide
  exact (List.map_injective_iff.mpr r) h

theorem encoded (w : W) : code w=
    CNF.encode [row false] ++ w.flatMap (fun b => CNF.encode [row b]) := by
  have h (u : W) : CNF.encode (u.map row)=u.flatMap (fun b => CNF.encode [row b]) := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      rw [List.map_cons,List.flatMap_cons,←ih];exact CNF.encode_append [row b] _
  rw [code,source,←h];exact CNF.encode_append [row false] _

theorem length (w : W) : (code w).length=14+14*w.length := by
  have h (u : W) : (CNF.encode (u.map row)).length=14*u.length := by
    induction u with
    | nil => rfl
    | cons b u ih =>
      change (CNF.encode ([row b]++u.map row)).length=_
      rw [CNF.encode_append,List.length_append,ih,List.length_cons,
        show (CNF.encode [row b]).length=14 from rfl];omega
  change (CNF.encode ([row false]++w.map row)).length=_
  rw [CNF.encode_append,List.length_append,h];rfl

theorem board_fp : board∈FP := by
  have v := Cobham.appendFn_mem_FP (constFn_mem_FP (CNF.encode [row false]))
    (RowCodec.flatMap_mem_FP (fun b => CNF.encode [row b]))
  have u : code∈FP := mem_FP_of_eq v (fun x => (encoded x).symm)
  have q := mem_FP_comp u NameSwap.panel_fp
  exact q

theorem public_data (w : W) : data (board w)=code w := NameSwap.entire _
theorem distinct : Function.Injective board := by
  intro x y e
  apply inject
  rw [←public_data,←public_data,e]

theorem legal (w : W) : (source w).Is3CNF := by
  intro c m;rcases List.mem_cons.mp m with rfl|p
  · rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp p;rfl

theorem converted (w : W) : pivot (code w) = out (source w) :=
  CNF.encode_injective ((pivot_spec _).1.symm.trans
    (Guard.exact (Twin.direct rfl (legal w))))

theorem yes (w : W) : on (board w) := by
  rw [board,panel_on,code]
  refine ⟨source w,rfl,[],?_⟩
  rw [CNF.eval,List.all_eq_true]
  intro c m;rcases List.mem_cons.mp m with rfl|p
  · rfl
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp p;rfl

theorem good (w : W) {a : TotalAssignment} (zero : a 1=false) :
    CNF.evalTotal a (pivot (code w))=true := by
  have loop (v : W) (j : ℕ) :
      CNF.evalTotal a (CNF.to3Aux j (guarded (v.map row))).1=true := by
    induction v generalizing j with
    | nil =>
      simp [guarded,Guard.tail,pin,CNF.to3Aux,Clause.to3CNF,CNF.evalTotal,
        Clause.evalTotal]
    | cons b v ih =>
      change CNF.evalTotal a (CNF.to3Aux j (prepend (row b)::guarded (v.map row))).1=true
      rw [CNF.to3Aux];dsimp only
      rw [Pinned.eval_append,Bool.and_eq_true]
      refine ⟨?_,ih _⟩
      simp only [row,prepend,pin,Clause.mapVar,List.map_cons,List.map_nil,Clause.to3CNF,
        CNF.evalTotal,Clause.evalTotal,List.all_cons,List.all_nil,List.any_cons,List.any_nil,
        Lit.evalTotal,Lit.mapVar,Lit.negVar,Lit.pos,Nat.zero_add,zero]
      cases a 0 <;> cases a j <;> rfl
  rw [converted]
  exact loop (false::w) _

theorem forced (w : W) {a : TotalAssignment} (high : a 0=true)
    (p : CNF.evalTotal a (pivot (code w))=true) : a 1=false := by
  rw [converted] at p
  have q := CNF.evalTotal_to3Aux_sound_internal a (counter (source w)) (guarded (source w)) p
  rw [Guard.semantics,high] at q
  have c : CNF.evalTotal (Guard.rest a) (source w)=true := q
  have v := List.all_eq_true.mp c (row false) List.mem_cons_self
  by_contra! h
  have t : Guard.rest a 0=true := Bool.eq_true_of_not_eq_false h
  simp [row,Clause.evalTotal,Lit.evalTotal,Lit.negVar,t] at v

end
end KnotRoundTrip.Next.Spot.Free
