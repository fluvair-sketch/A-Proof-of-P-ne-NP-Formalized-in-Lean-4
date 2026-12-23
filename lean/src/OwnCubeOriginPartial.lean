import OwnCubeOriginLive

/-! Partial signed requests are read by the original Live
predicate. At each fixed depth, acceptance is a preorder. The
preorders shrink from the total relation to literal equality. -/
namespace CoastlineQ.Own.Cube.OriginCut
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next
open Coast.Native
open Quant
open scoped Classical
noncomputable section

open _root_.CoastlineQ.Own.Cube.Observation
open Saturation hiding W
open Feedback.Native (demand)
open FinalWeave.Cube (Core)

open Complexity.SAT
open PNP.PrefixLanguage (Live)
open PNP.Weaving (Supply)
open Pairs (Input)
namespace IndexSAT
variable {p : Bits} {n k l : ℕ} (P : Pairs p n) (x y : Input n)

def Valid (x : Input n) (u : Bits) :=
  (∀ i : Fin n, Assignment.get u i.val=true → x i=true) ∧
  (∀ i : Fin n, Assignment.get u (n+i.val)=true → x i=false)

theorem valid_eval (u : Bits) :
    CNF.eval (tape P x++u) (formula P)=true ↔ Valid x u := by
  let w := tape P x++u
  have taut (k) : Clause.eval w (room k)=true := by
    cases e : Assignment.get w k <;> simp [room,Clause.eval,Lit.eval,e]
  have a (j : Fin n) : Clause.eval w (positive P j)=true ↔
      (Assignment.get u j.val=true → x j=true) := by
    have bit : Lit.eval w (literal P j)=x j := eval P x j u
    have f : Lit.eval w ⟨false,distance p n+j.val⟩= !(Assignment.get u j.val) := by
      simp [Lit.eval,w,at_flag]
    simp only [positive,Clause.eval,List.any_cons,List.any_nil,bit,f]
    cases Assignment.get u j.val <;> cases x j <;> simp
  have b (j : Fin n) : Clause.eval w (negative P j)=true ↔
      (Assignment.get u (n+j.val)=true → x j=false) := by
    have bit : Lit.eval w ⟨!(sign P j),atBit P j⟩= !(x j) := invert P x j u
    have f : Lit.eval w ⟨false,distance p n+(n+j.val)⟩= !(Assignment.get u (n+j.val)) := by
      simp [Lit.eval,w,at_flag]
    simp only [negative,Clause.eval,List.any_cons,List.any_nil,bit,f]
    cases Assignment.get u (n+j.val) <;> cases x j <;> simp
  change CNF.eval w _=true ↔ _
  rw [formula,CNF.eval_cons,taut,Bool.true_and,CNF.eval,List.all_eq_true]
  constructor
  · intro all
    exact ⟨fun j => (a j).mp (all _ (List.mem_append_left _
      (List.mem_ofFn.mpr ⟨j,rfl⟩))),fun j => (b j).mp (all _ (List.mem_append_right _
      (List.mem_ofFn.mpr ⟨j,rfl⟩)))⟩
  rintro ⟨one,two⟩ c m
  rcases List.mem_append.mp m with pos|neg
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp pos
    exact (a j).mpr (one j)
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp neg
  exact (b j).mpr (two j)

theorem valid_live (u : Bits) (short : u.length≤n+n) :
    Live (formula P).encode (tape P x++u) ↔ Valid x u := by
  constructor
  · rintro ⟨w,⟨⟨φ,e,_,ok⟩,_⟩,v,eq⟩
    have h := CNF.encode_injective e
    subst φ
    subst w
    rw [List.append_assoc] at ok
    have yes := (valid_eval P x _).mp ok
    have later (j) (on : Assignment.get u j=true) : Assignment.get (u++v) j=true := by
      unfold Assignment.get at *
      by_cases inRange : j<u.length
      · rwa [List.getElem?_append_left inRange]
      rw [List.getElem?_eq_none (le_of_not_gt inRange)] at on
      contradiction
    exact ⟨fun i m => yes.1 i (later _ m),fun i m => yes.2 i (later _ m)⟩
  intro law
  refine ⟨_,⟨⟨_,rfl,?_,(valid_eval P x u).mpr law⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (syntax_ok P).1⟩,List.prefix_refl _⟩
  rw [List.length_append,size]
  exact ((Nat.add_le_add_left short _).trans (room_for P)).trans (Nat.le_succ _)

theorem take_get (v : Bits) (j k : ℕ) :
    Assignment.get (v.take k) j=true ↔ j<k ∧ Assignment.get v j=true := by
  by_cases lt : j<k
  · simp only [Assignment.get,List.getElem?_take_of_lt lt,lt,true_and]
  have endAt : (v.take k).length≤j := by rw [List.length_take];omega
  simp only [lt,false_and,Assignment.get,List.getElem?_eq_none endAt,Option.getD_none]
  simp

def Compare (k : ℕ) (x y : Input n) :=
  (∀ i : Fin n, i.val<k → y i=true → x i=true) ∧
  (∀ i : Fin n, n+i.val<k → y i=false → x i=false)

theorem len : (check y).length=n+n := by simp [check,flags]

theorem prefix_answer (s : Supply) (k : ℕ) :
    reply s P x ((check y).take k)=true ↔ Compare k x y := by
  rw [reply,s.correct,valid_live P x _ (by rw [List.length_take,len];omega)]
  have a (i : Fin n) : Assignment.get (check y) i.val=y i := by
    simpa only [check,List.append_nil] using at_left y (fun j => !(y j)) i []
  have b (i : Fin n) : Assignment.get (check y) (n+i.val)= !(y i) := by
    simpa only [check,List.append_nil] using at_right y (fun j => !(y j)) i []
  simp only [Valid,Compare,take_get,a,b,Bool.not_eq_true',and_imp]

theorem Compare.self (x : Input n) (k : ℕ) : Compare k x x :=
  ⟨fun _ _ h => h,fun _ _ h => h⟩

theorem Compare.compose {x y z : Input n} (a : Compare k x y) (b : Compare k y z) :
    Compare k x z :=
  ⟨fun i l h => a.1 i l (b.1 i l h),fun i l h => a.2 i l (b.2 i l h)⟩

theorem Compare.earlier {x y : Input n} (a : Compare l x y) (le : k≤l) : Compare k x y :=
  ⟨fun i h => a.1 i (h.trans_le le),fun i h => a.2 i (h.trans_le le)⟩

end IndexSAT

end
end CoastlineQ.Own.Cube.OriginCut
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.valid_live
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.prefix_answer
#print axioms CoastlineQ.Own.Cube.OriginCut.IndexSAT.Compare.compose
