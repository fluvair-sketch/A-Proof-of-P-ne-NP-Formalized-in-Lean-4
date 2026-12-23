import LeafProduct

/-! Literal polarities do not change the size of either expanded
formula. These are syntactic length statements, not bounds on
running time. -/
namespace KnotRoundTrip.Next.Overall.Fold.Leaf
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate Built Public)
open Register (Gate exactSecond)
open Plain (price sound discarded)
open Expand (emit)
open Elevator.Middle (col)
open Cache (candidates)
open scoped Classical
noncomputable section
variable {x w y u v z : W} {i j m n : ℕ} {d : Bool} {φ : CNF} {k : ℕ}

open Expand (core)
open Elevator.Middle (guards clause)

theorem block_length (a b : Elevator.Middle.State) (i : ℕ) :
    (guards a i).encode.length=(guards b i).encode.length := by
  simp only [guards,clause,CNF.length_encode,List.foldr_cons,List.foldr_nil,
    Clause.length_encode,Lit.encodeRaw_length]
theorem root_size (e : N x=N y) : (hull x).length=(hull y).length := by
  rw [hull,hull,base,base,e]
  induction List.range (N y) with
  | nil => rfl
  | cons i q ih =>
    simp only [List.flatMap_cons,CNF.encode_append,List.length_append,ih]
    rw [block_length (permits x i) (permits y i)]

theorem start_size (φ : CNF) (d : Bool) :
    Expand.start (φ++[Row.endC d])=Expand.start (φ++[Row.endC false]) := by
  have l : (Expand.guard (Row.endC d)).encode.length=
      (Expand.guard (Row.endC false)).encode.length := by cases d <;> rfl
  simp only [Expand.start,Expand.family,List.map_append,List.map_cons,List.map_nil,CNF.encode_append,
    CNF.encode_cons,List.length_append,l]

def shifted (φ : CNF) (i : ℕ) := (φ.mapVar (·+i)).encode.length
theorem sum (φ ψ : CNF) (i : ℕ) : shifted (φ++ψ) i=shifted φ i+shifted ψ i := by
  simp only [shifted,CNF.mapVar,List.map_append,CNF.encode_append,List.length_append]

theorem tail_size (n i : ℕ) (d : Bool) :
    shifted (Clause.to3CNF n (Expand.guard (Row.endC d))) i =
    shifted (Clause.to3CNF n (Expand.guard (Row.endC false))) i := by
  simp only [Row.endC,clause,Expand.clause,shifted,CNF.mapVar,List.map_cons,List.map_nil,
    CNF.length_encode,List.foldr_cons,List.foldr_nil,Clause.length_encode,Clause.mapVar,
    Lit.encodeRaw_length,Lit.mapVar]

theorem aux_size (φ : CNF) (n i : ℕ) (d : Bool) :
    shifted (CNF.to3Aux n (Expand.family (φ++[Row.endC d]))).1 i=
    shifted (CNF.to3Aux n (Expand.family (φ++[Row.endC false]))).1 i := by
  induction φ generalizing n with
  | nil =>
    change shifted (CNF.to3Aux n [Expand.guard (Row.endC d)]).1 i=
      shifted (CNF.to3Aux n [Expand.guard (Row.endC false)]).1 i
    simp only [CNF.to3Aux,List.append_nil,tail_size n i d]
  | cons c t ih =>
    change shifted (CNF.to3Aux n (Expand.guard c::Expand.family (t++[Row.endC d]))).1 i=
      shifted (CNF.to3Aux n (Expand.guard c::Expand.family (t++[Row.endC false]))).1 i
    simp only [CNF.to3Aux,sum,ih]

theorem core_size (φ : CNF) (i : ℕ) (d : Bool) :
    shifted (core (φ++[Row.endC d])) i=shifted (core (φ++[Row.endC false])) i := by
  rw [core,core,start_size φ d];exact aux_size _ _ _ _
theorem decode (u v : W) (d : Bool) :
    Expand.challenge (exhibit u v d)=together u v d := by
  rw [Expand.challenge,exhibit,(columns _ _).1,←packed]
  exact CNF.encode_injective ((Elevator.Screen.encode _).symm.trans
    (Twin.direct rfl (structured _ _ _)))
theorem local_size (u v : W) (n : ℕ) (d : Bool) :
    shifted (core (Expand.challenge (exhibit u v d))) n =
    shifted (core (Expand.challenge (exhibit u v false))) n := by
  rw [decode,decode,together,together,switch,switch,←List.append_assoc,←List.append_assoc]
  exact core_size _ _ _
end
end KnotRoundTrip.Next.Overall.Fold.Leaf
