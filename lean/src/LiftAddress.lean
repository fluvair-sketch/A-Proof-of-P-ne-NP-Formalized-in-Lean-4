import LiftMemory

/-!
Each of m independent triples is presented by its one-hot layout.
A subsequent suffix specifies a single address and any Boolean question.
The same exact 3-CNF works for the entire 6^m by m by 64 array.
-/
namespace Elevator.Context
open Complexity Complexity.SAT LivePairs LiveFork FixedTests
open BalancedBlock (pack)
open scoped Classical
noncomputable section
variable {m : ℕ}

def position (j : Fin m) (i : Fin 6) : Fin (6*m) := ⟨6*j.val+i.val,by omega⟩
def splitRow (k : Fin (6*m)) : Fin m := ⟨k.val/6,by omega⟩
def splitCol (k : Fin (6*m)) : Fin 6 := ⟨k.val%6,by omega⟩

theorem pos (j : Fin m) (i : Fin 6) :
    splitRow (position j i)=j ∧ splitCol (position j i)=i := by
  constructor <;> apply Fin.ext <;> simp only [splitRow,splitCol,position] <;> omega

def faces (x : Layout m) := List.ofFn (fun k : Fin (6*m) =>
  decide (serial (x (splitRow k))=splitCol k))
def address (j : Fin m) := List.ofFn (fun t : Fin m => decide (t=j))
def extra (j : Fin m) (b : Spec) := address j ++ List.ofFn b
def raw (x : Layout m) (j : Fin m) (b : Spec) := faces x ++ extra j b
def front (x : Layout m) (j : Fin m) (b : Spec) := pack (raw x j b)
def L (m : ℕ) := 4*(7*m+6)

theorem lengths (x : Layout m) (j : Fin m) (b : Spec) :
    (faces x).length=6*m ∧ (address j).length=m ∧ (raw x j b).length=7*m+6 ∧
    (front x j b).length=L m := by
  refine ⟨List.length_ofFn,List.length_ofFn,?_,?_⟩ <;>
    simp only [front,BalancedBlock.length,raw,extra,faces,address,L,List.length_ofFn,List.length_append] <;> omega

def bank (j : Fin m) (i : Fin 6) := 4*(6*j.val+i.val)+1
def tag (j : Fin m) := 4*(6*m+j.val)+1
def bitAt (m : ℕ) (i : Fin 6) := 4*(7*m+i.val)+1
def aux (j : Fin m) (i : Fin 6) := L m + (1+(6*j.val+i.val))
def group (j : Fin m) (i : Fin 6) : CNF :=
  [[⟨false,bank j i⟩,⟨false,tag j⟩,⟨true,aux j i⟩],
   [⟨false,aux j i⟩,⟨false,bitAt m i⟩,⟨true,L m⟩],
   [⟨false,aux j i⟩,⟨true,bitAt m i⟩,⟨false,L m⟩]]
def form (m : ℕ) : CNF :=
  [⟨true,0⟩,⟨false,0⟩,⟨true,L m+6*m⟩] ::
    (List.finRange m).flatMap fun j => (List.finRange 6).flatMap (group j)

def before (x : Layout m) : Query := ((form m).encode,pack (faces x))
def finalQ (x : Layout m) (j : Fin m) (b : Spec) : Query :=
  ((form m).encode,front x j b)
theorem append (x : Layout m) (j : Fin m) (b : Spec) :
    packed (finalQ x j b)=packed (before x) ++ pack (extra j b) := by
  simp only [finalQ,before,packed,pair,front,raw,pack,List.flatMap_append,List.append_assoc]

theorem three (m : ℕ) : (form m).Is3CNF := by
  intro c mem
  rcases List.mem_cons.mp mem with h|h
  · rw [h];rfl
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
  obtain ⟨i,_,hi⟩ := List.mem_flatMap.mp hj
  simp only [group,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl|rfl|rfl <;> rfl

theorem size (m : ℕ) : L m+6*m≤(form m).encode.length := by
  apply le_trans _ (CNF.maxVar_le_encode_length (form m))
  simp only [form,CNF.maxVar_cons,Clause.maxVar_cons,Clause.maxVar_nil]
  omega

theorem read_raw (x : Layout m) (j : Fin m) (b : Spec) :
    let g := Assignment.get (raw x j b)
    (∀ t : Fin m, ∀ i : Fin 6, g (6*t.val+i.val) = decide (serial (x t)=i)) ∧
    (∀ t : Fin m, g (6*m+t.val) = decide (t=j)) ∧
    ∀ i : Fin 6, g (7*m+i.val) = b i := by
  have hf : (faces x).length=6*m := List.length_ofFn
  have ha : (address j).length=m := List.length_ofFn
  dsimp only
  refine ⟨fun t i => ?_,fun t => ?_,fun i => ?_⟩
  · rw [Assignment.get,raw,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    simp only [faces,List.getElem_ofFn]
    change decide (serial (x (splitRow (position t i)))=splitCol (position t i))=_
    rw [(pos t i).1,(pos t i).2]
  · rw [Assignment.get,raw,List.getElem?_append_right (by omega),hf,Nat.add_sub_cancel_left,
      extra,List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    simp only [address,List.getElem_ofFn];rfl
  · rw [Assignment.get,raw,List.getElem?_append_right (by omega),hf,extra,
      List.getElem?_append_right (by omega),ha,show 7*m+i.val-6*m-m=i.val by omega,
      List.getElem?_eq_getElem (by rw [List.length_ofFn];exact i.isLt)]
    simp only [List.getElem_ofFn];rfl

theorem read_front (x : Layout m) (j : Fin m) (b : Spec) (s : W) :
    let g := Assignment.get (front x j b ++ s)
    (∀ t : Fin m, ∀ i : Fin 6, g (bank t i)=decide (serial (x t)=i)) ∧
    (∀ t : Fin m, g (tag t)=decide (t=j)) ∧
    (∀ i : Fin 6, g (bitAt m i)=b i) ∧
    ∀ n, g (L m+n)=Assignment.get s n := by
  obtain ⟨r,d,q⟩ := read_raw x j b
  obtain ⟨_,_,len,p⟩ := lengths x j b
  dsimp only
  refine ⟨fun t i => ?_,fun t => ?_,fun i => ?_,fun n => ?_⟩
  · rw [front,bank,Concrete.digit _ _ _ (by omega)]
    exact r t i
  · rw [front,tag,Concrete.digit _ _ _ (by omega)]
    exact d t
  · rw [front,bitAt,Concrete.digit _ _ _ (by omega)]
    exact q i
  · rw [Assignment.get,List.getElem?_append_right (by omega),p,Nat.add_sub_cancel_left]
    rfl

theorem logic (m : ℕ) (x : W) :
    let g := Assignment.get x
    CNF.eval x (form m)=true ↔ ∀ t : Fin m, ∀ i : Fin 6,
      (g (bank t i)=true → g (tag t)=true → g (aux t i)=true) ∧
      (g (aux t i)=true → g (L m)=g (bitAt m i)) := by
  have taut : Clause.eval x [⟨true,0⟩,⟨false,0⟩,⟨true,L m+6*m⟩]=true := by
    simp only [Clause.eval,List.any_cons,Lit.eval]
    cases Assignment.get x 0 <;> simp
  have each (t : Fin m) (i : Fin 6) :
      CNF.eval x (group t i)=true ↔
        (Assignment.get x (bank t i)=true → Assignment.get x (tag t)=true →
          Assignment.get x (aux t i)=true) ∧
        (Assignment.get x (aux t i)=true → Assignment.get x (L m)=Assignment.get x (bitAt m i)) := by
    simp only [group,CNF.eval_cons,CNF.eval_nil,Clause.eval,List.any_cons,List.any_nil,Lit.eval]
    generalize Assignment.get x (bank t i) = a
    generalize Assignment.get x (tag t) = d
    generalize Assignment.get x (aux t i) = y
    generalize Assignment.get x (L m) = z
    generalize Assignment.get x (bitAt m i) = q
    revert a d y z q
    decide
  dsimp only
  rw [form,CNF.eval_cons,taut,Bool.true_and,CNF.eval,List.all_eq_true]
  constructor
  · intro h t i
    apply (each t i).mp
    refine List.all_eq_true.mpr fun c hc => h c ?_
    exact List.mem_flatMap.mpr ⟨t,List.mem_finRange _,
      List.mem_flatMap.mpr ⟨i,List.mem_finRange _,hc⟩⟩
  · intro h c hc
    obtain ⟨t,_,p⟩ := List.mem_flatMap.mp hc
    obtain ⟨i,_,q⟩ := List.mem_flatMap.mp p
    exact List.all_eq_true.mp ((each t i).mpr (h t i)) _ q

theorem semantic (x : Layout m) (j : Fin m) (b : Spec) (s : W) :
    CNF.eval (front x j b ++ s) (form m)=true ↔ ∀ t : Fin m, ∀ i : Fin 6,
      (serial (x t)=i → t=j → Assignment.get s (1+(6*t.val+i.val))=true) ∧
      (Assignment.get s (1+(6*t.val+i.val))=true → Assignment.get s 0=b i) := by
  obtain ⟨a,d,q,p⟩ := read_front x j b s
  have e := logic m (front x j b ++ s)
  dsimp only at e
  rw [e]
  apply forall_congr'
  intro t
  apply forall_congr'
  intro i
  have first : Assignment.get (front x j b ++ s) (L m)=Assignment.get s 0 := p 0
  rw [a,d,q,aux,p,first,decide_eq_true_eq,decide_eq_true_eq]

end
end Elevator.Context
#print axioms Elevator.Context.three
#print axioms Elevator.Context.size
#print axioms Elevator.Context.read_raw
#print axioms Elevator.Context.semantic
