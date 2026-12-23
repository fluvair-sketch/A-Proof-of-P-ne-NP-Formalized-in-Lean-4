import PickTape

/-! The time subcube of failed rows, with the admissible non-time
fields fixed before the candidate is chosen. The deadline point
is admitted, exactly as in the original FORBID rule. -/
namespace KnotRoundTrip.Next.Shore.Pick
open Complexity Complexity.SAT Complexity.TM Complexity.CircuitCode
open Coast.Native (wires N deadline short)
open Coast.Table (atBit price)
open BoolFormula (var tru fls neg conj disj)
open scoped Classical
noncomputable section
variable {n w t i j m : ℕ} {x y r : Bits} {φ : CNF}

open Chambers (vertex)
open Chambers.Geo (Space cube unit corner)
open unitInterval
open scoped ContinuousMap
variable {s c z : Bits} {a b : TotalAssignment} {p q : Space}

def view {A : Type} (off : A) (n : ℕ) (a : ℕ → A) : ℕ → A :=
  fun i => if i<n+1 then a (i+1) else off
def inject {A : Type} (off : A) (n : ℕ) (a : ℕ → A) : ℕ → A :=
  fun j => if 0<j ∧ j≤n+1 then a (j-1) else off

def timeWord (n : ℕ) (a : TotalAssignment) := Assignment.ofFn (arity n) a
def instant (n : ℕ) (a : TotalAssignment) := Nat.fromBits (timeWord n a)
def testRow (n : ℕ) (s : Bits) (a : TotalAssignment) := splice (arity n) s (timeWord n a)
def failed (n : ℕ) (c r : Bits) :=
  r.length=Shore.width (page n) ∧ rawTest (page n) c r≠[true]
def node (n : ℕ) (s c : Bits) (a : TotalAssignment) :=
  (∀ i≥arity n, a i=false) ∧ failed n c (testRow n s a)
def badClock (n : ℕ) (s c : Bits) : Set Space :=
  {p | unit p ∧ ∀ a, corner p a → node n s c a}

theorem read_clock (n : ℕ) (a : TotalAssignment) :
    reading (arity n) (instant n a)=(timeWord n a).drop 1 := by
  have h := Nat.toBits_fromBits (timeWord n a)
  rw [show (timeWord n a).length=arity n from Assignment.ofFn_length _ _] at h
  exact congrArg (List.drop 1) h
theorem correct (φ : CNF) (a : TotalAssignment) :
    CNF.eval (reading (arity φ.encode.length) (instant φ.encode.length a)) φ =
    CNF.evalTotal (view false φ.encode.length a) φ := by
  rw [read_clock,←CNF.evalTotal_get_internal]
  apply CNF.evalTotal_eq_of_agree_internal
  intro c u l v
  have b := ((Clause.var_le_maxVar v).trans (CNF.clause_maxVar_le_maxVar u)).trans
    (CNF.maxVar_le_encode_length _)
  have k := room φ.encode.length
  rw [view,ite_eq_left (by omega),Assignment.get,List.getElem?_drop,Nat.add_comm 1]
  exact Assignment.ofFn_get _ (by omega)

theorem size_shell (h : shell n s) : 2+arity n≤s.length := by
  rw [h.1,show Shore.width (page n)=Coast.Native.trialBitLength 2 (arity n) from shape _]
  unfold Coast.Native.trialBitLength;omega

theorem exact_node (e : shell φ.encode.length s) (h : φ.Is3CNF) (a : TotalAssignment) :
    let n := φ.encode.length
    node n s (candidate φ.encode) a ↔
      (∀ i≥arity n, a i=false) ∧ instant n a≤deadline (desc n) ∧ vertex φ (view false n a) := by
  let n := φ.encode.length
  have u : (timeWord n a).length=arity n := Assignment.ofFn_length _ _
  have l {t : ℕ} : terminal n (testRow n s a) t → t=instant n a := by
    rintro ⟨m,x,v,g,_⟩
    exact (Coast.Native.forbid_fields _ _ _ _ _ _ g).1.trans (date (size_shell e) u)
  have f := (handles h).2.2 (testRow n s a)
  constructor
  · rintro ⟨z,_,b⟩
    obtain ⟨t,r,p⟩ := f.mp b
    have u := (l (t:=t) r)
    subst t
    obtain ⟨_,_,_,_,d,_⟩ := r
    exact ⟨z,d,⟨fun i j => ite_eq_right (not_lt_of_ge j),(correct _ _).symm.trans p⟩⟩
  rintro ⟨z,b,_,k⟩
  obtain ⟨x,y⟩ := patch e u b
  exact ⟨z,x,f.mpr ⟨_,y,(correct _ _).trans k⟩⟩

end
end KnotRoundTrip.Next.Shore.Pick
