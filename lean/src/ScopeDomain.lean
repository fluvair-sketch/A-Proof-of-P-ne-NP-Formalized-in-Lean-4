import WholeResult
import TandemThree

/-! Least positive coordinate bound on the actual Boolean function. Trailing unused variables and redundant tautologies do not convey the original input length. Malformed inputs have the empty solution relation. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

def impossible : CNF := [[.pos 0,.pos 0,.pos 0],[.negVar 0,.negVar 0,.negVar 0]]
theorem no_entry (a : TotalAssignment) : CNF.evalTotal a impossible=false := by
  cases e : a 0 <;> simp [impossible,CNF.evalTotal,Clause.evalTotal,Lit.evalTotal,Lit.pos,Lit.negVar,e]
theorem impossible_type : impossible.Is3CNF := by
  intro c h
  simp only [impossible,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> rfl

def same (φ ψ : CNF) := ∀ u, CNF.evalTotal u φ=CNF.evalTotal u ψ
def limit (n : ℕ) (φ : CNF) := ∀ a b : TotalAssignment, (∀ i<n, a i=b i) →
  CNF.evalTotal a φ=CNF.evalTotal b φ
theorem standard (φ : CNF) : limit (φ.encode.length+1) φ := by
  intro a b g
  exact CNF.evalTotal_eq_of_agree_internal φ fun _ t _ s =>
    g _ (Nat.lt_succ_of_le (((Clause.var_le_maxVar s).trans
      (CNF.clause_maxVar_le_maxVar t)).trans (CNF.maxVar_le_encode_length _)))
theorem exists_frame (φ : CNF) : ∃ n, 0<n ∧ limit n φ :=
  ⟨_,Nat.succ_pos _,standard φ⟩
def width (φ : CNF) := Nat.find (exists_frame φ)
theorem spans (φ : CNF) : 0<width φ ∧ limit (width φ) φ := Nat.find_spec (exists_frame φ)
theorem bound (φ : CNF) : width φ≤φ.encode.length+1 :=
  Nat.find_min' _ ⟨Nat.succ_pos _,standard φ⟩
theorem semantic_width (g : same φ ψ) : width φ=width ψ := by
  apply le_antisymm
  · refine Nat.find_min' _ ⟨(spans ψ).1,?_⟩
    intro a b u
    rw [g a,g b];exact (spans ψ).2 a b u
  refine Nat.find_min' _ ⟨(spans φ).1,?_⟩
  intro a b u
  rw [←g a,←g b];exact (spans φ).2 a b u

abbrev Mark (n : ℕ) := Fin n × Bool
abbrev Probe (n : ℕ) := Mark n × Mark n × Mark n
def observed (a : TotalAssignment) (l : Mark n) := a l.1.val=l.2
def marked (a : TotalAssignment) (t : Probe n) :=
  observed a t.1 ∧ observed a t.2.1 ∧ observed a t.2.2
def reaches (φ : CNF) (t : Probe n) := ∃ a, CNF.evalTotal a φ=true ∧ marked a t
def covers (n : ℕ) (φ : CNF) (a : TotalAssignment) := ∀ t : Probe n, marked a t → reaches φ t
def anchor (p : 0<n) (a : TotalAssignment) (i : ℕ) : Mark n :=
  let j := if h : i<n then (⟨i,h⟩ : Fin n) else ⟨0,p⟩
  (j,a j.val)
theorem record (p : 0<n) (a : TotalAssignment) (i : ℕ) :
    observed a (anchor p a i) := rfl
def blend (n : ℕ) (a b : TotalAssignment) : TotalAssignment := fun i => if i<n then a i else b i
theorem read_mark (p : 0<n) (z : observed v (anchor p a i)) :
    blend n v a i=a i := by
  by_cases h : i<n
  · simpa [blend,h] using (show v i=a i by simpa [observed,anchor,h] using z)
  exact ite_eq_right h

theorem resolution (p : 0<n) (w : limit n φ) (h : φ.Is3CNF) (a : TotalAssignment) :
    covers n φ a ↔ CNF.evalTotal a φ=true := by
  refine ⟨fun g => ?_,fun e t r => ⟨_,e,r⟩⟩
  rw [CNF.evalTotal,List.all_eq_true]
  intro c d
  obtain ⟨i,j,k,rfl⟩ := List.length_eq_three.mp (h c d)
  obtain ⟨b,s,x,y,z⟩ := g (anchor p a i.var,anchor p a j.var,anchor p a k.var)
    ⟨rfl,rfl,rfl⟩
  have t : CNF.evalTotal (blend n b a) φ=true := by
    rw [w (blend n b a) b (fun _ l => ite_eq_left l)];exact s
  have r := List.all_eq_true.mp t _ d
  simp only [Clause.evalTotal,List.any_cons,Lit.evalTotal,
    read_mark p x,read_mark p y,read_mark p z] at r
  exact r

end
end KnotRoundTrip.Next.Scope
