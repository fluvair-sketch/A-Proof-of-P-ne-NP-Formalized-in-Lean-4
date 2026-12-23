import TripletBoard

/-! The label lives on actual literal occurrences of the padded
stream, so unused variables never multiply its cardinality. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

abbrev Label (z : Bits) := Fin (Tandem.span z) → Fin 3 → Bool
def varAt (z : Bits) (j : Fin (Tandem.span z)) (i : Fin 3) :=
  (code (formula z) (j.val,i)).var
def sample (z : Bits) (h : ℕ → Bool) : Label z := fun j i => h (varAt z j i)
def label (z : Bits) (u : TotalAssignment) := sample z (source (read z u))
def live (z : Bits) (r : Label z) :=
  ∃ h, Tandem.common (formula z) (Tandem.span z) h ∧ sample z h=r
abbrev Target (z : Bits) := {r // live z r}

theorem active (p : CNF.evalTotal u (joint z)=true) : live z (label z u) :=
  ⟨_,satisfies ((together _ _).mp p).2,rfl⟩

theorem tied (h : CNF.evalTotal u (joint z)=true)
    (b : Bool) (j : Fin (Tandem.span z)) (i : Fin 3) (k : Fin 5) :
    u (field z b j.val i k)=expected (u (addr z (varAt z j i))) k :=
  resolved ((together _ _).mp h).2 b j.val j.isLt i k
theorem distinct (z : Bits) (b : Bool) (j : Fin (Tandem.span z)) (i : Fin 3) (k : Fin 5) :
    field z b j.val i k≠addr z (varAt z j i) := by
  intro h
  have e := unique z h
  cases e
theorem realizes (h : Overall.clean z) (r : Target z) :
    ∃ u, CNF.evalTotal u (joint z)=true ∧ label z u=r.val := by
  obtain ⟨a,g,t⟩ := r.2
  let v := expand (formula z) a
  let u := write z (Overall.best z) v
  have l : read z u=v := get _ _ _
  refine ⟨u,(together _ _).mpr ⟨Overall.transfer (Overall.highest h) (fun _ k => keep k _ _),?_⟩,?_⟩
  · rw [l];exact lift g
  rw [label,l];exact t

theorem right (h : CNF.evalTotal u (joint z)=true)
    (p : Overall.legal z v) (e : label z v=label z u)
    (k : ∀ b j, j<Tandem.span z → ∀ i r, v (field z b j i r)=u (field z b j i r)) :
    CNF.evalTotal v (joint z)=true := by
  have a (j : ℕ) (l : j<Tandem.span z) (i : Fin 3) :
      source (read z v) (code (formula z) (j,i)).var=
      source (read z u) (code (formula z) (j,i)).var :=
    congrFun (congrFun e ⟨j,l⟩) i
  obtain ⟨t,g⟩ := (exact _ _ _).mp ((together _ _).mp h).2
  refine (together _ _).mpr ⟨p,(exact _ _ _).mpr ⟨?_,?_⟩⟩
  · intro j l
    obtain ⟨i,q⟩ := t j l
    exact ⟨i,(a j l i).trans q⟩
  intro b j l i r
  rw [a j l i]
  exact (k b j l i r).trans (g b j l i r)

theorem core (z : Bits) :
    (∃ r, live z r) ↔ Tandem.test z := by
  rw [←Tandem.exact]
  exact ⟨fun ⟨_,x,k,_⟩ => ⟨x,k⟩,fun ⟨x,k⟩ => ⟨_,x,k,rfl⟩⟩

end
end KnotRoundTrip.Next.Shore.Triplet
