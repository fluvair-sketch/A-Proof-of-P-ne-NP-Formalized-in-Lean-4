import OwnWindow

/-! A prediction on finite control, together with a congruence
which may forget inert data. Motion is tested on the *actual*
transition, not by giving the simulated program any new operations. -/
namespace CoastlineQ.Own.Motion
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open scoped Classical
noncomputable section

structure Model (M : TM 1) where
  color : M.Q → M.Q
  predict : M.Q → M.Q
  dir : M.Q → Dir3

variable {M : TM 1}

structure Correct (F : Model M) : Prop where
  halted : ∀ q r, F.color q=F.color r → (q=M.qhalt ↔ r=M.qhalt)
  same : ∀ q r (i w o : Γ), F.color q=F.color r → q≠M.qhalt →
    let a := M.δ q i (fun _ => w) o
    let b := M.δ r i (fun _ => w) o
    F.color a.1=F.color b.1 ∧ a.2=b.2

/-- Conditions for one step to be charged together with its
neighbors. A change of direction incurs an exception even when
nothing is written. Positions 0 of the writable tapes are excluded
by the two symbol inequalities. -/
def regular (F : Model M) (q : M.Q) (i w o : Γ) :=
  let a := M.δ q i (fun _ => w) o
  w≠Γ.start ∧ o≠Γ.start ∧
    F.color a.1=F.predict (F.color q) ∧ F.dir a.1=F.dir q ∧
    a.2.2.2.1=Dir3.stay ∧ a.2.2.2.2.1 0=F.dir q ∧ a.2.2.2.2.2=Dir3.stay ∧
    (a.2.1 0).toΓ=w ∧ a.2.2.1.toΓ = o

def calm (F : Model M) (c : Cfg 1 M.Q) :=
  regular F c.state c.input.read (c.work 0).read c.output.read

def frame (M : TM 1) (c : Cfg 1 M.Q) (s : ℕ) := (Elevator.Third.tick M)^[s] c

def changes (F : Model M) (c : Cfg 1 M.Q) (T : ℕ) :=
  ((Finset.range T).filter fun s => ¬calm F (frame M c s)).card

def radius (M : TM 1) (c : Cfg 1 M.Q) (T B : ℕ) :=
  ∀ s≤T, metaAtMost B (viewMeta (frame M c s))

/-- An uncompressed fallback: the cost bound counts all steps,
including those that might happen to match the identity prediction. -/
def full (M : TM 1) : Model M := ⟨id,id,fun _ => Dir3.stay⟩
theorem full_ok (M : TM 1) : Correct (full M) :=
  ⟨fun q r e => by change q=r at e;rw [e],
    fun q r _ _ _ h _ => by change q=r at h;subst r;exact ⟨rfl,rfl⟩⟩

theorem trivial_bound (F : Model M) (c : Cfg 1 M.Q) (T : ℕ) :
    changes F c T≤T :=
  (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

theorem tick (M : TM 1) (c : Cfg 1 M.Q) (s : ℕ) :
    frame M c (s+1)=Elevator.Third.tick M (frame M c s) := Function.iterate_succ_apply' _ _ _

theorem split (F : Model M) (c : Cfg 1 M.Q) (u v : ℕ) :
    changes F c (u+v)=changes F c u+changes F (frame M c u) v := by
  have eq : Finset.range (u+v)=Finset.range u ∪
      (Finset.range v).image (fun i => u+i) := by
    ext i
    simp only [Finset.mem_union,Finset.mem_range,Finset.mem_image]
    constructor
    · intro h
      by_cases early : i<u
      · exact .inl early
      exact .inr ⟨i-u,by omega,by omega⟩
    rintro (a|⟨j,b,e⟩) <;> omega
  have dis : Disjoint (Finset.range u) ((Finset.range v).image (fun i => u+i)) := by
    rw [Finset.disjoint_left]
    intro i l r
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp r
    exact Nat.not_lt_of_ge (Nat.le_add_right _ _) (Finset.mem_range.mp l)
  have time (i : ℕ) : frame M c (u+i)=frame M (frame M c u) i := by
    rw [frame,Nat.add_comm,Function.iterate_add_apply];rfl
  unfold changes
  rw [eq,Finset.filter_union,Finset.card_union_of_disjoint
    (Disjoint.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _) dis),
    Finset.filter_image,Finset.card_image_of_injective _ (fun _ _ => Nat.add_left_cancel)]
  simp only [time]

end
end CoastlineQ.Own.Motion
#print axioms CoastlineQ.Own.Motion.full_ok
#print axioms CoastlineQ.Own.Motion.split
