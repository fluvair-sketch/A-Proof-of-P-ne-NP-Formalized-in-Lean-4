import LiftFinish

/-! Two opposite lifted edges are the minimum cut, realised by one
Boolean label. Reconnecting the two ends with that label held fixed
creates honest period-three cycles, but BOTH new links lose the
common wrong-room feedback. That loss is essential. -/
namespace Elevator.Seam
open Complexity LivePairs LiveFork FixedTests
open scoped Classical
noncomputable section

def label (w : World) := w.2 ^^ decide (w.1=1)
def glued (w : World) : World := (w.1+1,if w.1=2 then w.2 else !w.2)
def policy (s : Bool) : Rule := (1,fun v => if (decide (v=1) ^^ s) then 0 else 2)

theorem surgery : ∀ w : World,
    glued (glued (glued w))=w ∧ glued w≠w ∧ glued (glued w)≠w ∧
    label (glued w)=label w ∧
    (label (turn w)≠label w ↔ w.1=2) ∧
    (w.1≠2 → glued w=turn w) ∧
    (w.1=2 → ∀ d, room w d≠room (glued w) d) := by decide

theorem route : ∀ w : World, wins (policy (label w)) w := by unfold wins;decide
theorem one_bit : adapt label :=
  ⟨fun s => (policy s).1,fun s => (policy s).2,route⟩

theorem preserves_implies_turn {g : World → World} (next : ∀ w, (g w).1=w.1+1)
    (same : ∀ w, ∃ d, room w d≠0 ∧ room w d=room (g w) d) :
    g=turn := by
  funext w
  have no : w≠g w := fun h => (by decide : ∀ a : Door, a≠a+1) _
    ((congrArg Prod.fst h).trans (next w))
  rcases (neighbours w (g w) no).mp (same w) with a|b
  · exact a.symm
  · have bad := congrArg Prod.fst b
    change (g w).1+1=w.1 at bad
    rw [next] at bad
    exact ((by decide : ∀ a : Door, a+1+1≠a) _ bad).elim

theorem keeps_twist {g : World → World} (next : ∀ w, (g w).1=w.1+1)
    (same : ∀ w, ∃ d, room w d≠0 ∧ room w d=room (g w) d) :
    ∀ w, g (g (g w))≠w := by
  rw [preserves_implies_turn next same]
  exact fun w => (twist w).1.symm ▸ (twist w).2.2

variable {Y : Type}
def cuts (f : World → Y) := Finset.univ.filter (fun w => f w≠f (turn w))
def half (w : World) : Finset World := {w,turn w,turn (turn w)}
theorem opposite : ∀ w : World, ∀ u∈half w, ∀ v∈half (flip w), u≠v := by decide

theorem local_test (f : World → Y) (w : World) :
    ¬flatAt f w ↔ ∃ u∈half w, u∈cuts f := by
  simp only [flatAt,half,cuts,Finset.mem_insert,Finset.mem_singleton,
    Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h
    by_contra! all
    exact h ⟨all _ (Or.inl rfl),all _ (Or.inr (Or.inl rfl)),
      (all _ (Or.inr (Or.inr rfl))).trans (congrArg f (twist w).1)⟩
  · rintro ⟨u,p,ne⟩ ⟨a,b,c⟩
    rcases p with rfl|rfl|rfl
    · exact ne a
    · exact ne b
    · exact ne (c.trans (congrArg f (twist w).1.symm))

theorem two_cuts {f : World → Y} (ok : adapt f) : 2≤(cuts f).card := by
  let w : World := (0,false)
  have hit (v : World) := (local_test f v).mp
    (fun h => (strategy f).mpr ⟨v,h⟩ ok)
  obtain ⟨a,p,r⟩ := hit w
  obtain ⟨b,q,s⟩ := hit (flip w)
  have diff := opposite w a p b q
  have sub : ({a,b} : Finset World) ⊆ cuts f := by
    intro c h
    simp only [Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl
    · exact r
    · exact s
  have size := Finset.card_le_card sub
  simpa [diff] using size

theorem antipodal {f : World → Y} (ok : adapt f) (price : (cuts f).card=2) :
    ∃ a, cuts f={a,flip a} := by
  obtain ⟨a,b,_,e⟩ := Finset.card_eq_two.mp price
  have cover (w : World) : a∈half w ∨ b∈half w := by
    obtain ⟨c,h,p⟩ := (local_test f w).mp (fun q => (strategy f).mpr ⟨w,q⟩ ok)
    rw [e,Finset.mem_insert,Finset.mem_singleton] at p
    rcases p with rfl|rfl
    · exact Or.inl h
    · exact Or.inr h
  have must : ∀ a b : World, (∀ w, a∈half w ∨ b∈half w) → b=flip a := by decide
  exact ⟨a,e.trans (by rw [must a b cover])⟩

theorem optimal : cuts label={(2,false),(2,true)} ∧ (cuts label).card=2 := by
  have e : cuts label={(2,false),(2,true)} := by
    ext w
    simp only [cuts,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,Finset.mem_singleton]
    exact (by decide : ∀ v : World, label v≠label (turn v) ↔ v=(2,false) ∨ v=(2,true)) w
  exact ⟨e,by rw [e];decide⟩

def readable (F : ℕ → SAT.CNF) :=
  ∃ c : W → Bool, quick c ∧ ∀ z w, promise z w →
    c (packed (query F z (test label)))=label w

theorem seam_iff {F : ℕ → SAT.CNF} (r : Building F) : readable F ↔ P=NP := by
  constructor
  · rintro ⟨c,p,h⟩
    apply ride_iff.mp
    have q : quick (fun z => c (packed (query F z (test label)))) :=
      fun i => (p i).comp (r.fast _)
    refine ⟨_,map_quick q policy,fun z w live => ?_⟩
    change wins (policy (c (packed (query F z (test label))))) w
    rw [h z w live]
    exact route w
  · intro eq
    obtain ⟨c,p,h⟩ := colour_of_eq eq
    refine ⟨c,p,fun z w a => ?_⟩
    have hit := r.forced a.1 (row w) a.2 (test label)
    rw [selection,named] at hit
    exact h _ _ hit

end
end Elevator.Seam
#print axioms Elevator.Seam.surgery
#print axioms Elevator.Seam.keeps_twist
#print axioms Elevator.Seam.two_cuts
#print axioms Elevator.Seam.antipodal
#print axioms Elevator.Seam.optimal
#print axioms Elevator.Seam.seam_iff
