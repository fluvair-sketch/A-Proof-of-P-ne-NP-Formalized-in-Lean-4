import FourthRaise

/-! A set of three observed coordinates never includes all four controls. Lowering the remaining controls preserves the whole solution, since they occur only negatively, even when the marked coordinates are private wires. -/
namespace KnotRoundTrip.Next.Fourth
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

abbrev SetOfPins := Finset ℕ
variable {S : SetOfPins}
def lower (S : SetOfPins) (a : TotalAssignment) (i : ℕ) :=
  if i∈S ∨ 4 ≤ i then a i else false
theorem held (a : TotalAssignment) (u : i∈S) : lower S a i=a i :=
  ite_eq_left (.inl u)
theorem unchanged_bit (S : SetOfPins) (a : TotalAssignment) (u : 4 ≤ i) :
    lower S a i=a i := ite_eq_left (.inr u)
theorem had (h : lower S a i=true) : a i=true := by
  unfold lower at h;split at h
  · exact h
  contradiction
theorem slack (a : TotalAssignment) (c : S.card≤3) : ¬high (lower S a) := by
  intro h
  have on (i : ℕ) (p : i<4) (t : lower S a i=true) : i∈S := by
    by_contra v
    rw [lower,ite_eq_right (not_or.mpr ⟨v,not_le.mpr p⟩)] at t
    contradiction
  have g : Finset.range 4 ⊆ S := by
    intro i b
    rw [Finset.mem_range] at b
    apply on i b
    interval_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2.1
    · exact h.2.2.2
  have e := Finset.card_le_card g
  rw [Finset.card_range] at e
  omega
theorem switch (h : ok z a) (S : SetOfPins) : ok z (lower S a) := by
  have w (j r : ℕ) : lower S a (wire j r)=a (wire j r) :=
    unchanged_bit _ _ (by unfold wire;omega)
  have g (j : ℕ) (k : Fin 3) : hit (lower S a) z j k ↔ hit a z j k := by
    unfold hit;rw [unchanged_bit _ _ (by unfold datum;omega)]
  refine ⟨⟨fun t => (unchanged_bit _ _ (by decide)).trans (h.1.1 (had t)),
    fun t => (unchanged_bit _ _ (by decide)).trans (h.1.2 (had t))⟩,?_⟩
  intro j l
  obtain ⟨u,v,b,c,d⟩ := h.2 j l
  simp only [valid,w,g]
  exact ⟨fun x y => u (had x) (had y),fun x y => v x (had y),
    fun x y => b x (had y),c,d⟩

def rowId (i : ℕ) := (i-6)/5
def position (j : ℕ) (r : Fin 5) := 6+5*j+r.val
def group (z : W) (j : ℕ) :=
  Finset.univ.image (position j) ∪
  (Finset.univ : Finset (Fin 3)).image (fun k => datum (letter z j k).var)
def markedRows (S : SetOfPins) := S.image rowId
def region (z : W) (S : SetOfPins) :=
  Finset.range 6 ∪ (markedRows S).biUnion (group z)
theorem group_size (z : W) (j : ℕ) : (group z j).card≤8 := by
  unfold group
  refine (Finset.card_union_le _ _).trans ?_
  exact (Nat.add_le_add Finset.card_image_le Finset.card_image_le).trans (by simp)
theorem small (z : W) (k : S.card≤3) : (region z S).card≤30 := by
  have r : (markedRows S).card≤3 := Finset.card_image_le.trans k
  have h : ((markedRows S).biUnion (group z)).card≤(markedRows S).card*8 := by
    apply Finset.card_biUnion_le.trans
    have g := Finset.sum_le_sum (s:=markedRows S) (fun j _ => group_size z j)
    simpa using g
  refine (Finset.card_union_le _ _).trans ?_
  rw [Finset.card_range]
  omega
theorem covered (z : W) (v : i∈S) : i∈region z S := by
  apply Finset.mem_union.mpr
  by_cases b : i<6
  · exact .inl (Finset.mem_range.mpr b)
  refine .inr (Finset.mem_biUnion.mpr ⟨rowId i,Finset.mem_image_of_mem rowId v,?_⟩)
  refine Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
    ⟨⟨(i-6)%5,by omega⟩,Finset.mem_univ _,?_⟩))
  simp only [position,rowId]
  omega

end
end KnotRoundTrip.Next.Fourth
