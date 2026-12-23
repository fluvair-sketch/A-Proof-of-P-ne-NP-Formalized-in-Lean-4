import QuartetNative
import QuartetEvent

/-! For a minimum-cost local family, an accepted prefix implies the first private wire and that wire rules out a matching last control. The two implications live in different windows. Only equality of the overlap counts moves between them. -/
namespace KnotRoundTrip.Next.AnyTicket.Quartet
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

variable {F : Family} {p : Key}
def centreCount (F : Family) (a b : Bool) := histogram F hub 0 1 a b
def columnCount (F : Family) (i : ℕ) (a b : Bool) := histogram F hub i 2 a b
def wireCount (F : Family) (j : ℕ) (p : Key) (i : ℕ) :=
  histogram F (left j p) i (gateH j p) (head p i) true

theorem blocked (g : j<Tandem.span z) (h : Local z F) (l : low F j)
    (p : Key) (r : i<2) :
    ∀ s, F (rightAt i j p) s (gateH j p)=true → F (rightAt i j p) s 2=(!p.2.2) := by
  obtain ⟨_,_,k,y⟩ := window g p
  have d := h.common _ _ k (y i r) (gateH j p) (by simp [marks,last,rightAt]) 2
    (by simp [marks,last,rightAt])
  have q : histogram F (last j p) (gateH j p) 2 true p.2.2=0 := by
    apply (empty_iff ..).mpr
    exact fun s a b => Bool.false_ne_true ((l p s).symm.trans (second_guard g h p s a b))
  rw [d] at q
  intro s t
  have v := (empty_iff ..).mp q s t
  exact (by decide : ∀ a b : Bool, a≠b → a=(!b)) _ _ v

theorem lower (g : j<Tandem.span z) (h : Local z F) (p : Key) (r : i<2) :
    implies (pick F (left j p) 0) (pick F (left j p) 1) p.1 p.2.1
      (pick F (left j p) i) (pick F (left j p) (gateH j p)) (head p i) true := by
  intro s a b
  refine ⟨?_,first_guard g h p s a b⟩
  interval_cases i
  · exact a
  exact b
theorem upper (g : j<Tandem.span z) (h : Local z F) (l : low F j) (p : Key) (r : i<2) :
    implies (pick F (rightAt i j p) i) (pick F (rightAt i j p) (gateH j p)) (head p i) true
      (pick F (rightAt i j p) i) (pick F (rightAt i j p) 2) (head p i) (!p.2.2) :=
  fun s v y => ⟨v,blocked g h l p r s y⟩

theorem relabel (g : j<Tandem.span z) (h : Local z F) (p : Key) (r : i<2) :
    histogram F (left j p) 0 1=histogram F hub 0 1 ∧
    histogram F (rightAt i j p) i (gateH j p)=histogram F (left j p) i (gateH j p) ∧
    histogram F (rightAt i j p) i 2=histogram F hub i 2 := by
  obtain ⟨a,b,_,f⟩ := window g p
  have y : i=0 ∨ i=1 := by omega
  exact ⟨h.common _ _ b a 0 (by simp [left,hub,marks]) 1 (by simp [left,hub,marks]),
    h.common _ _ (f _ r) b i (by rcases y with rfl|rfl <;> simp [marks,rightAt,left])
      (gateH j p) (by simp [marks,rightAt,left]),
    h.common _ _ (f _ r) a i (by rcases y with rfl|rfl <;> simp [marks,rightAt,hub])
      2 (by simp [marks,rightAt,hub])⟩

theorem sandwich (g : j<Tandem.span z) (h : Local z F) (l : low F j) (p : Key) (r : i<2) :
    centreCount F p.1 p.2.1 ≤ wireCount F j p i ∧
    wireCount F j p i ≤ columnCount F i (head p i) (!p.2.2) := by
  obtain ⟨a,b,c⟩ := relabel g h p r
  unfold centreCount wireCount columnCount
  constructor
  · rw [←a];exact count_le (lower g h p r)
  rw [←b,←c];exact count_le (upper g h l p r)

end
end KnotRoundTrip.Next.AnyTicket.Quartet
