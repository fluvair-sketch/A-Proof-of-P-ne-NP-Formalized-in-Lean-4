import FeedbackList

/-! Both responses are legal on the same fixed self packet and the same bit budget, including any retained list below the native limit. Legality imposes no execution order. Applying the two idempotents in opposite orders always yields different truth values. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

namespace Native
open Complexity Complexity.TM
open BarrierRoundTrip
open PNPBlueprint.FixedAlternation.NativeSafety
variable {p c r x y : W} {A R : W → W} {i j w n : ℕ} {S : List W}

def eligible (p : W) := p∈Shore.dom ∧ p∉Shore.Q ∧ Shore.all_fit p
def reserve (p : W) (S : List W) :=
  widthOK p S ∧ S.length<Coast.Native.limit p.length

theorem simultaneous (g : eligible p) (a : chooses A) (v : widthOK p S)
    (l : S.length≤Coast.Native.limit p.length) : agrees p (print A p S) S := by
  obtain ⟨c,u,t⟩ := g.2.2 S.toFinset ((List.toFinset_card_le S).trans l)
  exact a _ _ v ⟨c,u,fun r h => (Shore.applies ..).mpr ⟨g.1,t r (List.mem_toFinset.mpr h)⟩⟩

def defend (R : W → W) (p c : W) := R (pair p c)
def offer (A : W → W) (p : W) (S : List W) (r : W) := print A p (r::S)
structure Legal (p : W) (S : List W) (a r : W → W) : Prop where
  expand : ∀ y : W, y.length=Shore.width p → agrees p (a y) (y::S)
  audit : ∀ c : W, c.length≤p.length^3 → (r c).length=Shore.width p ∧ ¬demand p c (r c)

theorem reacts (g : eligible p) (a : chooses A) (t : Crossing.contest R)
    (v : reserve p S) : Legal p S (offer A p S) (defend R p) := by
  constructor
  · intro r e
    apply simultaneous g a
    · intro y h
      rcases List.mem_cons.mp h with rfl|h
      · exact e
      exact v.1 _ h
    exact v.2
  intro c l
  exact (t p g.1 c).mp (fun k => g.2.1 ((Shore.original _).mpr ⟨g.1,c,l,k⟩))

variable {a d : W → W}
theorem new_row (h : Legal p S a d) (v : r.length=Shore.width p) :
    (d (a r)).length=Shore.width p ∧ d (a r)∉r::S := by
  have l := h.expand r v
  have m := h.audit _ l.1
  exact ⟨m.1,fun k => m.2 (l.2 _ k)⟩

def state (p : W) (S : List W) (q : W × W) := agrees p q.1 S ∧ q.2.length=Shore.width p
def yes (p : W) (q : W × W) := demand p q.1 q.2
def horizontal (d : W → W) (q : W × W) := (q.1,d q.1)
def vertical (a : W → W) (q : W × W) := (a q.2,q.2)

theorem legal_pair (h : Legal p S a d) {q : W × W} (v : state p S q) :
    (state p S (horizontal d q) ∧ ¬yes p (horizontal d q)) ∧
    (state p S (vertical a q) ∧ yes p (vertical a q)) := by
  have k := h.audit _ v.1.1
  have u := h.expand _ v.2
  exact ⟨⟨⟨v.1,k.1⟩,k.2⟩,⟨⟨⟨u.1,fun _ r => u.2 _ (List.mem_cons_of_mem _ r)⟩,
    v.2⟩,u.2 _ (List.mem_cons_self ..)⟩⟩

theorem not_commute (h : Legal p S a d) {q : W × W} (v : state p S q) :
    horizontal d (horizontal d q)=horizontal d q ∧
    vertical a (vertical a q)=vertical a q ∧
    (state p S (vertical a (horizontal d q)) ∧ yes p (vertical a (horizontal d q))) ∧
    (state p S (horizontal d (vertical a q)) ∧ ¬yes p (horizontal d (vertical a q))) ∧
    vertical a (horizontal d q)≠horizontal d (vertical a q) := by
  have x := (legal_pair h (legal_pair h v).1.1).2
  have y := (legal_pair h (legal_pair h v).2.1).1
  exact ⟨rfl,rfl,x,y,fun e => y.2 (e ▸ x.2)⟩

theorem disjoint (h : Legal p S a d) :
    ¬∃ q, state p S q ∧ horizontal d q=q ∧ vertical a q=q := by
  rintro ⟨q,v,x,y⟩
  have u := legal_pair h v
  have k := u.1.2
  rw [x] at k
  exact k (y ▸ u.2.2)

theorem nonempty (h : Legal p S a d) : ∃ q, state p S q := by
  let r := List.replicate (Shore.width p) false
  have u := h.expand r List.length_replicate
  exact ⟨(a r,r),⟨u.1,fun _ g => u.2 _ (List.mem_cons_of_mem _ g)⟩,List.length_replicate⟩

end Native

end
end KnotRoundTrip.Next.Feedback
