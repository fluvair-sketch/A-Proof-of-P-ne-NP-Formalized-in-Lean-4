import LiftAnswers

/-! The best right ticket of the actual elevator expansion belongs
to a short list generated from the middle board alone. Variable lengths
are *not* padded to a common assignment. They compete as full addresses. -/
namespace KnotRoundTrip.Next.LiftAnswers
open Complexity Complexity.SAT BarrierRoundTrip
open Elevator.Middle
open Thread (best)
open Shores (payload span)
open scoped Classical
noncomputable section

theorem same_width {u v : W} (l : u.length=v.length)
    (d : ∀ i, Assignment.get u i=true → Assignment.get v i=true)
    (tail : W) : doubleBits u++tail ≤ doubleBits v++tail := by
  induction u generalizing v with
  | nil =>
    have e : v=[] := List.eq_nil_of_length_eq_zero l.symm
    rw [e]
  | cons a u ih =>
    cases v with
    | nil => simp at l
    | cons b v =>
      have ab : a=true → b=true := d 0
      have rem : ∀ i, Assignment.get u i=true → Assignment.get v i=true :=
        fun i => d (i+1)
      have t := ih (Nat.succ.inj l) rem
      simp only [doubleBits_cons,List.cons_append]
      by_cases eq : a=b
      · subst b;exact Shape.prepend_le (Shape.prepend_le t)
      have h : a<b := (by decide : ∀ i j : Bool, (i=true → j=true) → i≠j → i<j) _ _ ab eq
      exact le_of_lt (List.Lex.rel h)

def bound (z : W) := (rightBoard z).length+2
def ticket (z : W) (b : Bool) (n : ℕ) :=
  Shape.encode (span (rightBoard z)) (high z b n)
def among (z : W) (P : W → Prop) :=
  ∃ b : Bool, ∃ n < bound z, P (ticket z b n)

theorem cover {z a : W} (h : best (rightBoard z) a) :
    a=Register.origin (rightBoard z) ∨ among z (·=a) := by
  by_cases eq : a=Register.origin (rightBoard z)
  · exact .inl eq
  obtain ⟨p,e⟩ := Shape.canonical h eq
  obtain ⟨u,d⟩ := improves p
  have l : (up z (payload a)).length=(payload a).length := length _ _ _
  have big : Shape.encode (span (rightBoard z)) (payload a) ≤
      Shape.encode (span (rightBoard z)) (up z (payload a)) := by
    simp only [Shape.encode,l]
    exact Shape.prepend_le (same_width l.symm d _)
  have hi := h.2 _ (Shape.accepted u)
  have le := ThreeSAT.witness_length_le _ _ p
  exact .inr ⟨base (payload a),(payload a).length,Nat.lt_succ_of_le le,
    le_antisymm hi (e.trans_le big)⟩

def wins (z a : W) := Thread.candidate (rightBoard z) a ∧
  ¬ among z (fun h => Thread.candidate (rightBoard z) h ∧ Thread.leading a h)

theorem correct (z a : W) : wins z a ↔ best (rightBoard z) a := by
  constructor
  · rintro ⟨c,no⟩
    obtain ⟨h,m,_⟩ := Thread.max_unique (rightBoard z)
    have t : h≤a := by
      rcases cover m with e|⟨b,n,l,e⟩
      · rw [e,Register.origin]
        rcases c.2 with q|q
        · exact q.ge
        exact le_of_lt (Thread.preferred (Shores.repeated_side (rightBoard z) false) q.1
          (by rw [Shores.repeated,List.length_replicate,Shores.span];omega))
      apply le_of_not_gt
      intro small
      exact no ⟨b,n,l,by rw [e];exact ⟨m.1,(Thread.leading_iff _ _ (c.1.trans m.1.1.symm)).mpr small⟩⟩
    exact ⟨c,fun _ p => (m.2 _ p).trans t⟩
  intro h
  refine ⟨h.1,?_⟩
  rintro ⟨b,n,_,p,w⟩
  exact not_lt_of_ge (h.2 _ p) ((Thread.leading_iff _ _ (h.1.1.trans p.1.symm)).mp w)

/-- The fallback contains no set bit. A single public function of z can
therefore emit the entire winning address without a candidate as input. -/
def setAt (z : W) (i : ℕ) :=
  among z (fun a => wins z a ∧ Assignment.get a i=true)
def solve (z : W) :=
  (List.range (span (rightBoard z))).map (fun i => decide (setAt z i))

theorem bit {z a : W} (h : best (rightBoard z) a) (i : ℕ) :
    setAt z i ↔ Assignment.get a i=true := by
  constructor
  · rintro ⟨b,n,l,w,q⟩
    exact ((Thread.max_unique _).unique ((correct _ _).mp w) h) ▸ q
  intro q
  rcases cover h with e|⟨b,n,l,e⟩
  · rw [e,Register.origin,Shores.repeated,Assignment.get,List.getElem?_replicate] at q
    split at q <;> contradiction
  exact ⟨b,n,l,by rw [e];exact ⟨(correct _ _).mpr h,q⟩⟩

theorem selected (z : W) : best (rightBoard z) (solve z) := by
  obtain ⟨a,m,_⟩ := Thread.max_unique (rightBoard z)
  suffices eq : solve z=a by rw [eq];exact m
  refine List.ext_getElem (by simp [solve,m.1.1]) ?_
  intro i _ l
  apply Bool.eq_iff_iff.mpr
  simp only [solve,List.getElem_map,List.getElem_range,decide_eq_true_iff,bit m]
  simp [Assignment.get,l]

end
end KnotRoundTrip.Next.LiftAnswers
