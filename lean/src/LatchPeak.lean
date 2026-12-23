import LatchTicket

/-! Each maximum occurs among one positive anchor and at most
one explicit ticket per nonzero vertex adjacent to zero. This
also handles noncanonical native candidates with long suffixes. -/
namespace KnotRoundTrip.Next.Latch
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best ports Built Public)
open Flags (Graph startAt site wire)
open Spot.Free (board)
open Seam (post endAt)
open Shores (span payload)
open Chambers (width vertex trim)
open Chambers.Geo (Space cube corner)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {G : Graph} {d : Bool} {w z x v : W} {a b : TotalAssignment} {i j : ℕ}

variable {r : W}
theorem after_false (n : ℕ) (r w : W) :
    Shape.encode n (r++false::w)<Shape.encode n r := by
  simp only [Shape.encode,SAT.doubleBits,List.flatMap_append,List.flatMap_cons,List.append_assoc,
    List.cons_append,List.nil_append]
  exact List.Lex.cons (List.append_left_lt (List.Lex.rel (by decide : false<true)))

theorem bound (l : r.length≤v.length) (h : ∀ k, k<r.length →
    Assignment.get v k=Assignment.get r k) (q : Assignment.get v r.length=false) (n : ℕ) :
    Shape.encode n v≤Shape.encode n r := by
  have m : v.take r.length=r := by
    refine List.ext_getElem (by rw [List.length_take,Nat.min_eq_left l]) ?_
    intro i _ t
    have y := h i t
    simp [Assignment.get,t,t.trans_le l] at y
    rw [List.getElem_take];exact y
  rcases l.eq_or_lt with e|e
  · rw [List.take_of_length_le e.ge] at m;rw [m]
  have b : v[r.length]=false := by simpa [Assignment.get,e] using q
  have eq : v=r++false::v.drop (r.length+1) := calc
    v = v.take (r.length+1)++v.drop (r.length+1) := (List.take_append_drop _ _).symm
    _ = _ := by rw [List.take_succ_eq_append_getElem e,m,b];simp
  exact eq.symm ▸ (after_false n r (v.drop (r.length+1))).le

theorem upper (u : ThreeSAT.Witness (text G d z) v) (h : Assignment.get v 0=true) (n : ℕ) :
    ∃ i, near G i ∧ Shape.encode n v≤Shape.encode n (mark G z i) := by
  obtain ⟨i,e,p⟩ := recovers ((witness _ _ _ _).mp u).2 h
  have q := (emits e z).1
  have l : post G z<v.length := by
    by_contra! g
    have b := p (post G z) (Nat.le_succ _)
    rw [Assignment.get_of_length_le g,q.2.2.2.1] at b;contradiction
  refine ⟨i,e,bound ?_ (fun j a => ?_) ?_ _⟩
  · rw [mark_length];exact l
  · rw [reads e];rw [mark_length] at a;exact p _ a.le
  rw [mark_length,p _ le_rfl,q.2.2.2.2]

theorem yes (G : Graph) (d : Bool) (w : W) : text G d (board w)∈ThreeSAT.language :=
  (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,low _ _ _⟩

theorem covers (h : best (text G d (board w)) r) :
    let x := text G d (board w)
    r=stub x ∨ ∃ i, near G i ∧ r=Shape.encode (span x) (mark G (board w) i) := by
  obtain ⟨_,v,j⟩ := Twin.canonical h (yes _ _ _)
  cases f : Assignment.get (payload r) 0
  · exact .inl (le_antisymm (j.trans_le (low_bound v f _)) (h.2 _ (Shape.accepted (low _ _ _))))
  obtain ⟨i,p,t⟩ := upper v f (span (text G d (board w)))
  exact .inr ⟨i,p,le_antisymm (j.trans_le t) (h.2 _ (Shape.accepted (high p d w)))⟩

theorem closed (G : Graph) (d : Bool) (w : W) :
    let x := text G d (board w)
    best x (stub x) ↔ ¬∃ i, near G i := by
  dsimp only
  constructor
  · rintro h ⟨i,e⟩
    exact not_lt_of_ge (h.2 _ (Shape.accepted (high e d w))) (strict e _ _)
  intro n
  obtain ⟨r,v,_⟩ := Thread.max_unique (text G d (board w))
  rcases covers v with e|⟨i,t,_⟩
  · rwa [←e]
  exact (n ⟨i,t⟩).elim

theorem accepts (z : W) (d : Bool) : emit d z∈ThreeSAT.language ↔ Elevator.Middle.asks z := by
  by_cases t : Flags.marked z
  · obtain ⟨w,rfl⟩ : ∃ w, z=board w := ⟨_,t⟩
    rw [entry];exact iff_of_true (yes _ _ _) (NameSwap.panel_yes _)
  rw [emit,print,ite_eq_right t];exact Elevator.Middle.answer _
theorem original (q t : W) (d : Bool) :
    Elevator.Middle.rawQuestion q t ↔ emit d (Elevator.Middle.compress (pair q t))∈ThreeSAT.language := by
  rw [Elevator.Middle.independent_result.2.2.2.2.2 q t,
    Elevator.Middle.rightBoard,Elevator.Middle.answer,accepts]
end
end KnotRoundTrip.Next.Latch
