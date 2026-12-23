import TripletSemantics
import TripletWidth

/-! Both new expansions are literal right inverses. Neither uses
any datum other than the current board, and every desired pair of
coordinates extends whenever it extends on the product board. -/
namespace KnotRoundTrip.Next.Shore.Triplet
open Complexity Complexity.SAT
open Pick (Block stream)
open Tandem (Place Core Port Covers panel reference code formula span message)
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {x y z : Bits} {a b c d : Bool} {f : ℕ → Block}
variable {s : Data} {u v : TotalAssignment}

theorem either (z : Bits) (i : ℕ) : ∃ p, Overall.N z ≤ i → loc z p=i := by
  by_cases h : Overall.N z ≤ i
  · obtain ⟨p,g⟩ := covers_index h
    exact ⟨p,fun _ => g⟩
  exact ⟨.inl 0,fun k => (h k).elim⟩

theorem install (d : Bool) (p : Overall.legal z u) (i j : ℕ) :
    ∃ v, accepts d z v ∧ v i=u i ∧ v j=u j := by
  obtain ⟨x,g⟩ := either z i
  obtain ⟨y,h⟩ := either z j
  obtain ⟨a,s,e,f⟩ := unrestricted d (formula z) (Tandem.span z) x y (read z u x)
    (read z u y) (fun l => congrArg _ l)
  have locate (k : ℕ) (r) (m : Overall.N z ≤ k → loc z r=k) (q : a r=read z u r) :
      write z u a k=u k := by
    rcases lt_or_ge k (Overall.N z) with l|l
    · exact keep l _ _
    rw [←m l]
    exact (congrFun (get z u a) r).trans q
  exact ⟨write z u a,⟨Overall.transfer p (fun _ t => keep t u a),by rw [get];exact s⟩,
    locate _ x g e,locate _ y h f⟩

theorem projection (z : Bits) (d : Bool) (i j : ℕ) (a b : Bool) :
    Tandem.pairView (board z d) i j a b ↔ Tandem.pairView (Overall.base z) i j a b := by
  simp only [Tandem.pairView,truth,Overall.rows]
  constructor
  · rintro ⟨u,h,t,v⟩
    exact ⟨u,h.1,t,v⟩
  rintro ⟨u,h,rfl,rfl⟩
  exact install d h i j
theorem returns (d : Bool) (x : Bits) :
    Overall.compress (emit d (Overall.compress x)) = Overall.compress x := by
  refine Eq.trans ?_ (Overall.hull_same x)
  apply Overall.factors
  intro i b
  rw [emit,Overall.hull,Overall.semantic (typed _ d),Overall.semantic (Overall.typed _)]
  simpa only [Tandem.pairView,and_self] using projection (Overall.compress x) d i i b b

def joint (z : Bits) := board z true ++ board z false
theorem intersection (z : Bits) :
    (joint z).Satisfiable ↔ Overall.clean z ∧ Tandem.test z := by
  rw [CNF.satisfiable_iff_functionSatisfiable_internal,←Tandem.exact]
  constructor
  · rintro ⟨u,a⟩
    obtain ⟨p,q⟩ := (together _ _).mp a
    exact ⟨Overall.possible p,_,satisfies q⟩
  rintro ⟨ok,x,g⟩
  let v := expand (formula z) x
  let u := write z (Overall.best z) v
  refine ⟨u,(together _ _).mpr ⟨Overall.transfer (Overall.highest ok)
    (fun _ t => keep t _ _),?_⟩⟩
  rw [show read z u=v from get _ _ _]
  exact lift g
theorem hard (x : Bits) :
    (joint (Tandem.middle x)).Satisfiable ↔ x∈SAT.language := by
  rw [intersection,Tandem.middle,Tandem.original,Overall.viable,and_iff_right (Overall.yes x)]
theorem solutions (z : Bits) (d : Bool) :
    emit d z∈ThreeSAT.language ↔ Overall.clean z := by
  rw [emit,ThreeSAT.encode_mem_language_iff,and_iff_right (typed z d),
    CNF.satisfiable_iff_functionSatisfiable_internal]
  constructor
  · rintro ⟨u,g⟩
    exact Overall.possible ((truth _ _ _).mp g).1
  intro v
  obtain ⟨a,t,_⟩ := install d (Overall.highest v) 0 0
  exact ⟨a,(truth _ _ _).mpr t⟩

end
end KnotRoundTrip.Next.Shore.Triplet
