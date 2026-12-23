import TSplice

/-! A proper initial segment also suffices for a two-way splice.
Advance both real computations and both crossed computations to the
next transfer. The issuing and receiving histories can have unrelated
durations. No input head return condition or clock is used. -/
namespace KnotRoundTrip.Next.Tape
open PNP.ClockBridge PNP.TriangleSimulation

variable {P : OneHead} {k : ℤ} {a : Bool} {x y z w : P.Config}
  {n m : ℕ} {q : Fin P.states} {u : List (Fin P.states)}

theorem silent (mix : Mix P k a x y z) (tx : accepts P x n)
    (e : trail P k n x=[]) : accepts P z n := by
  induction n generalizing x z with
  | zero =>
    change P.result z.control=some true
    rw [mix.control];exact tx
  | succ n ih =>
    rw [trail,mix.left] at e
    split at e
    · rename_i stay
      obtain ⟨c,p,l,r⟩ := common mix
      exact ih (x:=P.next x) (z:=P.next z) ⟨stay,mix.right,c,p,l,r⟩ tx e
    contradiction

structure Cross (P : OneHead) (k : ℤ) (a : Bool) (q : Fin P.states)
    (x y u z : P.Config) : Prop where
  side : west k u.pos=(!a)
  position : u.pos=endPos k a
  state : u.control=q
  control : z.control=u.control
  pos : z.pos=u.pos
  active : zone P k a z u
  passive : zone P k (!a) z y
  kept : zone P k (!a) x u

theorem follow (mix : Mix P k a x y z) (tx : accepts P x n)
    (e : trail P k n x=q::u) :
    ∃ x' z', Cross P k a q x y x' z' ∧
    (∃ j, accepts P x' j ∧ trail P k j x'=u) ∧
    ((∃ t, accepts P z' t) → ∃ r, accepts P z r) := by
  induction n generalizing x z with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨c,p,l,r⟩ := common mix
    rw [trail,mix.left] at e
    split at e
    · rename_i stay
      obtain ⟨x',z',v,b,h⟩ := ih (x:=P.next x) (z:=P.next z)
        ⟨stay,mix.right,c,p,l,r⟩ tx e
      refine ⟨x',z',⟨v.side,v.position,v.state,v.control,v.pos,v.active,v.passive,
        chain (fixed mix.left) v.kept⟩,b,?_⟩
      intro ok
      obtain ⟨i,f⟩ := h ok
      exact ⟨i+1,f⟩
    rename_i leave
    obtain ⟨on',at'⟩ := edge mix.left leave
    obtain ⟨state,rest⟩ := List.cons.inj e
    exact ⟨P.next x,P.next z,⟨on',at',state,c,p,l,r,fixed mix.left⟩,
      ⟨n,tx,rest⟩,fun ⟨i,h⟩ => ⟨i+1,h⟩⟩

theorem receive {x' y' z' w' : P.Config}
    (h : Cross P k a q x y x' z') (g : Cross P k a q y x y' w') :
    Mix P k (!a) x' y' w' :=
  ⟨h.side,g.side,g.control.trans (g.state.trans h.state.symm),
    g.pos.trans (g.position.trans h.position.symm),chain g.passive h.kept,
    by rw [Bool.not_not];exact g.active⟩

/-- One of the two spliced inputs has an accepting run. This works even
when the shorter record stops while the longer run later switches again. -/
theorem initial_splice (mix : Mix P k a x y z) (rev : Mix P k a y x w)
    (tx : accepts P x n) (ty : accepts P y m)
    (e : trail P k n x <+: trail P k m y) :
    (∃ t, accepts P z t) ∨ (∃ t, accepts P w t) := by
  obtain ⟨v,eq⟩ := e
  generalize hx : trail P k n x = r at eq
  induction r generalizing a x y z w n m with
  | nil => exact .inl ⟨n,silent mix tx hx⟩
  | cons c r ih =>
    obtain ⟨x',z',s,⟨i,hi,ri⟩,hz⟩ := follow mix tx hx
    obtain ⟨y',w',t,⟨j,hj,rj⟩,hw⟩ := follow rev ty
      (show trail P k m y=c::(r++v) from eq.symm)
    rcases ih (receive s t) (receive t s) hi hj ri rj.symm with h|h
    · exact .inr (hw h)
    exact .inl (hz h)

end KnotRoundTrip.Next.Tape
