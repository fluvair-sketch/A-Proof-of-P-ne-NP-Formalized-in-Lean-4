import CutCalendar

/-! The very same two-symbol query as the worker, with a resource
bound that depends on the chosen horizon but not on the number
of test rows, the untouched tape positions or the selected cut. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

def exactRead (P : Packet) (j : ℕ) : Check P.D :=
  fun t m a v => t≤j ∧ Known P t m a v

theorem across (h : Limited P B) (e : B+j<2^u)
    (fit : P.D.w<u+1) (l : u+1≤P.w) :
    Tests P.D P.w (Slim.count P.w u (2^u)) (exactRead P j) := by
  obtain ⟨E,cal⟩ := calendar P u
  have q : Tests P.D (u+1) (512*(2^u+1)*(u+1+1))
      (Matches (2^u) (watch u) (states P) (data P)) :=
    Early.render fit (small h (by omega)) cal
  have choose (b : Fin 2 → Bool) :
      Slim.Under P.D P.w (512*(2^u+1)*(u+1+1))
        (fun t m a v => Slim.valid u j P.D t m a v ∧ Slim.modes u a=b) (Known P) := by
    obtain ⟨G,g,c,w⟩ := q
    obtain ⟨F,p,k,z⟩ := Slim.replace (Slim.typed P.D l b) G g
    refine ⟨F,p,k.trans_le c,?_⟩
    rintro t m a v _ ⟨⟨early,r,s,d⟩,rfl⟩
    have lens := z ⟨t,m,a,v⟩
    have bnd : NativeFits (u+1) t m (project u a) := by
      refine ⟨?_,?_,?_,?_,Slim.bound u a⟩ <;> rw [Nat.pow_succ] <;> omega
    apply (iff_of_eq (congrArg (·=true) lens)).trans
    apply (w _ _ _ v bnd).trans
    have low : B+t<2^u := by omega
    constructor
    · intro f
      obtain ⟨o,x⟩ := f (by omega)
      exact ⟨o,fun i => (x i (live _ _ _)).trans (values h low _ _)⟩
    rintro ⟨f,x⟩ _
    exact ⟨f,fun i _ => (x i).trans (values h low _ _).symm⟩
  have t := Slim.boxes (R:=Slim.valid u j P.D) (by omega : u≤P.w) choose
  have m : j<2^P.w := lt_of_lt_of_le (by omega : j<2^u)
    (Nat.pow_le_pow_right (by decide) (by omega))
  refine (Slim.close (Slim.tests P.D (by omega : u≤P.w) m) t).adjust ?_ ?_
  · unfold Slim.sum Slim.limit Slim.count
    simp only [Nat.add_assoc];nlinarith
  intro t m a v
  refine ⟨fun q => ⟨q.1.1,q.2⟩,fun q => ⟨⟨q.1,?_⟩,q.2⟩⟩
  have time := q.1
  obtain ⟨_,x,y,z⟩ := fields P h.1 t
  rw [q.2.1]
  unfold states
  exact ⟨by omega,by omega,by omega⟩

def computed (P : Packet) (j : ℕ) (A : BoolInv 2 P.D.toTM.Q) :=
  ∀ t m a v, NativeFits P.w t m a → (A t m a v=true ↔ exactRead P j t m a v)
theorem print (h : Limited P B) (e : B+j<2^u)
    (fit : P.D.w<u+1) (l : u+1≤P.w) :
    ∃ C : RawCircuit, C.WellFormed (Coast.Native.width P.w) ∧
      C.encode.length≤Coast.Table.price (Coast.Native.width P.w) (Slim.count P.w u (2^u)) ∧
      computed P j (invariantOfCode (k:=2) P.D P.w C) := by
  obtain ⟨G,r,p,x⟩ := across h e fit l
  let W := Coast.Native.width P.w
  let C := G.compileRaw W
  obtain ⟨wf,k,y⟩ := Raw.render W G (by unfold W Coast.Native.width;omega) r
  have c : C.encode.length≤Coast.Table.price W C.length :=
    RawCircuit.encode_length_le _ _ _ rfl wf.2
  refine ⟨C,wf,c.trans (Coast.Table.mono (k.trans_le p)),?_⟩
  intro t m a v b
  let z := query P.D P.w t m a v
  have size : z.length=W := fixed m a v
  change Binary.observe C z=true ↔ _
  rw [y z size]; exact x _ _ _ _ b

end
end KnotRoundTrip.Next.Shore.Cut
