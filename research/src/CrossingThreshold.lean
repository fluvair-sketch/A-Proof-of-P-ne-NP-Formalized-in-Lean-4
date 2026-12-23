import CrossingLast

/-! The priced predicate uses one actual packet and one code throughout each trial. The possible minimum over all packets with the same observed past is a nondecreasing integer. It jumps strictly over the original cubic budget at the last opposing read. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
variable {F : Bits → Bits} {B K C b : ℕ}
def feasible (M : TM j) (x : Bits) (t b : ℕ) :=
  ∃ y : Bits, y.length=x.length ∧ samePast M x y t ∧ ∃ c : Bits, Full y c ∧ c.length≤b
def price (M : TM j) (x : Bits) (t : ℕ) :=
  if h : ∃ b, feasible M x t b then Nat.find h else 0

theorem candidate (a : Full x c) (M : TM j) (t : ℕ) : feasible M x t c.length :=
  ⟨x,rfl,fun _ _ => rfl,c,a,le_rfl⟩
theorem paid (a : Full x c) (M : TM j) (t : ℕ) : feasible M x t (price M x t) := by
  have e : ∃ b, feasible M x t b := ⟨_,candidate a M t⟩
  rw [price,dite_eq_left e]
  exact Nat.find_spec e
theorem smaller (f : feasible M x t b) : price M x t≤b := by
  have e : ∃ b, feasible M x t b := ⟨_,f⟩
  rw [price,dite_eq_left e]
  exact Nat.find_min' _ f
theorem prices (a : Full x c) (l : t≤u) :
    price M x t ≤ price M x u ∧ price M x u≤c.length := by
  obtain ⟨y,e,h,s⟩ := paid a M u
  exact ⟨smaller ⟨y,e,before M h l,s⟩,smaller (candidate a M u)⟩

theorem value (a : Full x c) (M : TM j) (t : ℕ) :
    price M x t≤x.length^3 ↔ ∃ y∈Shore.Q, y.length=x.length ∧ samePast M x y t := by
  constructor
  · intro l
    obtain ⟨y,v,k,z,⟨m,b⟩,p⟩ := paid a M t
    exact ⟨y,(Shore.original _).mpr ⟨m,z,by rw [v];exact p.trans l,b⟩,v,k⟩
  rintro ⟨y,h,v,k⟩
  obtain ⟨m,z,p,b⟩ := (Shore.original _).mp h
  rw [v] at p
  exact smaller ⟨y,v,k,z,⟨m,b⟩,p⟩

theorem strict (d : M.DecidesInTime Shore.Q T) (pt : Point M F B K C x) (t₀ : cutsAt M t x y) :
    (∀ i≤t, price M x i ≤ x.length^3) ∧
    (∀ i, t < i → x.length^3<price M x i ∧ price M x i≤(F x).length) ∧
    ∀ i, M.halted (run M x i) → price M x i=(F x).length := by
  obtain ⟨len,_,yes,p,_,all,_⟩ := t₀
  have full := pt.vertical.2.1.1
  refine ⟨fun i l => (value full M i).mpr ⟨y,yes,len.symm,before M p l⟩,
    fun i l => ⟨lt_of_not_ge ?_,smaller (candidate full M i)⟩,fun i halt => ?_⟩
  · intro k
    obtain ⟨v,h,len,s⟩ := (value full M i).mp k
    exact all v len ((Elevator.Third.intersection ..).mpr (before M s l)) h
  obtain ⟨u,e,w,b,h,k⟩ := paid full M i
  have head := pt.horizontal.1
  have found : ∃ r < i, arrival M x (x.length+1) r := by
    obtain ⟨r,b',_⟩ := reaches d (Nat.succ_pos x.length) head le_rfl
    refine ⟨r,lt_of_not_ge ?_,b'⟩
    intro g
    obtain ⟨z,⟨w',eq⟩,m⟩ := extension d head i
    have same : agrees x z (x.length+1) := common (u:=[]) (List.append_nil _).symm eq.symm rfl
    have early := before M (shared same b'.2) g
    have state : (run M x i).state=(run M z i).state :=
      congrArg Prod.fst (local_eq _ early)
    exact m (state.symm.trans halt)
  obtain ⟨r,q,b'⟩ := found
  have v := before M w (show r ≤ i from q.le)
  have z := (spatial _ _ _ _).mp v
  rw [(old_cross M _ b').1] at z
  have g := Depth.word_eq e z
  subst u
  exact le_antisymm (smaller (candidate full M i)) ((pt.vertical.2.1.2 _ h).trans k)

end
end KnotRoundTrip.Next.Crossing
