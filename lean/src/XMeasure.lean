import XPacket

/-! The same program is used for all input lengths. This computation
counts addresses of one real board. No auxiliary or complete tableau
multiplicities are counted. -/
namespace KnotRoundTrip.Next.Carrier
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Thread (candidate best Public Built allowed marks)
open Register (Gate origin)
open Shores (span payload)
open Plain (price sound)
open Ambiguity (Counter trim total)
open TwistWord (positive)
open scoped Classical
noncomputable section

def sized (S : W → Finset W) (p : Polynomial ℕ) :=
  ∀ z, ∀ w∈S z, w.length≤p.eval z.length

variable {g : W → W} {S : W → Finset W} {p : Polynomial ℕ} {z x y : W}

theorem ceiling (t : W) :
    let x := board t
    Sign.normal x (crown x) ∧ crown x≠origin x ∧ Guard.start x<crown x := by
  let x := board t
  have m := highest t
  have h : crown x≠origin x := by
    intro e
    have v : Shores.side (crown x)=true := rfl
    rw [e,origin,Shores.repeated_side] at v;contradiction
  have j := m.2 _ (Guard.preset (source t)).1
  have k : Guard.start x≠crown x :=
    fun e => Bool.false_ne_true ((exact_cut t).symm.trans ((actual _ _).mpr e))
  exact ⟨Sign.normalized m,h,lt_of_le_of_ne j k⟩

theorem marked (q : sized S p) (z : W) :
    let x := instanceOf p z
    marks x (machine S p x)=insert (crown x) ((S z).image (addr x z)) := by
  let x := instanceOf p z
  ext a
  have bl : machine S p x a=true ↔ a=crown x ∨ a∈(S z).image (addr x z) := exactly S p z a
  rw [marks,Finset.mem_filter,bl,Finset.mem_insert]
  apply and_iff_right_of_imp
  rintro (rfl|t)
  · exact allowed.mpr (highest _).1.1
  obtain ⟨w,v,rfl⟩ := Finset.mem_image.mp t
  exact allowed.mpr (point (q _ w v)).1.1

theorem agree (q : sized S p) (z : W) :
    let x := instanceOf p z
    positive x (machine S p)=marks x (machine S p x) ∧
    positive x (trim (machine S p))=marks x (machine S p x) ∧
    machine S p x (Guard.start x)=false := by
  let x := instanceOf p z
  let d := machine S p
  have qual {a : W} (u : a∈marks x (d x)) :
      Sign.normal x a ∧ a≠origin x ∧ Guard.start x<a := by
    have t := (exactly S p z a).mp (Finset.mem_filter.mp u).2
    rcases t with rfl|v
    · exact ceiling (info p z)
    obtain ⟨w,j,rfl⟩ := Finset.mem_image.mp v
    exact ⟨(point (q _ w j)).2.1,(point (q _ w j)).2.2,above (q _ w j)⟩
  have e : positive x d=marks x (d x) := by
    ext a
    constructor
    · intro v
      obtain ⟨m,_,_,t⟩ := Finset.mem_filter.mp v
      exact Finset.mem_filter.mpr ⟨m,t⟩
    intro v
    obtain ⟨m,t⟩ := Finset.mem_filter.mp v
    exact Finset.mem_filter.mpr ⟨m,(qual v).2.1,(qual v).1,t⟩
  have f : d x (Guard.start x)=false := by
    by_contra! no
    have t : Guard.start x∈marks x (d x) :=
      Finset.mem_filter.mpr ⟨allowed.mpr (Guard.preset (rawSource p z)).1.1,
        Bool.eq_true_of_not_eq_false no⟩
    exact lt_irrefl _ (qual t).2.2
  refine ⟨e,?_,f⟩
  ext a
  have j : a∈positive x (trim d) ↔
      (a=Guard.start x ∧ Ambiguity.misses d (rawSource p z)) ∨ a∈Ambiguity.upper d x :=
    Ambiguity.clean_mem _ _
  rw [j,Ambiguity.upper,Finset.mem_filter,e]
  have l : ¬Ambiguity.misses d (rawSource p z) := fun t => Bool.false_ne_true (f.symm.trans t)
  simp only [l,and_false,false_or]
  exact and_iff_left_of_imp (fun m => (qual m).2.2)

theorem mass (q : sized S p) (z : W) :
    let x := instanceOf p z
    (marks x (machine S p x)).card=(S z).card+1 := by
  have ne : crown (instanceOf p z)∉(S z).image (addr (instanceOf p z) z) := by
    intro h
    obtain ⟨w,_,t⟩ := Finset.mem_image.mp h
    exact different _ _ _ t
  dsimp only
  rw [marked q z,Finset.card_insert_of_notMem ne,Finset.card_image_of_injective _ (separate _ _)]

theorem amount (b : ∀ x, Built x (g x)) (q : sized S p) (z : W)
    (i : Weave.OddCube.Corner) :
    let x := instanceOf p z
    let d := machine S p
    d x (Guard.start x)=false ∧
    price x (g x) (base x)=1 ∧
    price x (g x) (d x)=1+2*(S z).card ∧
    total d x=15*(1+2*(S z).card)^2 ∧
    TwistWord.index x d= -((S z).card:ℤ) ∧
    Ambiguity.excess d (rawSource p z)=(S z).card ∧
    Jones.Laurent.Coefficient (TwistWord.gain x (g x) d i) (-48*((S z).card:ℤ)^2) ∧
    (TwistWord.gain x (g x) d i=0 ↔ S z=∅) := by
  let x := instanceOf p z
  let d := machine S p
  have m := mass q z
  obtain ⟨e,t,no⟩ := agree q z
  have u : sound x (g x) (d x) := safe_machine _ _ (b x)
  have h := Cube.marked_count (b x) u
  have a := TwistWord.oriented (b x) d
  rw [Plain.unit (b x),e,m] at a
  rw [m] at h
  have l : price x (g x) (d x)=1+2*(S z).card := by omega
  have k : TwistWord.index x d= -((S z).card:ℤ) := by omega
  refine ⟨no,optimum (t:=info p z) (b x),l,(Ambiguity.paid (b x) u).1.trans
    (by rw [l]),k,?_,?_,?_⟩
  · change (positive x (trim d)).card-1=_
    rw [t,m,Nat.add_sub_cancel]
  · have c := TwistWord.coefficient (b x) d i
    rw [k,neg_sq] at c;exact c
  rw [(TwistWord.collapse (b x) d i).1,k,← Finset.card_eq_zero];omega

end
end KnotRoundTrip.Next.Carrier
