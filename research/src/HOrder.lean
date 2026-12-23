import HErase
import VSwitch
import Mathlib.Algebra.Field.ZMod

/-! Exact order on the switch cube. All k=2^n switch groups
are physically disjoint. Each group toggles the undercrossing of
the chosen meridians in the *post* part only. -/
namespace KnotRoundTrip.Next.Universal.Hide
open KnotRoundTrip.Next.Universal.Small (F)
open scoped Classical
noncomputable section
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

variable (n : ℕ) {I : Type} [Fintype I]
def keep (I : Type) [Fintype I] (v : Cube.W) : Wire.Pin (Larger n I) → Bool
  | .inr (.inl (.inr j,false)) => Cube.flag v j.val
  | _ => true

def ones := List.replicate (2^n) true

theorem keep_all (I : Type) [Fintype I] (i : Wire.Pin (Larger n I)) :
    keep n I (ones n) i=true := by
  rcases i with i|(j|j)
  · rfl
  · rcases j with ⟨u|u,b⟩
    · cases b <;> rfl
    cases b
    · change Cube.flag _ _=true
      simp [Cube.flag,ones]
    · rfl
  rfl

theorem missing (I : Type) [Fintype I] {v : Cube.W} (l : v.length=2^n) (ne : v≠ones n) :
    ∃ i<2^n, keep n I v (.inr (tag n I i))=false := by
  by_contra! no
  apply ne
  refine List.ext_getElem (by simp [l,ones]) (fun k low _ => ?_)
  have less := low.trans_eq l
  have u : Cube.flag v (k%(2^n))=true := Bool.eq_true_of_not_eq_false (no k less)
  rw [Nat.mod_eq_of_lt less,Cube.flag,List.getElem?_eq_getElem low,Option.getD_some] at u
  simpa only [ones,List.getElem_replicate] using u

variable (w : List (Net.Gate I)) (x y : Net.State I)

def raw (s : Bool) (v : Cube.W) :=
  let t := Link.layout (Larger n I)
  Small.countAll (closed n (tag n I) (Switch.values (liftState n x)) (Switch.values (liftState n y))
    t.through t.order (Wire.system t.route (liftNet n w)) (keep n I v) s)

theorem full (s : Bool) : raw n w x y s (ones n)=count n w x y s := by
  unfold raw count number
  dsimp only
  rw [known _ _ _ _ _ _ _ _ _ (keep_all n I)]

theorem disabled {v : Cube.W} (l : v.length=2^n) (ne : v≠ones n) :
    raw n w x y false v=raw n w x y true v := by
  obtain ⟨k,r,t⟩ := missing n I l ne
  exact invisible _ _ _ _ _ _ _ _ r t

def report (s : Bool) : Cube.Reading F := fun v => (raw n w x y s v : F)
def difference : Cube.Reading F := fun v => report n w x y false v-report n w x y true v

theorem only (diff : (count n w x y false:F)≠(count n w x y true:F)) :
    Cube.support (2^n) (difference n w x y)={ones n} := by
  ext v
  rw [Cube.member,Finset.mem_singleton]
  constructor
  · rintro ⟨l,h⟩
    exact Classical.byContradiction fun ne => h (by rw [difference,report,report,disabled _ _ _ _ l ne,sub_self])
  rintro rfl
  exact ⟨by simp [ones],by rw [difference,report,report,full,full];exact sub_ne_zero.mpr diff⟩

theorem degree (diff : (count n w x y false:F)≠(count n w x y true:F)) (k : ℕ) :
    Cube.Low (2^n) k (difference n w x y) ↔ 2^n≤k := by
  constructor
  · intro low
    have ne : difference n w x y (ones n)≠0 := by
      rw [difference,report,report,full,full];exact sub_ne_zero.mpr diff
    have z := Cube.lower low (by simp [ones]) ne
    rw [only n w x y diff,Finset.card_singleton] at z
    have lim := Nat.lt_two_pow_self (n:=2^n-k)
    omega
  intro m
  exact Cube.increase (Cube.all _ _) (by omega)

theorem invisible_below {K : Type} [Field K] {f g : Cube.Reading K} (k : ℕ)
    (small : k<2^n) (a : Cube.Low (2^n) k f) (b : Cube.Low (2^n) k g)
    (almost : ∀ v : Cube.W, v.length=2^n → v≠ones n → f v=g v) : f (ones n)=g (ones n) := by
  by_contra bad
  have z := Cube.lower (Cube.subtract a b) (show (ones n).length=2^n by simp [ones])
      (sub_ne_zero.mpr bad)
  have sub : Cube.support (2^n) (fun v => f v-g v)⊆{ones n} := by
    intro t h
    obtain ⟨l,ne⟩ := Cube.member.mp h
    exact Finset.mem_singleton.mpr (Classical.byContradiction fun e =>
      ne (sub_eq_zero.mpr (almost _ l e)))
  have p := z.trans ((Finset.card_le_card sub).trans_eq (Finset.card_singleton _))
  have lim := Nat.lt_two_pow_self (n:=2^n-k)
  omega

def exampleGate : Net.Gate Bool := ⟨false,false,true,by decide,by decide⟩
def idle : Net.State Bool := fun _ => false
def armed : Net.State Bool := fun i => !i

theorem witness :
    let L := [exampleGate]
    Switch.twoSites (diagram n L idle armed false) (diagram n L idle armed true) ∧
    (count n L idle armed false:F)=6 ∧ (count n L idle armed true:F)=1 ∧
    ∀ k : ℕ, Cube.Low (2^n) k (difference n L idle armed) ↔ 2^n≤k := by
  let L := [exampleGate]
  have quiet : Net.run L idle=idle := by
    funext i;cases i <;> simp [L,idle,Net.run,Net.turn,exampleGate]
  have active : Net.run L armed≠armed := by
    intro e
    have h := congrFun e true
    simp [L,Net.run,Net.turn,exampleGate,armed] at h
  have left : (count n L idle armed false:F)=6 := by simpa [quiet] using value_on n L idle armed false
  have right : (count n L idle armed true:F)=1 := by simpa [active] using value_on n L idle armed true
  exact ⟨changed _ _ _ _,left,right,degree _ _ _ _ (by rw [left,right];decide +kernel)⟩

end
end KnotRoundTrip.Next.Universal.Hide
