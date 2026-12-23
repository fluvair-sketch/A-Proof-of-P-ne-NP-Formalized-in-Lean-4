import KnotTarget
import VLInventoryValid

/-! Which parity is already known to the actual finite inventory?
A degree-one probe with m+2 states counts either letter mod m.
The doubled formula contributes an even number to the paired word. -/
namespace KnotRoundTrip.Scan
open PNP.TriangleSimulation
open Complexity
open scoped Classical
noncomputable section

variable {m k : ℕ}

abbrev Symbol (m : ℕ) := ZMod m ⊕ Bool
def step (b : Bool) (x y : Symbol m) : Symbol m :=
  match x,y with
  | .inl q,.inr c => .inl (if c=b then q+1 else q)
  | _,_ => y

def seed (m : ℕ) (b : Bool) (a : Fin 5) : Symbol m :=
  if a=0 then .inr false else if a=1 then .inr true
  else if a=4 then .inr (!b) else .inl 0

def state (m : ℕ) (b : Bool) (w : Word) (t : ℕ) (j : ℤ) : Symbol m :=
  if j≤0 then .inl ((w.take (j+t).toNat).count b : ℕ)
  else .inr (w[(j-1).toNat+t]?.getD (!b))

theorem start (m : ℕ) (b : Bool) (w : Word) :
    initial (seed m b) w=state m b w 0 := by
  funext j
  cases j with
  | negSucc i =>
    rw [state,ite_eq_left (by omega),show (Int.negSucc i+↑(0:ℕ)).toNat=0 by omega]
    simp only [List.take_zero,List.count_nil,Nat.cast_zero]
    rfl
  | ofNat i =>
    cases i with
    | zero =>
      rw [state,ite_eq_left (show Int.ofNat 0≤0 by decide)]
      change _=Sum.inl ((w.take 0).count b : ZMod m)
      rw [List.take_zero,List.count_nil,Nat.cast_zero]
      rfl
    | succ i =>
      have de : Int.ofNat (i+1) = (i:ℤ)+1 := rfl
      rw [state,ite_eq_right (by omega),show (Int.ofNat (i+1)-1).toNat+0=i by omega,
        initial,symbolAt]
      cases e : w[i]? with
      | none => rfl
      | some c => cases c <;> rfl

theorem advance (m : ℕ) (b : Bool) (w : Word) (t : ℕ) (j : ℤ) :
    step b (state m b w t j) (state m b w t (j+1))=state m b w (t+1) j := by
  rcases lt_trichotomy j 0 with lo | eq | hi
  · unfold state
    rw [ite_eq_left lo.le,ite_eq_left (show j+1≤0 by omega),
      ite_eq_left lo.le,show (j+1+(t:ℤ)).toNat=(j+↑(t+1:ℕ)).toNat by omega]
    rfl
  · subst j
    simp only [state,le_refl,ite_true,show ¬(1:ℤ)≤0 by decide,ite_false,
      zero_add,Int.toNat_natCast,sub_self,Int.toNat_zero,step]
    by_cases h : t<w.length
    · rw [List.getElem?_eq_getElem h,List.take_succ_eq_append_getElem h,
        List.count_append]
      by_cases u : w[t]=b <;> simp [u]
    · rw [List.getElem?_eq_none (by omega),List.take_of_length_le (by omega),
        List.take_of_length_le (by omega)]
      cases b <;> rfl
  · unfold state
    rw [ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega),
      show (j+1-1).toNat+t=(j-1).toNat+(t+1) by omega]
    rfl

theorem line (m : ℕ) (b : Bool) (w : Word) (t n : ℕ) (j : ℤ) :
    merge (step b) (window (n+1) (state m b w t) j)=window n (state m b w (t+1)) j := by
  funext i
  change step b (state m b w t (j+i.val)) (state m b w t (j+↑(i.val+1:ℕ)))=_
  rw [show j+↑(i.val+1:ℕ)=j+i.val+1 by omega,advance]
  rfl

theorem trace (m : ℕ) (b : Bool) (w : Word) (n s t : ℕ) (j : ℤ) :
    shrink (step b) n s (window (n+s) (state m b w t) j)=
      window n (state m b w (t+s)) j := by
  induction s generalizing t with
  | zero => rfl
  | succ s ih =>
    change shrink (step b) n s (merge (step b)
      (window (n+s+1) (state m b w t) j))=_
    rw [line,ih,show t+1+s=t+(s+1) by omega]

theorem reads (m : ℕ) (b : Bool) (w : Word) :
    apex (step b) (radius 1 w) (initial (seed m b) w) =
      (Sum.inl (w.count b : ZMod m) : Symbol m) := by
  rw [apex,start,trace]
  let r := radius 1 w
  have sz : w.length≤r := by simp [r,radius]
  change state m b w (0+2*r) (-(r:ℤ)+↑(0:ℕ))=_
  rw [state,ite_eq_left (by omega),show (-(r:ℤ)+↑(0:ℕ)+↑(0+2*r:ℕ)).toNat=r by omega,
    List.take_of_length_le sz]

theorem counts [NeZero m] (le : m+2≤k) {u v : Word}
    (eq : signature k u=signature k v) (b : Bool) :
    u.count b % m = v.count b % m := by
  let pool := (Finset.univ : Finset (Symbol m)).toList
  let flag := fun x : Symbol m => decide (x=Sum.inl (u.count b : ZMod m))
  have size : pool.length≤k := by
    simpa only [pool,Finset.length_toList,Finset.card_univ,Symbol,Fintype.card_sum,
      ZMod.card,Fintype.card_bool] using le
  have cover (a : Symbol m) : a∈pool := by simp [pool]
  have h := capture_table pool cover (step b) (seed m b) flag
    (d:=1) (by decide) (by omega : 1≤k) size
  have e := h.constant_on_types eq
  simp only [reads,flag,Sum.inl.injEq,decide_true,eq_comm (a:=true),decide_eq_true_eq] at e
  exact (ZMod.natCast_eq_natCast_iff' _ _ _).mp e.symm

theorem packet (x a : Word) (b : Bool) :
    (pair x a).count b=2*x.count b+1+a.count b := by
  induction x with
  | nil =>
    change (false::true::a).count b=_
    cases b <;> simp <;> omega
  | cons c x ih =>
    rw [pair_cons_eq,List.count_cons,List.count_cons,List.count_cons,ih]
    cases c <;> cases b <;> simp <;> omega

theorem raw_parity (le : 4≤k) {u v : LivePairs.Query} (h : LivePairs.view k u=LivePairs.view k v)
    (b : Bool) : u.2.count b%2=v.2.count b%2 := by
  have e := counts (m:=2) le (u:=pair u.1 u.2) (v:=pair v.1 v.2) h b
  rw [packet,packet] at e
  omega

theorem impossible_single (le : 4≤k) (x y l r : Word) :
    LivePairs.view k (x,l++false::r) ≠ LivePairs.view k (y,l++true::r) := by
  intro h
  have e := raw_parity le h true
  simp only [List.count_append,List.count_cons] at e
  simp at e
  omega

open VerifierLift.Inventory.Genuine

theorem genuine (le : 4≤k) (a b : Pattern m) (s : Tail m) :
    LivePairs.view k (point false a s) ≠ LivePairs.view k (point true b s) :=
  impossible_single le (word a) (word b) [] (List.ofFn s)

end
end KnotRoundTrip.Scan
