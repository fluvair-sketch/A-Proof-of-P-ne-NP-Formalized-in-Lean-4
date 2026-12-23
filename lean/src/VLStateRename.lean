import VLRawEndpoint

/-!
Conjugating one operation and all five initial states by the same
permutation conjugates the single answer. A positive and a negative
query on the same legal formula rule out equal data seeds at every
alphabet size and every degree.
-/
namespace VerifierLift.Relabel
noncomputable section
open scoped Classical
open Complexity PNP.TriangleSimulation
open Single (Raw pin read good)
open LivePairs (Query yes)
open Inventory (domain member)
variable {m d L : ℕ} {p : Raw m}

def change (e : Equiv.Perm (Fin m)) (p : Raw m) : Raw m :=
  (fun a b => e (p.1 (e.symm a) (e.symm b)),fun i => e (p.2 i))

theorem inverse (e : Equiv.Perm (Fin m)) (p : Raw m) : change e.symm (change e p)=p := by
  ext <;> simp [change]

def response (d : ℕ) (p : Raw m) (u : Query) :=
  let z := pair u.1 u.2
  apex p.1 (radius d z) (initial p.2 z)

theorem equivariant (e : Equiv.Perm (Fin m)) (d : ℕ) (p : Raw m) (u : Query) :
    response d (change e p) u=e (response d p u) := by
  have h (a b : Fin m) : (change e p).1 (e a) (e b)=e (p.1 a b) := by simp [change]
  exact apex_map _ _ _ h (radius d (pair u.1 u.2)) (initial p.2 (pair u.1 u.2))

def sample (b : Bool) := Inventory.Genuine.point (m:=0) b (fun _ => 0) (fun _ => false)

theorem points (b : Bool) (big : 14≤L) : sample b∈domain L := by
  simp only [sample,Inventory.Genuine.point,member,Inventory.Genuine.size,
    Inventory.Genuine.prefix_length]
  exact ⟨big,big⟩

theorem names (b : Bool) : yes (sample b) ↔ b=true := by
  cases b
  · exact iff_of_false (Inventory.Genuine.false_answer _ _) (by decide)
  · exact iff_of_true (Inventory.Genuine.true_answer _ _) rfl

theorem lengths : (pair (sample true).1 (sample true).2).length=
    (pair (sample false).1 (sample false).2).length := by
  simp only [pair_length,sample,Inventory.Genuine.point,Inventory.Genuine.size,
    Inventory.Genuine.prefix_length]

theorem indistinct (same : p.2 0=p.2 1) {x y : List Bool} (size : x.length=y.length) :
    initial p.2 x=initial p.2 y := by
  funext i
  rcases i with (_|j)|_
  · rfl
  · by_cases z : j<x.length
    · have b : j<y.length := z.trans_eq size
      cases u : x[j] <;> cases v : y[j] <;>
        simp [initial,symbolAt,List.getElem?_eq_getElem z,List.getElem?_eq_getElem b,u,v,same]
    · simp [initial,symbolAt,List.getElem?_eq_none (show x.length≤j by omega),
        List.getElem?_eq_none (show y.length≤j by omega)]
  · rfl

theorem constant (same : p.2 0=p.2 1) (d : ℕ) :
    response d p (sample true)=response d p (sample false) := by
  simp only [response,radius,lengths,indistinct same lengths]

theorem colors (big : 14≤L) (ok : p∈good m d L) (b : Bool) :
    (response d p (sample b)).val=Single.digit b := by
  have e := Single.entry.mp ok _ (points b big)
  change (response d p (sample b)).val=Single.bit (sample b) at e
  simpa only [Single.bit,names,Single.digit] using e

theorem distinct (big : 14≤L) (ok : p∈good m d L) : p.2 0≠p.2 1 := by
  intro e
  have a := colors big ok true
  rw [constant e,colors big ok false] at a
  contradiction

def fromZero (h : 2≤m) : Fin m := ⟨0,by omega⟩
def fromOne (h : 2≤m) : Fin m := ⟨1,by omega⟩
abbrev Labels (m : ℕ) := {a : Fin m × Fin m // a.1≠a.2}

def source (h : 2≤m) : Labels m := ⟨(fromZero h,fromOne h),by
  intro a;have := congrArg Fin.val a;contradiction⟩

theorem permute (h : 2≤m) (l : Labels m) :
    ∃ e : Equiv.Perm (Fin m), e (fromZero h)=l.val.1 ∧ e (fromOne h)=l.val.2 := by
  let f := Equiv.swap (fromZero h) l.val.1
  let g := Equiv.swap (f (fromOne h)) l.val.2
  have zero : f (fromZero h)=l.val.1 := Equiv.swap_apply_left _ _
  have ne : l.val.1≠f (fromOne h) := by
    intro eq
    exact (source h).property (f.injective (zero.trans eq))
  exact ⟨f.trans g,by rw [Equiv.trans_apply,zero];exact Equiv.swap_apply_of_ne_of_ne ne l.property,
    Equiv.swap_apply_left _ _⟩

def perm (h : 2≤m) (l : Labels m) := Classical.choose (permute h l)
theorem sends (h : 2≤m) (l : Labels m) :
    perm h l (fromZero h)=l.val.1 ∧ perm h l (fromOne h)=l.val.2 :=
  Classical.choose_spec (permute h l)

end
end VerifierLift.Relabel
