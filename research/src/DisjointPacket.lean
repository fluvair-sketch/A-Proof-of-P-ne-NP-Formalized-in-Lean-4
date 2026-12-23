import DisjointRoad

/-! The large edge of each tag is on actual issued words. Its
tag is read from used positions only. In particular the lower
bound does not count copies arising from unobserved padding. -/
namespace KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
open Complexity Complexity.SAT BarrierRoundTrip
open scoped Classical
noncomputable section
variable {i j n k t : ℕ} {r h b d : Bool} {u v a : TotalAssignment} {ρ : ℕ → Bool}
  {R : Bits → Bits} {x y z : Bits}

open Fibre (Slot peak ok)
variable {a₀ a₁ : Data} {W Z : Table} {f : TotalAssignment → Bool}

theorem readback (e : 0<n) (l : i<3*n) :
    label n (Assignment.get (encode (page n) u)) i=label n u i := by
  have eq (j) (k : j<size (page n)) : Assignment.get (encode (page n) u) j=u j :=
    Assignment.ofFn_get _ k
  have a : 2*i<6*n := by omega
  have b : 2*i+1<6*n := by omega
  rw [label,label,wires,wires,eq _ (data_size e (sites l).1),eq _ (data_size e (sites l).2.1),
    eq _ (early a),eq _ (high a),eq _ (early b),eq _ (high b)]
theorem breaks (e : 0<n) (t : fixes n R) (ρ : Data) :
    ∃ u v, region n ρ u ∧ region n ρ v ∧ Chambers.near u v ∧ color n R u≠color n R v := by
  by_contra! bad
  have f : hold n ρ (color n R) := ⟨fun _ _ => stable _ _,bad⟩
  have g := path e f
  rw [reports e t,reports e t] at g
  contradiction

def ordinary (n : ℕ) (x : Bits) :=
  ∀ i<size (page n), unused n i → Assignment.get x i=sourceState n false i
theorem genuine (q : fixed n u) : ordinary n (encode (page n) u) :=
  fun i l h => (Assignment.ofFn_get _ l).trans (q _ h)
def large (n : ℕ) (R : Bits → Bits) (x y : Bits) :=
  x.length=size (page n) ∧ y.length=size (page n) ∧
  target (page n) true x ∧ target (page n) true y ∧
  distance n x y=1 ∧ 8*n+1≤distance n (R x) (R y) ∧ ordinary n x ∧ ordinary n y

theorem every (e : 0<n) (t : restorer n R) (ρ : Data) :
    ∃ x y, large n R x y ∧ tagged n ρ (Assignment.get x) ∧ tagged n ρ (Assignment.get y) := by
  obtain ⟨a,b,⟨p,v,l⟩,⟨q,u,j⟩,h,k⟩ := breaks e t.2 ρ
  refine ⟨encode (page n) a,encode (page n) b,⟨Assignment.ofFn_length _ _,Assignment.ofFn_length _ _,
    emits p,emits q,(compare _ _ _).trans (changes_one h k),?_,genuine l,genuine j⟩,
    fun i l => (readback e l).trans (v i l),fun i l => (readback e l).trans (u i l)⟩
  exact far e (exact (t.1 _ p)) (exact (t.1 _ q)) k

abbrev Pattern (n : ℕ) := Fin (3*n) → Bool
def pattern (n : ℕ) (x : Bits) : Pattern n := fun i => label n (Assignment.get x) i.val
def tag (w : Pattern n) (j : ℕ) : Bool := if h : j<3*n then w ⟨j,h⟩ else false
theorem original (e : 0<n) (t : restorer n R) :
    ∀ w : Pattern n, ∃ x y, large n R x y ∧ pattern n x=w ∧ pattern n y=w := by
  intro w
  obtain ⟨x,y,g,u,v⟩ := every e t (tag w)
  have p (i : Fin (3*n)) : tag w i.val=w i := dif_pos i.isLt
  exact ⟨x,y,g,funext (fun i => (u _ i.isLt).trans (p i)),
    funext (fun i => (v _ i.isLt).trans (p i))⟩

theorem exponential (e : 0<n) (t : restorer n R) :
    Fintype.card (Pattern n)=2^(3*n) ∧
    ∃ X Y : Pattern n → Bits,
      Function.Injective (fun z : Pattern n × Bool => if z.2 then Y z.1 else X z.1) ∧
        ∀ r, large n R (X r) (Y r) ∧ pattern n (X r)=r ∧ pattern n (Y r)=r := by
  choose X Y f using original e t
  refine ⟨by simp [Pattern],X,Y,?_,f⟩
  have ne (a) : X a≠Y a := by
    intro k
    have h := (f a).1.2.2.2.2.1
    rw [k,distance,hamming,changes] at h
    simp at h
  have q (i : Pattern n × Bool) : pattern n (if i.2 then Y i.1 else X i.1)=i.1 := by
    split
    · exact (f _).2.2
    exact (f _).2.1
  rintro ⟨i,b⟩ ⟨j,d⟩ g
  have a : i=j := (q (i,b)).symm.trans ((congrArg (pattern n) g).trans (q (j,d)))
  subst j
  cases b <;> cases d <;> first | rfl | exact (ne _ g).elim | exact (ne _ g.symm).elim

end
end KnotRoundTrip.Next.Shore.Apex.Single.Sensitivity.Paths
