import VLStateRename

/-!
For each exact solver, every ordered pair of different output states
gives a different conjugate. Conversely the ordered pair is recovered
from two fixed opposite queries. The data seeds must be distinct and
the binary operation cannot just apply a unary map on the left.
-/
namespace VerifierLift.Relabel
noncomputable section
open scoped Classical
open PNP.TriangleSimulation
open Single (Raw good pass)
variable {m d L : ℕ} {p : Raw m}

abbrev Law (m : ℕ) := Fin m → Fin m → Fin m
def unary (f : Fin m → Fin m) : Law m := fun a _ => f a
def pool (m : ℕ) := (Finset.univ : Finset (Law m))\Finset.univ.image unary

theorem population (m : ℕ) : (pool m).card=m^(m^2)-m^m := by
  have inj : Function.Injective (unary (m:=m)) := by
    intro f g h;funext i;exact congrFun (congrFun h i) i
  rw [pool,Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_image_of_injective _ inj,Finset.card_univ,Finset.card_univ]
  simp only [Law,Fintype.card_fun,Fintype.card_fin,← pow_mul,pow_two]

theorem only_left (f : Fin m → Fin m) (s : ℕ) (x y : Row (Fin m) (1+s))
    (a : x 0=y 0) : shrink (unary f) 1 s x 0=shrink (unary f) 1 s y 0 := by
  induction s with
  | zero => exact a
  | succ s ih =>
    rw [shrink,shrink]
    exact ih _ _ (congrArg f a)

theorem powerless (d : ℕ) (p : Raw m) (f : Fin m → Fin m) (one : p.1=unary f) :
    response d p (sample true)=response d p (sample false) := by
  have hit (r : ℕ) (x y : ℤ → Fin m) (h : x (-(r:ℤ))=y (-(r:ℤ))) :
      apex (unary f) r x=apex (unary f) r y := by
    unfold apex
    apply only_left
    simpa [PNP.TriangleSimulation.window] using h
  simp only [response,one,radius,lengths]
  apply hit
  let n := ((Complexity.pair (sample false).1 (sample false).2).length+2)^d
  have np : 0<n := by unfold n;positivity
  have neg : -(n:ℤ)<0 := by omega
  have base (x : List Bool) : initial p.2 x (-(n:ℤ))=p.2 2 := by
    generalize -(n:ℤ)=k at neg ⊢
    cases k with
    | ofNat i => change (i:ℤ)<0 at neg;omega
    | negSucc _ => rfl
  exact (base _).trans (base _).symm

def moved (h : 2≤m) (l : Labels m) (p : Raw m) := change (perm h l) p

def pairTest (m d : ℕ) :=
  (Finset.univ : Finset (Raw m)).filter (fun p =>
    ∀ b : Bool, (response d p (sample b)).val=Single.digit b)

theorem pair_answers (h : p∈pairTest m d) (b : Bool) :
    (response d p (sample b)).val=Single.digit b := (Finset.mem_filter.mp h).2 b

theorem pair_distinct (h : p∈pairTest m d) : p.2 0≠p.2 1 := by
  intro e
  have a := pair_answers h true
  rw [constant e,pair_answers h false] at a
  contradiction

theorem witnesses (h : 2≤m) (ok : p∈pairTest m d) (l : Labels m) :
    response d (moved h l p) (sample false)=l.val.1 ∧
    response d (moved h l p) (sample true)=l.val.2 := by
  have a : response d p (sample false)=fromZero h := Fin.ext (pair_answers ok false)
  have b : response d p (sample true)=fromOne h := Fin.ext (pair_answers ok true)
  rw [moved,equivariant,equivariant,a,b]
  exact sends _ _

theorem eligible (h : 2≤m) (ok : p∈pairTest m d) (l : Labels m) :
    (moved h l p).1∈pool m := by
  refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,?_⟩
  rintro z
  obtain ⟨f,_,g⟩ := Finset.mem_image.mp z
  obtain ⟨a,b⟩ := witnesses h ok l
  exact l.property (a.symm.trans ((powerless d _ f g.symm).symm.trans b))

abbrev Archive (m : ℕ) := Labels m × ↥(pool m) × (Fin m × Fin m × Fin m)
abbrev Copies (m d : ℕ) := Labels m × ↥(pairTest m d)

def record (h : 2≤m) (z : Copies m d) : Archive m :=
  let p := moved h z.1 z.2.val
  let distinct' : p.2 0≠p.2 1 := fun e =>
    pair_distinct z.2.property ((perm h z.1).injective e)
  (⟨(p.2 0,p.2 1),distinct'⟩,⟨p.1,eligible h z.2.property z.1⟩,p.2 2,p.2 3,p.2 4)

theorem record_inj (h : 2≤m) (d : ℕ) :
    Function.Injective (record (m:=m) (d:=d) h) := by
  rintro ⟨l,u⟩ ⟨r,v⟩ eq
  have a : moved h l u.val=moved h r v.val := by
    apply Prod.ext
    · exact congrArg (fun z : Archive m => z.2.1.val) eq
    · funext i
      fin_cases i
      · exact congrArg (fun z : Archive m => z.1.val.1) eq
      · exact congrArg (fun z : Archive m => z.1.val.2) eq
      · exact congrArg (fun z : Archive m => z.2.2.1) eq
      · exact congrArg (fun z : Archive m => z.2.2.2.1) eq
      · exact congrArg (fun z : Archive m => z.2.2.2.2) eq
  have w := witnesses h u.property l
  rw [a] at w
  have y := witnesses h v.property r
  have labels : l=r := Subtype.ext
    (Prod.ext (w.1.symm.trans y.1) (w.2.symm.trans y.2))
  subst r
  have p := congrArg (change (perm h l).symm) a
  rw [moved,moved,inverse,inverse] at p
  exact Prod.ext rfl (Subtype.ext p)

theorem pair_bound (h : 2≤m) (d : ℕ) :
    (pairTest m d).card ≤ (m^(m^2)-m^m)*m^3 := by
  have b := Fintype.card_le_of_injective _ (record_inj h d)
  have p : 0<Fintype.card (Labels m) := Fintype.card_pos_iff.mpr ⟨source h⟩
  unfold Copies Archive at b
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_prod (α:=Labels m)
    (β:=↥(pool m) × (Fin m × Fin m × Fin m)),Fintype.card_prod,
    Fintype.card_coe,population,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin] at b
  have eq : m*(m*m)=m^3 := by ring
  rw [eq] at b
  exact Nat.le_of_mul_le_mul_left b p

theorem bound (h : 2≤m) (big : 14≤L) (d : ℕ) :
    pass m d L ≤ (m^(m^2)-m^m)*m^3 := by
  have sub : good m d L⊆pairTest m d :=
    fun p a => Finset.mem_filter.mpr ⟨Finset.mem_univ _,colors big a⟩
  exact (Finset.card_le_card sub).trans (pair_bound h d)

theorem two_powers (h : 2≤m) (big : 14≤L) (d : ℕ) :
    pass m d L * m^2 < Single.number m := by
  have p : 0<m := by omega
  have b := bound h big d
  have a : m^(m^2)-m^m<m^(m^2) := Nat.sub_lt (by positivity) (by positivity)
  have z := Nat.mul_lt_mul_of_pos_right (b.trans_lt
    (Nat.mul_lt_mul_of_pos_right a (by positivity : 0<m^3))) (by positivity : 0<m^2)
  rw [← pow_add,← pow_add] at z
  exact z

end
end VerifierLift.Relabel
