import HReturn

/-! Inhomogeneous transport. Arbitrary local charges and arbitrary
return rules. With one or more cells the only compatibility condition
is the total flux, even if the return rule is nonlinear. -/
namespace KnotRoundTrip.Next.Switch.Return
open TwistSeal
open scoped Classical
noncomputable section

def cell (u v d : Rail) (r : Bool) := ∀ a : Bool, ((u a ^^ v a) ^^ r)=d a
def weight (ds : List Rail) := ds.foldr (fun d x => flux d ^^ x) false
def runs (u : Rail) : List Rail → Rail → Prop
  | [],v => u=v
  | d::ds,v => ∃ t r, cell u t d r ∧ runs t ds v

def loop (T : EndMap) (ds : List Rail) := ∃ u, runs u ds (T u)
def hit : Rail := fun a => a
def inert : Rail := fun _ => false
def single (b : Bool) : Rail := fun i => i && b

theorem one (u v d : Rail) :
    (∃ r, cell u v d r) ↔ flux v=(flux u ^^ flux d) := by
  constructor
  · rintro ⟨r,h⟩
    exact (by decide : ∀ a b x y c p q : Bool,
      ((a ^^ x) ^^ c)=p → ((b ^^ y) ^^ c)=q → (x ^^ y)=((a ^^ b) ^^ (p ^^ q)))
      _ _ _ _ _ _ _ (h false) (h true)
  intro h
  refine ⟨(u false ^^ v false) ^^ d false,?_⟩
  intro i
  cases i
  · exact (by decide : ∀ x y : Bool, (x ^^ (x ^^ y))=y) _ _
  exact (by decide : ∀ a b x y p q : Bool, (x ^^ y)=((a ^^ b) ^^ (p ^^ q)) →
    ((b ^^ y) ^^ ((a ^^ x) ^^ p))=q) _ _ _ _ _ _ h

theorem step (d : Rail) (ds : List Rail) : weight (d::ds)=(flux d ^^ weight ds) := rfl
theorem spec (u v : Rail) (ds : List Rail) (ne : ds≠[]) :
    runs u ds v ↔ flux v=(flux u ^^ weight ds) := by
  induction ds generalizing u with
  | nil => contradiction
  | cons d ds ih =>
    rw [runs,step]
    by_cases h : ds=[]
    · subst ds
      simp only [runs,weight,List.foldr_nil,Bool.xor_false]
      constructor
      · rintro ⟨_,r,t,rfl⟩;exact (one _ _ _).mp ⟨r,t⟩
      intro s
      obtain ⟨r,ok⟩ := (one _ _ _).mpr s
      exact ⟨_,r,ok,rfl⟩
    constructor
    · rintro ⟨w,r,t,e⟩
      rw [(ih w h).mp e,(one _ _ _).mp ⟨r,t⟩,Bool.xor_assoc]
    intro e
    let w := single (flux u ^^ flux d)
    have t : flux w=(flux u ^^ flux d) := by simp [w,flux,single]
    obtain ⟨r,ok⟩ := (one u w d).mpr t
    exact ⟨w,r,ok,(ih w h).mpr (by rw [t,Bool.xor_assoc];exact e)⟩

theorem classify_list (T : EndMap) (ds : List Rail) (ne : ds≠[]) :
    loop T ds ↔ ∃ u, flux (T u)=(flux u ^^ weight ds) :=
  exists_congr fun u => spec _ _ _ ne

theorem criterion (T : EndMap) (ds : List Rail) (ne : ds≠[]) (h : pure T) :
    loop T ds ↔ weight ds=false := by
  rw [classify_list _ _ ne]
  constructor
  · rintro ⟨u,e⟩
    rw [h u] at e
    exact (by decide : ∀ a b : Bool,a=(a ^^ b) → b=false) _ _ e
  intro z;exact ⟨hit,by rw [h _,z,Bool.xor_false]⟩

theorem change (p : Equiv.Perm Bool) (f : Rail) (ds : List Rail) (ne : ds≠[]) :
    loop (signed p f) ds ↔ weight ds=flux f := by
  rw [classify_list _ _ ne]
  constructor
  · rintro ⟨u,e⟩
    rw [transport] at e
    exact (by decide : ∀ a b c : Bool, (a ^^ b)=(a ^^ c) → c=b) _ _ _ e
  intro z;exact ⟨hit,by rw [transport,z]⟩

theorem append (a b : List Rail) : weight (a++b)=(weight a ^^ weight b) := by
  induction a with
  | nil => simp [weight]
  | cons x a ih => rw [List.cons_append,step,step,ih,Bool.xor_assoc]

theorem same {a b : List Rail} (e : a.Perm b) : weight a=weight b := by
  induction e with
  | nil => rfl
  | cons x _ ih => rw [step,step,ih]
  | swap x y w =>
    rw [step,step,step,step]
    exact (by decide : ∀ a b c : Bool, (a ^^ (b ^^ c))=(b ^^ (a ^^ c))) _ _ _
  | trans _ _ i j => exact i.trans j

theorem ordinary (p : Equiv.Perm Bool) : pure (fun u a => u (p a)) :=
  (obstructed 1 _).mp (all_permutations _ p)
end
end KnotRoundTrip.Next.Switch.Return
