import ContactClock

/-! Spatial candidates at a checkpoint and candidates consistent with
all the actual readings and internal memories up to that checkpoint.
The new input symbol is included only when it has actually been read.
The statement applies to arbitrary subsets of legal boards. -/
namespace KnotRoundTrip.Next.Cache
open Complexity
open scoped Classical
noncomputable section
variable {k : ℕ} (M : TM k)
variable {x y : W} {i j t : ℕ} {c u : State M}

def current (x : W) (i : ℕ) : Set W := {y | x.length=y.length ∧
    memory M (loading M x i)=memory M (loading M y i)}
def histories (x : W) (i : ℕ) : Set W :=
  {y | x.length=y.length ∧ ahead M x y i}
def candidates (S : Set W) (x : W) (i : ℕ) : Set W := S ∩ (current M x i ∩ histories M x i)

theorem equal_bit : Function.Injective Γ.ofBool := by
  intro a b
  cases a <;> cases b <;> simp [Γ.ofBool]

theorem exposed (p : i≤x.length) (e : x.length=y.length)
    (h : memory M (loading M x i)=memory M (loading M y i)) :
    x.take i=y.take i := by
  refine List.ext_getElem (by simp [e]) ?_
  intro j l _
  have b : j < i := by simp at l;omega
  have a := congrArg (fun z => (z.2.2.1 (Fin.last k)).cells (j+1)) h
  change atBit M (loading M x i) j=atBit M (loading M y i) j at a
  rw [prefix_bit M b x p,prefix_bit M b y (p.trans_eq e)] at a
  simpa only [List.getElem_take] using equal_bit a

theorem exact_history (p : i≤x.length) (e : x.length=y.length)
    (h : x.take i=y.take i) : ahead M x y i := by
  intro t l c d a b
  have prev (j : ℕ) (q : j ≤ i) : x.take j=y.take j := by
    have u := congrArg (List.take j) h
    simpa only [List.take_take,Nat.min_eq_left q] using u
  cases t with
  | zero =>
    rw [TM.reachesIn_right_unique a .zero,TM.reachesIn_right_unique b .zero]
    exact ⟨rfl,fun _ => rfl⟩
  | succ j =>
    rw [TM.reachesIn_right_unique a (upto M _ (by omega)),
        TM.reachesIn_right_unique b (upto M _ (by omega))]
    constructor
    · simp only [memory,loading,atHead,prev j (by omega)]
    intro q
    change (atHead x (j+1)).read=(atHead y (j+1)).read
    rw [read_here _ (by omega),read_here _ (by omega)]
    have u := congrArg (fun v => v[j]?) h
    simp only [List.getElem?_take,ite_eq_left (show j < i by omega),
      List.getElem?_eq_getElem (show j<x.length by omega),
      List.getElem?_eq_getElem (show j<y.length by omega),Option.some_inj] at u
    rw [u]

theorem intersection (S : Set W) (p : i≤x.length) :
    candidates M S x i={y | y∈S ∧ x.length=y.length ∧ x.take i=y.take i} := by
  ext y
  constructor
  · rintro ⟨m,⟨e,h⟩,_⟩
    exact ⟨m,e,exposed M p e h⟩
  rintro ⟨m,e,h⟩
  have u := exact_history M p e h
  exact ⟨m,⟨e,(u _ le_rfl _ _ (upto M x p) (upto M y (p.trans_eq e))).1⟩,e,u⟩

theorem alone {S : Set W} (h : x∈S) : candidates M S x x.length={x} := by
  rw [intersection M S le_rfl]
  ext y
  constructor
  · rintro ⟨_,e,p⟩
    rw [List.take_length,e,List.take_length] at p
    exact p.symm
  rintro (rfl : y=x)
  exact ⟨h,rfl,rfl⟩

theorem forever (p : x.length+1≤t) (e : x.length=y.length)
    (a : (machine M).reachesIn t ((machine M).initCfg x) c)
    (b : (machine M).reachesIn t ((machine M).initCfg y) u)
    (h : memory M c=memory M u) : x=y := by
  refine List.ext_getElem e ?_
  intro j l r
  have q := congrArg (fun z => (z.2.2.1 (Fin.last k)).cells (j+1)) h
  change atBit M c j=atBit M u j at q
  rw [persistent M l (by omega) a,persistent M r (by omega) b] at q
  exact equal_bit q

theorem crosses {S : Set W} (a : x∈S) (b : y∈S) (c : Cut x y i) :
    y∈candidates M S x i ∧ x∈candidates M S y i ∧
    y∉candidates M S x (i+1) ∧ x∉candidates M S y (i+1) := by
  have k := c.lt.trans_eq c.length
  have w := live M c
  rw [intersection M S c.lt.le,intersection M S k.le]
  exact ⟨⟨b,c.length,c.before⟩,⟨a,c.length.symm,c.before.symm⟩,
    fun h => w.2.2.1 h.2.1.2,fun h => w.2.2.1 h.2.1.2.symm⟩
end
end KnotRoundTrip.Next.Cache
