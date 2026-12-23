import BMatrix

/-! Arbitrary ordered full trees on consecutive, distinct meridians.
A false flag suppresses its meridian. The free-group conclusion is
stronger than a vanishing of one matrix entry. -/
namespace KnotRoundTrip.Next.Brunnian
open Universal (Word value comm)
inductive Tree
  | leaf : Tree
  | fork : Tree → Tree → Tree

open Tree

def size : Tree → ℕ
  | .leaf => 1
  | .fork x y => size x+size y

theorem pos (t : Tree) : 0<size t := by
  induction t with
  | leaf => exact Nat.one_pos
  | fork u v a b => rw [size];omega

def work : Tree → ℕ
  | .leaf => 1
  | .fork x y => 2*(work x+work y)

abbrev Flags := ℕ → Bool
def emit (q : Flags) : Tree → ℕ → Word ℕ
  | .leaf,i => if q i then [(i,true)] else []
  | .fork u v,i => comm (emit q u i) (emit q v (i+size u))

def lit (q : Flags) (t : Tree) (i : ℕ) := ∀ j, i≤j → j<i+size t → q j=true

theorem divide (q : Flags) (u v : Tree) (i : ℕ) :
    lit q (fork u v) i ↔ lit q u i ∧ lit q v (i+size u) := by
  unfold lit;rw [size]
  constructor
  · intro h;exact ⟨fun j a b => h j a (by omega),fun j a b => h j (by omega) (by omega)⟩
  rintro ⟨p,r⟩ j a b
  by_cases z : j<i+size u
  · exact p j a z
  exact r j (by omega) (by omega)

theorem leaf_only (q : Flags) (i : ℕ) : lit q leaf i ↔ q i=true := by
  unfold lit;rw [size]
  exact ⟨fun h => h i le_rfl (by omega),fun e j a b => (show i=j by omega) ▸ e⟩

theorem bounds (q : Flags) (t : Tree) (i : ℕ) :
    (emit q t i).length≤work t ∧
    ∀ a∈emit q t i, i≤a.1 ∧ a.1<i+size t := by
  induction t generalizing i with
  | leaf =>
    rw [emit,size,work]
    split <;> simp
  | fork u v left right =>
    obtain ⟨p,h⟩ := left i
    obtain ⟨r,g⟩ := right (i+size u)
    rw [emit,size,work]
    constructor
    · simp only [Universal.comm,Universal.opposite,List.length_append,List.length_map,List.length_reverse]
      omega
    intro a m
    simp only [Universal.comm,Universal.opposite,List.mem_append,List.mem_map,List.mem_reverse,or_assoc] at m
    rcases m with a|a|⟨x,hx,rfl⟩|⟨x,hx,rfl⟩
    · have := h _ a;omega
    · have := g _ a;omega
    · have := h _ hx;unfold Universal.negate;dsimp;omega
    · have := g _ hx;unfold Universal.negate;dsimp;omega

theorem balanced (q : Flags) (u v : Tree) (i j : ℕ) :
    Universal.linking j (emit q (fork u v) i)=0 := Universal.zero _ _ _

theorem erased {G : Type} [Group G] (p : ℕ → G) (q : Flags) (t : Tree) (i j : ℕ)
    (a : i≤j) (b : j<i+size t) (off : q j=false ∨ p j=1) :
    value p (emit q t i)=1 := by
  induction t generalizing i with
  | leaf =>
    rw [size] at b
    have eq : i=j := by omega
    subst i
    rcases off with u|u
    · simp [emit,u,value]
    cases h : q j <;> simp [emit,h,value,Universal.factor,u]
  | fork u v left right =>
    rw [size] at b
    rw [emit,Universal.action]
    by_cases z : j<i+size u
    · rw [left _ a z];simp
    rw [right _ (by omega) (by omega)];simp

theorem blank (q : Flags) (t : Tree) (i : ℕ) (no : ¬lit q t i) :
    groupWord (emit q t i)=1 := by
  unfold lit at no
  push Not at no
  obtain ⟨j,a,b,x⟩ := no
  exact erased _ _ _ _ _ a b (.inl (by simpa using x))

theorem high (q : Flags) (t : Tree) (i : ℕ) (yes : lit q t i) :
    value next (emit q t i)=elem i (i+size t) 1 := by
  induction t generalizing i with
  | leaf => rw [emit,ite_eq_left ((leaf_only _ _).mp yes),size];simp [value,next,Universal.factor]
  | fork u v l r =>
    obtain ⟨p,b⟩ := (divide _ _ _ _).mp yes
    have a := pos u
    have c := pos v
    rw [emit,Universal.action,l _ p,r _ b,size,← Nat.add_assoc,
      chain (by omega) (by omega),one_mul]

def magnus (m : ℕ) (w : Word ℕ) : ℤ := value next w (basis m) 0

theorem zero (m : ℕ) (pos : 0<m) (w : Word ℕ) (e : groupWord w=1) : magnus m w=0 := by
  rw [magnus,←map,e,map_one]
  change basis m 0=0
  simp [basis,pos.ne]

theorem exact (q : Flags) (t : Tree) :
    (lit q t 0 ↔ magnus (size t) (emit q t 0)=1) ∧
    (¬lit q t 0 ↔ groupWord (emit q t 0)=1) ∧
    (magnus (size t) (emit q t 0)=0 ↔ groupWord (emit q t 0)=1) := by
  by_cases v : lit q t 0
  · have full : magnus (size t) (emit q t 0)=1 := by
      rw [magnus,high _ _ _ v,Nat.zero_add,read (pos t)]
    have ne : groupWord (emit q t 0)≠1 := by
      intro h
      have := zero _ (pos t) _ h
      omega
    simp [v,full,ne]
  have e := blank _ _ _ v
  have low := zero _ (pos t) _ e
  simp [v,low,e]

end KnotRoundTrip.Next.Brunnian
