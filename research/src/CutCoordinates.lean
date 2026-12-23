import CutTape

/-!
Every position of the fully exposed native input is either public
constant data or a single bit of the two source columns (possibly
negated). The decomposition respects the actual repeated encoding,
so two copies of a label are not two independent information units.
-/
namespace Elevator.Horizontal
open Complexity Finset
open scoped Classical
noncomputable section

abbrev Coord (n : ℕ) := Bool × Fin n
abbrev Env (n : ℕ) := Coord n → Bool
abbrev Letter (n : ℕ) := Option (Coord n) × Bool
variable {n : ℕ}

def field (x : Env n) (s : Bool) : Data n := fun i => x (s,i)
def uniform (u : Data n) : Env n := fun q => u q.2
def sameData (x : Env n) := field x false = field x true
def rawWord (h : Bits) (x : Env n) := print h (field x false) (field x true)

def read (x : Env n) (p : Letter n) : Bool :=
  match p.1 with
  | none => p.2
  | some q => if q.1 then !(x q ^^ p.2) else x q ^^ p.2

def fixed (n : ℕ) (x : Bits) : List (Letter n) := x.map (fun a => (none,a))
def column (n : ℕ) (s : Bool) : List (Letter n) :=
  List.ofFn (fun j : Fin (2*n) =>
    (some (s,⟨j.val/2,by omega⟩),decide (j.val%2=1)))
def wire (h : Bits) (n : ℕ) : List (Letter n) :=
  fixed n (delimit h++delimit [true]) ++
    (column n false).flatMap (fun a => [a,a]) ++
    (fixed n (middle n) ++ (column n true ++ fixed n (List.replicate (2*n) true)))

theorem fixed_at (x : Env n) (w : Bits) : (fixed n w).map (read x)=w := by
  simp [fixed,read,Function.comp_def]

theorem column_at (x : Env n) (s : Bool) : (column n s).map (read x)=
    if s then (pack (field x s)).map Bool.not else pack (field x s) := by
  cases s <;> simp only [column,pack,List.map_ofFn] <;> rfl

theorem double_at (x : Env n) (l : List (Letter n)) :
    (l.flatMap (fun a => [a,a])).map (read x)=doubled (l.map (read x)) := by
  simp only [doubled,List.flatMap_map,List.map_flatMap,List.map_cons,List.map_nil]

theorem digits (h : Bits) (x : Env n) : rawWord h x=(wire h n).map (read x) := by
  rw [rawWord,pieces,before,rcol,wire]
  simp only [List.map_append,fixed_at,double_at,column_at,Bool.false_eq_true,ite_false,ite_true]

def owner (h : Bits) (n j : ℕ) : Option (Coord n) :=
  (wire h n)[j]?.bind Prod.fst

theorem labels (h : Bits) (x y : Env n) (j : ℕ) :
    (rawWord h x)[j]?=(rawWord h y)[j]? ↔
      ∀ p : Coord n, owner h n j=some p → x p=y p := by
  rw [digits,digits,List.getElem?_map,List.getElem?_map,owner]
  cases (wire h n)[j]? with
  | none => simp
  | some a =>
    rcases a with ⟨_|⟨b,i⟩,r⟩
    · simp [read]
    · cases b <;> cases r <;> simp [read]

def twin (x : Env n) (p : Coord n) : Env n := fun q => if q=p then !(x q) else x q

theorem altered (h : Bits) (x : Env n) (p : Coord n) (j : ℕ) :
    (rawWord h x)[j]?≠(rawWord h (twin x p))[j]? ↔ owner h n j=some p := by
  rw [Ne,labels]
  constructor
  · intro contra
    by_contra neq
    exact contra fun q hit => by
      rw [twin,ite_eq_right (show q≠p from fun e => neq (e ▸ hit))]
  · intro e eq
    have t := eq p e
    rw [twin,ite_eq_left rfl] at t
    exact (by decide : ∀ v : Bool, v≠(!v)) _ t

theorem opposite (u : Data n) (p : Coord n) : ¬sameData (twin (uniform u) p) := by
  intro e
  have t := congrFun e p.2
  rcases p with ⟨b,i⟩
  cases b <;> cases a : u i <;> simp [field,twin,uniform,a] at t

def covers (h : Bits) (n : ℕ) (J : Finset ℕ) :=
  ∀ p : Coord n, ∃ j∈J, owner h n j=some p

def certifies (h : Bits) (u : Data n) (J : Finset ℕ) :=
  ∀ y : Env n, (∀ j∈J, (rawWord h (uniform u))[j]?=(rawWord h y)[j]?) → sameData y

theorem determines {h : Bits} {J : Finset ℕ} (ok : covers h n J) (x y : Env n)
    (seen : ∀ j∈J, (rawWord h x)[j]?=(rawWord h y)[j]?) : x=y := by
  funext p
  obtain ⟨j,mem,e⟩ := ok p
  exact (labels _ _ _ _).mp (seen _ mem) _ e

theorem dual (h : Bits) (u : Data n) (J : Finset ℕ) :
    certifies h u J ↔ covers h n J := by
  constructor
  · intro valid p
    by_contra! missed
    apply opposite u p
    exact valid _ (fun j m => Classical.byContradiction fun e => missed j m ((altered _ _ _ _).mp e))
  · intro all y seen
    rw [← determines all _ _ seen]
    rfl

theorem min_probes {h : Bits} {u : Data n} {J : Finset ℕ} (cert : certifies h u J) :
    2*n≤J.card := by
  have sub : (univ : Finset (Coord n)).image (fun p => some p) ⊆ J.image (owner h n) := by
    intro a t
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp t
    obtain ⟨j,m,e⟩ := (dual h u J).mp cert p
    exact Finset.mem_image.mpr ⟨_,m,e⟩
  have c := (Finset.card_le_card sub).trans Finset.card_image_le
  rw [Finset.card_image_of_injective _ (Option.some_injective (Coord n)),card_univ] at c
  simpa [Coord] using c

end
end Elevator.Horizontal
#print axioms Elevator.Horizontal.digits
#print axioms Elevator.Horizontal.dual
#print axioms Elevator.Horizontal.min_probes
