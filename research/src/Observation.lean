import Book
import Windows

/-!
# A public report on a page

Finite tags distinguish port/gap, guard/candidate/final and the two
track fields. The address carries the candidate word, not a truth bit.
A full level of the source, of the address payload and of the serialized
page are included. The bounded neighborhood checks are added separately.
-/
namespace Observation
open LivePairs FixedTests Book Shutters Shutters.Node PNP Complexity
open PNP.PrefixLanguage (Word)
open PNP.TriangleSimulation (signature)
open scoped Classical
noncomputable section

def fields : Node → Bool × Bool × Bool × Bool
  | start u => (false,false,false,u)
  | stop u => (false,true,false,u)
  | port _ a u => (true,false,a,u)
  | gap _ a u => (true,true,a,u)

def offset : Node → ℕ
  | start _ | stop _ => 0
  | port i _ _ | gap i _ _ => i

abbrev Tag := (Bool × Bool × Bool × Bool) × Bool × Bool

def tag (p : Page) : Tag :=
  (fields p.node,decide (offset p.node < cap p.q),decide (offset p.node = width p.q))

def address (p : Page) := word p.q (offset p.node)

def payload (p : Page) := pair (packed p.q) (address p)

def bits (s : Tag) := [s.1.1,s.1.2.1,s.1.2.2.1,s.1.2.2.2,s.2.1,s.2.2]

def wire (p : Page) := pair (bits (tag p)) (payload p)

abbrev Label := Tag × List ℕ × List ℕ × List ℕ

def base (k : ℕ) (p : Page) : Label :=
  (tag p,view k p.q,signature k (payload p),signature k (wire p))

def panel (k : ℕ) := Windows.name machine (base k) k

/-- A vacant guard at the opening has a fixed layout on every instance. -/
theorem first (q : Query) (u : Bool) : tag (startAt q u) =
    ((false,false,false,u),true,false) ∧ address (startAt q u) = [] := by
  have h : 0 < cap q := Nat.succ_pos _
  have g : 0 ≠ width q := by unfold width;omega
  simp [tag,startAt,address,word,fields,offset,h,g]

/-- For any fixed k the two opening reports together require only a
single fixed, possibly larger, level of the original public input. -/
theorem start_level (k : ℕ) : ∃ m, ∀ q r : Query, view m q = view m r →
    ∀ b, base k (startAt q b) = base k (startAt r b) := by
  let app : Word → Word := fun w => pair w []
  have fa : app ∈ FP := mem_FP_pair id_mem_FP (constFn_mem_FP _)
  obtain ⟨j,hj⟩ := modulus fa k
  let emit (u : Bool) (w : Word) := pair (bits ((false,false,false,u),true,false)) (app w)
  have fe (u) : emit u ∈ FP := mem_FP_pair (constFn_mem_FP _) fa
  obtain ⟨l,hl⟩ := modulus (fe false) k
  obtain ⟨t,ht⟩ := modulus (fe true) k
  let m := max (max k j) (max l t)
  refine ⟨m,fun q r eq b => ?_⟩
  have a := (first q b).1.trans (first r b).1.symm
  have pay (x : Query) : payload (startAt x b) = app (packed x) := by
    rw [payload,(first _ _).2];rfl
  have out (x : Query) : wire (startAt x b) = emit b (packed x) := by
    rw [wire,pay,(first _ _).1]
  refine Prod.ext a (Prod.ext (lower (show k ≤ m by unfold m;omega) eq) (Prod.ext ?_ ?_))
  · change signature k (payload (startAt q b)) = signature k (payload (startAt r b))
    rw [pay,pay]
    exact hj _ _ (lower (show j ≤ m by unfold m;omega) eq)
  · change signature k (wire (startAt q b)) = signature k (wire (startAt r b))
    rw [out,out]
    cases b
    · exact hl _ _ (lower (show l ≤ m by unfold m;omega) eq)
    · exact ht _ _ (lower (show t ≤ m by unfold m;omega) eq)

/-- The finite tags and payload do not identify different physical pages. -/
theorem faithful {p r : Page} (eq : tag p = tag r) (src : p.q = r.q)
    (w : address p = address r) : p = r := by
  have pos (x : Page) : offset x.node ≤ width x.q := by
    rcases x with ⟨q,n,g⟩
    cases n <;> simp [Good,offset] at g ⊢ <;> omega
  have l : offset p.node ≤ width p.q := pos p
  have h := pos r
  have flags := congrArg Prod.snd eq
  change (decide (offset p.node < cap p.q),decide (offset p.node = width p.q)) =
    (decide (offset r.node < cap r.q),decide (offset r.node = width r.q)) at flags
  unfold address at w
  rw [src] at flags l w
  have guards := decide_eq_decide.mp (congrArg Prod.fst flags)
  have final := decide_eq_decide.mp (congrArg Prod.snd flags)
  have index : offset p.node = offset r.node := by
    by_cases g : offset p.node < cap r.q
    · rw [word,word,ite_eq_left g,ite_eq_left (guards.mp g)] at w
      simpa using congrArg List.length w
    · by_cases z : offset p.node = width r.q
      · exact z.trans (final.mp z).symm
      have ng : ¬ offset r.node < cap r.q := mt guards.mpr g
      have u : offset p.node < width r.q := lt_of_le_of_ne l z
      have v : offset r.node < width r.q := lt_of_le_of_ne h (mt final.mpr z)
      rw [word,word,ite_eq_right g,ite_eq_right ng,ite_eq_left u,ite_eq_left v] at w
      have j := lift (le_of_not_gt g) u
      have k := lift (le_of_not_gt ng) v
      have ne1 := (tape r.q).index_lt j k
      have ne2 := (tape r.q).index_lt k j
      rw [w] at ne1 ne2
      have ir := prior.irr ((tape r.q).word (offset r.node-cap r.q))
      have a := mt ne1.mpr ir
      have b := mt ne2.mpr ir
      omega
  have fieldsEq : fields p.node = fields r.node := congrArg Prod.fst eq
  have same : p.node=r.node := by
    generalize p.node = x at fieldsEq index ⊢
    generalize r.node = y at fieldsEq index ⊢
    cases x <;> cases y <;> simp_all only [offset,fields,Prod.mk.injEq,Bool.false_eq_true,
      Bool.true_eq_false,false_and,true_and]
  cases p; cases r; simp only at src same;subst_vars;rfl
end
end Observation
