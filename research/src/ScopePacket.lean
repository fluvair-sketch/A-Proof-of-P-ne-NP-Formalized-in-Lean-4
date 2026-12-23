import ScopeMeasure

/-! Explicit mixed-radix decoding of a public coordinate. The middle digit is complemented. This makes the very last probe physically contradictory without using any extra tag. -/
namespace KnotRoundTrip.Next.Scope
open Complexity Complexity.SAT
open scoped Classical
noncomputable section
open BarrierRoundTrip.Stars (W)
variable {n m i j k : ℕ} {φ ψ : CNF} {u v a : TotalAssignment} {z x : W}

abbrev Request := (ℕ × Bool) × (ℕ × Bool) × (ℕ × Bool)
def castMark (t : Mark n) : ℕ × Bool := (t.1.val,t.2)
def forget (t : Probe n) : Request := (castMark t.1,castMark t.2.1,castMark t.2.2)
def decode (r : ℕ) : ℕ × Bool := (r/2,decide (r%2=1))
def ask (n r : ℕ) : Request :=
  let a := decode (r%(2*n))
  let b := decode ((r/(2*n))%(2*n))
  (a,(b.1,!b.2),decode (r/(2*n)/(2*n)))
theorem digit_back (a : Mark n) : decode (digit a)=castMark a := by
  rcases a with ⟨i,b⟩
  cases b <;> simp [decode,digit,castMark] <;> omega
theorem fst {b : ℕ} (h : i<b) (j : ℕ) : (pack b i j)%b=i := by
  rw [pack,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt h]
theorem snd {b : ℕ} (h : i<b) (j : ℕ) : (pack b i j)/b=j := by
  rw [pack,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt h,zero_add]
theorem decoded (t : Probe n) : ask n (index t)=forget t := by
  simp only [ask,index,fst (digit_lt _),snd (digit_lt _),digit_back,forget,castMark,
    invert,Bool.not_not]

def slots (n : ℕ) := (2*n)*((2*n)*(2*n))
theorem size (n : ℕ) : Fintype.card (Probe n)=slots n := by
  simp [Probe,Mark,slots];ring
theorem allowed (t : Probe n) : index t<slots n :=
  pack_lt (digit_lt t.1) (pack_lt (digit_lt (invert t.2.1)) (digit_lt t.2.2))
def atIndex (t : Probe n) : Fin (slots n) := ⟨index t,allowed t⟩
theorem all_questions (h : i<slots n) : ∃ t : Probe n, index t=i := by
  have f : Function.Injective (atIndex (n:=n)) := by
    intro a b e
    have g : index a=index b := congrArg Fin.val e
    exact site_inj (by rw [site,site,g])
  have r := (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨f,by rw [size,Fintype.card_fin]⟩
  obtain ⟨t,e⟩ := r.2 ⟨i,h⟩
  exact ⟨t,congrArg Fin.val e⟩

def satisfied (a : TotalAssignment) (r : Request) :=
  a r.1.1=r.1.2 ∧ a r.2.1.1=r.2.1.2 ∧ a r.2.2.1=r.2.2.2
def deny (t : Request) : Clause :=
  [⟨!t.1.2,t.1.1⟩,⟨!t.2.1.2,t.2.1.1⟩,⟨!t.2.2.2,t.2.2.1⟩]
theorem denied (a : TotalAssignment) (t : Probe n) :
    Clause.evalTotal a (deny (ask n (index t)))=true ↔ ¬marked a t := by
  simp only [decoded,deny,forget,castMark,Clause.evalTotal,List.any_cons,
    List.any_nil,Lit.evalTotal,Bool.or_eq_true,beq_iff_eq,marked,observed]
  exact (by decide : ∀ x y z a b c : Bool,
    (x=(!a) ∨ y=(!b) ∨ z=(!c) ∨ false=true) ↔ ¬ (x=a ∧ y=b ∧ z=c)) _ _ _ _ _ _

end
end KnotRoundTrip.Next.Scope
