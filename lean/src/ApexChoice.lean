import ApexControl

/-! The two private enable bits are existential. The conjunction
of both is equivalent to needing an actual SAT witness. -/
namespace KnotRoundTrip.Next.Shore.Apex.Gate
open Complexity Complexity.SAT BarrierRoundTrip
open Overall.Expand (challenge core family start inside join read_all)
open TapeCuts (skip)
open scoped Classical
noncomputable section
variable {p q s t h x y l b : Bool} {a v u : TotalAssignment} {i j : ℕ} {z w : Bits}

def marks (a : TotalAssignment) (s t h x y l : Bool) :=
  a 7=s ∧ a 8=t ∧ a 3=h ∧ a 0=x ∧ a 1=y ∧ a 4=l
def observes (p q : Bool) (z : Bits) (s t h x y l : Bool) :=
  ∃ u, CNF.evalTotal u (formula p q z)=true ∧ marks (inside z u) s t h x y l

def required (p q s t h x y l : Bool) (z : Bits) :=
  (h=true → x=false) ∧ (h=true → y=false) ∧
  (h=true → l=true → s≠p → s≠q → t=true → Tandem.test z)

theorem need (k : safe p q z a) (h₀ : marks a s t h x y l) : required p q s t h x y l z := by
  obtain ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩ := h₀
  obtain ⟨⟨u,v,c,d,e⟩,g⟩ := k
  refine ⟨u,v,fun i j k l b => ?_⟩
  exact (Overall.Expand.problem _).mp
    (Overall.Expand.honest g (show skip 3 a 3=true from c i j)
      (show skip 3 a 2=true from e l (d k b)))

def record (p q s t h x y l : Bool) (tail : TotalAssignment) : TotalAssignment
  | 0 => x
  | 1 => y
  | 2 => decide (s≠p ∧ t=true)
  | 3 => h
  | 4 => l
  | 5 => decide (s≠p ∧ s≠q ∧ t=true)
  | 6 => h && l
  | 7 => s
  | 8 => t
  | k+9 => tail (k+6)

theorem tail (p q s t h x y l : Bool) (u : TotalAssignment) (i : ℕ) (g : 6≤ i) :
    skip 3 (record p q s t h x y l u) i=u i := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le' g
  rfl

theorem labels (p q s t h x y l : Bool) (u : TotalAssignment) :
    marks (record p q s t h x y l u) s t h x y l := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
theorem ok (e : required p q s t h x y l z) (u : TotalAssignment) :
    enabled p q (record p q s t h x y l u) := by
  refine ⟨e.1,e.2.1,?_,?_,?_⟩
  · exact fun a b => (Bool.and_eq_true _ _).mpr ⟨a,b⟩
  · exact fun a b => decide_eq_true ⟨a,b⟩
  intro a b
  have t₀ : s≠p ∧ t=true := of_decide_eq_true b
  exact decide_eq_true ⟨t₀.1,a,t₀.2⟩

theorem choose (e : required p q s t h x y l z) :
    ∃ a, safe p q z a ∧ marks a s t h x y l := by
  let r := record p q s t h x y l
  have three := Overall.Expand.typed z
  by_cases k : h=true ∧ l=true
  · by_cases d : s≠p ∧ s≠q ∧ t=true
    · obtain ⟨a,v,w,j⟩ := Overall.Expand.yes ((Overall.Expand.problem z).mpr
        (e.2.2 k.1 k.2 d.1 d.2.1 d.2.2))
      refine ⟨r a,⟨ok e a,?_⟩,labels _ _ _ _ _ _ _ _ _⟩
      exact Overall.Expand.control (a:=a) (b:=skip 3 (r a)) z (fun u => (Bool.false_ne_true (u.symm.trans w)).elim)
        (fun u => (Bool.false_ne_true (u.symm.trans j)).elim)
        (fun i l₀ => (tail p q s t h x y l a i l₀).symm) v
    let a : TotalAssignment := fun _ => true
    refine ⟨r a,⟨ok e a,?_⟩,labels _ _ _ _ _ _ _ _ _⟩
    apply Overall.Expand.one_tail three (le_max_left _ _) (show skip 3 (r a) 2=false from decide_eq_false d)
    exact fun i u => tail _ _ _ _ _ _ _ _ a i ((le_max_left _ _).trans u)
  let a : TotalAssignment := fun _ => false
  refine ⟨r a,⟨ok e a,?_⟩,labels _ _ _ _ _ _ _ _ _⟩
  have g : (h && l)=false := Bool.eq_false_iff.mpr (fun x => k ((Bool.and_eq_true _ _).mp x))
  apply Overall.Expand.zero_tail three (le_max_left _ _) (show skip 3 (r a) 3=false from g)
  exact fun i u => tail _ _ _ _ _ _ _ _ a i ((le_max_left _ _).trans u)

theorem factor :
    observes p q z s t h x y l ↔ Overall.clean z ∧ required p q s t h x y l z := by
  constructor
  · rintro ⟨u,k,r⟩
    obtain ⟨b,a⟩ := (reads _ _ _ _).mp k
    exact ⟨Overall.possible b,need a r⟩
  rintro ⟨u,e⟩
  obtain ⟨v,g,k⟩ := choose e
  exact ⟨_,combine (Overall.highest u) g,by rw [read_all];exact k⟩

end
end KnotRoundTrip.Next.Shore.Apex.Gate
