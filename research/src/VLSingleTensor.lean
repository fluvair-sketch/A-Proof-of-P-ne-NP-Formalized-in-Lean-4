import VLSingleLaw

/-!
One finite tensor for a given state count and box. The clock degree
equals the state count. Each possible operation and initialization
gets its own local test row. No shared counterexample is assumed.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open Complexity PNP PNP.TriangleSimulation BarrierRoundTrip
open Inventory (domain member Row)
open LivePairs (Query)
variable {m d L : ℕ}

abbrev Raw (m : ℕ) := (Fin m → Fin m → Fin m) × (Fin 5 → Fin m)
def tab (p : Raw m) : BinaryTable m := ⟨p.1,p.2⟩
def pin (d : ℕ) (p : Raw m) : Probe := ⟨d,m,tab p⟩

theorem tables (m : ℕ) : Fintype.card (Raw m)=m^(m^2+5) := by
  simp only [Raw,Fintype.card_prod,Fintype.card_fun,Fintype.card_fin,← pow_mul,← pow_add,pow_two]

def bad (d : ℕ) (p : Raw m) (u : Query) := ¬law (read (pin d p)) u
def loses (m d L : ℕ) := ∀ p : Raw m, ∃ u∈domain L, bad d p u
abbrev Sheet (m L : ℕ) := Raw m → Row L
def mark (m d L : ℕ) (a : Sheet m L) := ∀ p, bad d p (a p).val
def object (m d L : ℕ) := VerifierLift.tensor (mark m d L)

theorem sheets (m d L : ℕ) : (∃ a, mark m d L a) ↔ loses m d L := by
  constructor
  · rintro ⟨a,h⟩ p;exact ⟨(a p).val,(a p).property,h p⟩
  · intro h
    choose w mem ok using h
    exact ⟨fun p => ⟨w p,mem p⟩,ok⟩

theorem common_box (m d : ℕ) :
    (∀ t : BinaryTable m, fails ⟨d,m,t⟩) ↔ ∃ L, loses m d L := by
  constructor
  · intro h
    have lose (p : Raw m) : ∃ u, bad d p u := h (tab p)
    choose q hq using lose
    let size := fun p => (q p).1.length+(q p).2.length
    let L := Finset.univ.sup size
    refine ⟨L,fun p => ⟨q p,member.mpr ?_,hq p⟩⟩
    have b : size p≤L := Finset.le_sup (f:=size) (Finset.mem_univ p)
    unfold size at b
    omega
  · rintro ⟨L,h⟩ ⟨a,b⟩
    obtain ⟨u,_,y⟩ := h (a,b)
    exact ⟨u,y⟩

def amount (m d L : ℕ) := 19 + if loses m d L then 1 else 0

theorem exact_price (m d L : ℕ) :
    IsLeast {r | Width (object m d L) r} (amount m d L) ∧
    (∀ q≥7, IsLeast {r | Pay (object m d L) q r} (q*amount m d L)) ∧
    (∀ a : Sheet m L, (object m d L (.inr a)).rank=19 ∧
      object m d L (.inr a)*object m d L (.inr a)=1) ∧
    ∃ u : Joint (object m d L), u.F=0 ∧ u.Z=extra (mark m d L) ∧
      ∀ q, u.precise q ∧ u.first.price q=q*19 ∧
        u.second.price q=q*(if loses m d L then 1 else 0) ∧ u.cost q=q*amount m d L := by
  have val : optimum (mark m d L)=amount m d L := by
    simp only [optimum,flag,sheets,amount]
  have flag' : flag (mark m d L)=(if loses m d L then 1 else 0) := by
    simp only [flag,sheets]
  rw [← val,← flag']
  exact ⟨exact_CP _,fun _ h => seven _ h,candidate_full _,realize _⟩

def High (m d L : ℕ) := IsLeast {r | Pay (object m d L) 24 r} 480
def Low (m d L : ℕ) := IsLeast {r | Pay (object m d L) 24 r} 456

theorem bands (m d L : ℕ) : (High m d L ↔ loses m d L) ∧ (Low m d L ↔ ¬loses m d L) := by
  have c := (exact_price m d L).2.1 24 (by decide)
  by_cases h : loses m d L
  · rw [amount,ite_eq_left h] at c
    have lo : ¬Low m d L := fun l => (by decide : 456≠24*(19+1)) (IsLeast.unique l c)
    exact ⟨iff_of_true c h,iff_of_false lo (not_not.mpr h)⟩
  · rw [amount,ite_eq_right h] at c
    have hi : ¬High m d L := fun l => (by decide : 480≠24*(19+0)) (IsLeast.unique l c)
    exact ⟨iff_of_false hi h,iff_of_true c h⟩

theorem equivalent :
    (ArithmeticTransfer.SourceTransfer ↔ ∀ m>0, ∀ d>0, ∃ L, High m d L) ∧
    (P≠NP ↔ ∀ B, ∃ m≥B, 0<m ∧ ∃ L, High m m L) ∧
    (P=NP ↔ ∃ M D, ∀ m≥M, ∀ d≥D, ∀ L, Low m d L) := by
  have eq (i j : ℕ) : (∃ L, High i j L) ↔ ∀ t : BinaryTable i, fails ⟨j,i,t⟩ :=
    (exists_congr (fun l => (bands i j l).1)).trans (common_box i j).symm
  have h := scalar.2.2
  have a : ArithmeticTransfer.SourceTransfer ↔ ∀ m>0, ∀ d>0, ∃ L, High m d L := by
    constructor
    · exact fun s m _ d e => (eq m d).mpr fun t =>
        (some_conflict s ⟨d,m,t⟩ e).failure
    · intro all
      apply Positive.Lap.r1_strength.mpr
      exact h.mpr fun B => ⟨B+1,Nat.le_succ _,by omega,(eq _ _).mp
        (all _ (Nat.succ_pos B) _ (Nat.succ_pos B))⟩
  refine ⟨a,by simp only [eq];exact h,?_⟩
  constructor
  · intro collapse'
    obtain ⟨M,D,_,_,g⟩ := collapse collapse'
    refine ⟨M,D,fun m big d large l => (bands _ _ _).2.mpr ?_⟩
    obtain ⟨t,good⟩ := g _ big
    intro full
    obtain ⟨u,_,bad⟩ := full (t.op,t.seed)
    exact bad (everywhere.mpr (good _ large) _)
  · rintro ⟨M,D,h'⟩
    by_contra sep
    obtain ⟨m,b,_,bad⟩ := h.mp sep (max M D)
    obtain ⟨l,hi⟩ := (eq _ _).mpr bad
    exact ((bands _ _ _).2.mp (h' m ((Nat.le_max_left _ _).trans b) m
      ((Nat.le_max_right _ _).trans b) l)) ((bands _ _ _).1.mp hi)

end
end VerifierLift.Single
