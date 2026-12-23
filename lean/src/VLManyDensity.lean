import VLManyCopies

/-!
Unbounded diagonal state/degree. If P=NP, all sufficiently large
state counts have an inverse-polynomial fraction of correct tables
with a common exponent, simultaneously for all lengths. Every fixed
finite length box satisfies its own version of that conclusion.
-/
namespace VerifierLift.Single
noncomputable section
open scoped Classical
open Complexity PNP PNP.TriangleSimulation BarrierRoundTrip
open Inventory (domain member)
open LivePairs (Query yes)

def regular (e m d L : ℕ) := Fintype.card (Raw m) ≤ pass m d L * m^e
def ThinTail := ∀ e B : ℕ, ∃ m≥B, 0<m ∧ ∃ L, ¬regular e m m L

theorem population (eq : P=NP) :
    ∃ M D, 0<M ∧ 0<D ∧ ∀ m≥M, ∀ d≥D, ∀ L,
      m^(m^2-M^2)≤pass m d L ∧ regular (M^2+5) m d L := by
  obtain ⟨M,D,p,q,f⟩ := collapse eq
  obtain ⟨t,ok⟩ := f M le_rfl
  exact ⟨M,D,p,q,fun _ h d g _ => fraction h t (fun _ _ => ok d g _)⟩

theorem finite_population (L : ℕ) :
    ∃ M D, 0<M ∧ 0<D ∧ ∀ m≥M, ∀ d≥D,
      m^(m^2-M^2)≤pass m d L ∧ regular (M^2+5) m d L := by
  let n := 3*L+2
  let S : Language := {w | w.take n ∈ PrefixLanguage.language}
  have mem : S∈P := FPPred.mem_P (FPPred.of_bounded_key
    (take_mem_FP id_mem_FP (UnaryFn.const n)) (L:=n)
    (fun _ => List.length_take_le _ _) (fun w => w∈PrefixLanguage.language))
  obtain ⟨M,D,p,g,f⟩ := compile mem
  obtain ⟨t,ok⟩ := f M le_rfl
  refine ⟨M,D,p,g,fun m h d b => fraction h t ?_⟩
  intro u a
  have lim : (pair u.1 u.2).length≤n := by
    obtain ⟨r,s⟩ := member.mp a
    rw [pair_length];unfold n;omega
  have eq : pair u.1 u.2∈S ↔ yes u := by
    change (pair u.1 u.2).take n ∈ PrefixLanguage.language ↔ _
    rw [List.take_of_length_le lim]
    exact mem_pairLang_pair _ _ _
  simp only [read,ok d b,digit,decide_eq_true_eq,eq,bit]

theorem scarcity : (P≠NP ↔ ThinTail) ∧
    (P=NP ↔ ∃ e B : ℕ, ∀ m≥B, ∀ L, regular e m m L) := by
  have difficult (sep : P≠NP) (m : ℕ) (pos : 0<m) : ∃ L, pass m m L=0 := by
    have b (t : BinaryTable m) := scalar.2.1.mp sep ⟨m,m,t⟩ pos
    obtain ⟨L,a⟩ := (common_box _ _).mp b
    exact ⟨L,(empty _ _ _).mpr a⟩
  have main : P≠NP ↔ ThinTail := by
    constructor
    · intro sep e B
      obtain ⟨L,z⟩ := difficult sep (B+1) (by omega)
      exact ⟨B+1,by omega,by omega,L,by simp only [regular,z,zero_mul,tables,not_le];positivity⟩
    · intro small eq
      obtain ⟨M,D,p,g,h⟩ := population eq
      obtain ⟨m,b,_,L,n⟩ := small (M^2+5) (max M D)
      exact n (h m ((Nat.le_max_left _ _).trans b) m ((Nat.le_max_right _ _).trans b) L).2
  refine ⟨main,?_⟩
  constructor
  · intro eq
    obtain ⟨M,D,_,_,h⟩ := population eq
    exact ⟨M^2+5,max M D,fun m b L =>
      (h m ((Nat.le_max_left _ _).trans b) m ((Nat.le_max_right _ _).trans b) L).2⟩
  · rintro ⟨e,B,h⟩
    by_contra sep
    obtain ⟨m,l,_,L,p⟩ := main.mp sep e B
    exact p (h m l L)

theorem tail : ArithmeticTransfer.SourceTransfer ↔ ThinTail :=
  Positive.Lap.r1_strength.trans scarcity.1

end
end VerifierLift.Single
