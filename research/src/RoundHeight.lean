import RoundPolicy

/-! The opponent is chosen before all budgets and deciders.
Every high budget below is still a fixed polynomial. The programs
solving the corresponding languages can differ with that budget. -/
namespace KnotRoundTrip.Next.Shore.Strategy
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety
open Coast (Good Miss)
open Stretch (series admitted)
open scoped Classical
noncomputable section
variable {R : Bits → Bits} {p c : Bits} {k a b n j pad : ℕ} {D : TM k}

variable {T : ℕ → ℕ}

theorem late (d : D.DecidesInTime (series b) T) (u : BigO T (·^a))
    (k : 3≤b) : ∃ l, ∀ pad≥l, real D pad ∧ page D pad∉series b := by
  obtain ⟨_,l,v⟩ := native_ownMutableCompiler_certificate D T d u
  refine ⟨l,fun pad h => ?_⟩
  have r := v pad h
  have bad : page D pad∉series b :=
    actualCompact_no_own_acceptance_of_quadratic D 2 pad (Polynomial.X^b) (by decide) r
  have e : page D pad∉Q := by
    intro f
    obtain ⟨p,c,t,g⟩ := (original _).mp f
    have l : 0<(page D pad).length := by rw [page,selfPacket,pair_length];omega
    exact bad ((admitted _ _).mpr ⟨p,c,t.trans (Nat.pow_le_pow_right l k),g⟩)
  obtain ⟨t,z,q,g,w,m⟩ := r
  exact ⟨⟨t,z,q,g,w,iff_of_false e (mt m.mpr bad)⟩,bad⟩

def defeats (R : Bits → Bits) (p : Bits) (b : ℕ) :=
  ∀ c : Bits, c.length≤p.length^b → rawTest p c (R (pair p c))≠[true]
def evidence (D : TM k) (b B : ℕ) (pad : ℕ) (R : Bits → Bits) :=
  let p := page D pad
  real D pad ∧ p∉series b ∧ p∈series B ∧ defeats R p b ∧
  (∃ c : Bits, c.length≤p.length^B ∧ rawTest p c (R (pair p c))=[true]) ∧
  ∃ S, Stretch.transition p B S

theorem stages (h : total R) (d : D.DecidesInTime (series b) T)
    (u : BigO T (·^a)) (p : 3≤b) :
    let B := 4*(a+1)+3
    b<B ∧ ∃ m, ∀ n≥m, ∃ pad, (page D pad).length=n ∧ evidence D b B pad R := by
  obtain ⟨l,v⟩ := late d u p
  obtain ⟨q,z⟩ := Stretch.eventual_size D l
  obtain ⟨C,m,t⟩ := Complexity.BigO.exists_nat_bound u
  obtain ⟨s,r⟩ := Stretch.margins D (a+1) C
  let cut := max (max q 1024) (max s m)
  let B := 4*(a+1)+3
  have all (n : ℕ) (k : cut≤n) :
      ∃ pad, (page D pad).length=n ∧ evidence D b B pad R := by
    unfold cut at k
    obtain ⟨pad,e,j⟩ := r n (by omega)
    subst n
    obtain ⟨real,no⟩ := v pad (z pad (by omega))
    have base : page D pad∈dom := uniformCompactDomain_own _ _
    have pos : 0<(page D pad).length := by omega
    obtain ⟨e,g,i,u,w,_,false_bit⟩ := d (page D pad)
    have bound := i.trans ((t (page D pad).length (by omega)).trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right pos (Nat.le_succ _))))
    have yes : page D pad∈series B := (Stretch.reverse_at (by omega) j bound u w).mpr
      (fun h => Γ.noConfusion ((false_bit no).symm.trans h))
    obtain ⟨S,p,t,_⟩ := genuine real (by omega)
    exact ⟨pad,rfl,real,no,yes,fun c t z => no ((succeeds h base b).mp ⟨c,t,z⟩),
      (succeeds h base B).mpr yes,S,Stretch.finite_cost p t yes⟩
  refine ⟨?_,cut,all⟩
  obtain ⟨pad,e,_,_,_,l,⟨c,k,g⟩,_⟩ := all cut le_rfl
  have pos : 0<(page D pad).length := by rw [e];unfold cut;omega
  exact lt_of_not_ge (fun r => l c (k.trans (Nat.pow_le_pow_right pos r)) g)

theorem one_against_all (h : P = NP) :
    ∃ R∈FP, total R ∧
    ∀ b≥3, ∃ (k a : ℕ) (D : TM k) (T : ℕ → ℕ),
      D.DecidesInTime (series b) T ∧ BigO T (·^a) ∧
      b<4*(a+1)+3 ∧ ∃ m, ∀ n≥m, ∃ pad, (page D pad).length=n ∧
        evidence D b (4*(a+1)+3) pad R := by
  obtain ⟨R,f,t⟩ := equivalent.mpr h
  refine ⟨R,f,t,fun b g => ?_⟩
  obtain ⟨a,k,D,T,d,u⟩ := Set.mem_iUnion.mp
    (show series b∈P from compact_SigmaP_two_in_P_under_collapse h (Stretch.in_level b))
  exact ⟨k,a,D,T,d,u,stages t d u g⟩

end
end KnotRoundTrip.Next.Shore.Strategy
