import OwnCohort

/-! Shafts of the original two-slot checker, now compared against
a whole class of genuinely different input words. No new field is
added to the checker and no projection is identified with a global
run. -/
namespace CoastlineQ.Own.Witnesses
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Lineage AllBack Backward Contest
open scoped Classical
noncomputable section

variable {j : ℕ} (A : TM j) (x : Qualified A)
    (U : Qualified A → Prop) (S : Set Bits)

def StopReason (t h : ℕ) :=
  (∃ a n, Missing A x U S (t-h) 0 a n) ∨
    ∃ i<h, ∃ (a : Addr) (r : Row (packet A x)),
      Missing A x U S (t-i) (h-i) a (r.post a) ∧
      Kept (packet A x) S (t-(i+1)) (h-(i+1)) a r ∧
      uniformRead A x U (t-(i+1)) r ∧ Triple A x U (t-(i+1)) a r

variable {A x U S} {t b h : ℕ} {a : Addr} {z : Node (packet A x)}

theorem Route.outcome (g : Route A x U S t h a z) : StopReason A x U S t h := by
  induction g with
  | last m => exact Or.inl ⟨_,_,m⟩
  | @split t h a n r m k s u p =>
    subst n
    exact Or.inr ⟨0,Nat.succ_pos h,a,r,m,k,u,p⟩
  | @step t h a n r m k s u f ord d next ih =>
    rcases ih with ⟨v,w,i⟩|⟨i,l,v,w,m,g,obs,split⟩
    · left;rw [Nat.succ_sub_succ_eq_sub];exact ⟨v,w,i⟩
    · refine Or.inr ⟨i+1,Nat.succ_lt_succ l,v,w,?_⟩
      simp only [Nat.succ_sub_succ_eq_sub]
      exact ⟨m,g,obs,split⟩

theorem no_pair (A : TM j) (U : Qualified A → Prop) (t : ℕ) :
    ¬havePair A U t (Park.header A) (high (verdictAddr j)) ink := by
  intro found
  obtain ⟨y,_,h⟩ := actual found
  exact Truth.absent A y t h

theorem generate (norm : Reset.marked A) (fam : Family A x U)
    (pin : Output.anchored (packet A x) b) (wide : Time.ready j A≤length A x)
    (time : t<(packet A x).d) (s : support A x t b b)
    (small : h≤b) :
    ∃ D : Finset ℕ, D.card≤h ∧ Route A x (restrict A x U D) (jointly (packet A x) b)
      t h (high (verdictAddr j)) ⟨Park.header A,ink⟩ := by
  have depth := (Lineage.ticket A x wide time (joint_closed _ _) s).1
  apply develop norm fam pin (small.trans depth)
  have fit := Time.fits A x wide _ time
  refine ⟨fit,?_,shrink (joint_closed _ _) small s,
    AllBack.descend (joint_closed _ _) _ s,no_pair A U t⟩
  intro i;fin_cases i <;> exact ⟨_,rfl⟩

variable (A) (T : ℕ → ℕ) (n : ℕ)
def cohort (x : Qualified A) :=
  length A x=n ∧ ∃ y : Bits, y.length=spare A T n ∧ (family A).packet x=inputAt A T n y

def Many (c : ℕ) (x : Qualified A) (h : ℕ) :=
  ∃ (D : Finset ℕ) (V : Finset Bits),
    D.card≤h ∧ 2^(spare A T n-h)≤V.card ∧
    (∀ y∈V, y.length=spare A T n ∧
      ∃ z : Qualified A, (family A).packet z=inputAt A T n y ∧
      restrict A x (cohort A T n) D z) ∧
    Route A x (restrict A x (cohort A T n) D) (jointly (packet A x) (reach c n))
      (elapsed A T n-5) h (high (verdictAddr j)) ⟨Park.header A,ink⟩

variable {A T n} {c : ℕ}

theorem retained (fixed : Contest.Fixed j A T c) :
    ∃ N, ∀ n≥N, n/2≤spare A T n ∧ n≤reach c n ∧
      ∀ y : Bits, y.length=spare A T n →
      ∃ x : Qualified A, (family A).packet x=inputAt A T n y ∧ length A x=n ∧
        Lock A x (elapsed A T n-5) (Contest.allowance c n) ∧
        ∀ h≤reach c n, Many A T n c x h := by
  obtain ⟨F,f⟩ := AllBack.common fixed
  obtain ⟨M,pin⟩ := Output.low A fixed.positive
  obtain ⟨L,pos⟩ := DonorHead.large A
  obtain ⟨H,exp⟩ := Growth.beats (16*c) (Nat.mul_pos (by decide) fixed.positive) 1 1
  refine ⟨max (max F M) (max L (max H (Time.ready j A))),fun n big => ?_⟩
  obtain ⟨a,b⟩ := max_le_iff.mp big
  obtain ⟨i,u⟩ := max_le_iff.mp a
  obtain ⟨k,g⟩ := max_le_iff.mp b
  obtain ⟨s,v⟩ := max_le_iff.mp g
  obtain ⟨_,room,all⟩ := f n i
  have large : n≤reach c n := by
    have q := exp n s
    rw [one_mul,pow_one] at q
    exact (Nat.le_succ _).trans q
  refine ⟨room,large,fun y size => ?_⟩
  obtain ⟨x,word,len,held,support,_⟩ := all y size
  have base : Family A x (cohort A T n) :=
    ⟨⟨len,y,size,word⟩,fun _ m => m.1.trans len.symm,fun _ m => pos _ (k.trans_eq m.1.symm)⟩
  have legal := pin x (u.trans_eq len.symm)
  rw [len] at legal
  refine ⟨x,word,len,held,fun h l => ?_⟩
  obtain ⟨D,d,route⟩ := generate fixed.mask base legal (v.trans_eq len.symm) held.time.2 support l
  obtain ⟨V,q,z⟩ := ContextCount.count A T n x y size word D
  refine ⟨D,V,d,(Nat.pow_le_pow_right (by decide : 0<(2:ℕ))
    (Nat.sub_le_sub_left d (spare A T n))).trans q,?_,route⟩
  intro w m
  obtain ⟨r,eq⟩ := z w m
  obtain ⟨p,o,size,_⟩ := all w r
  exact ⟨r,p,o,⟨size,w,r,o⟩,eq p o⟩

end
end CoastlineQ.Own.Witnesses
#print axioms CoastlineQ.Own.Witnesses.Route.outcome
#print axioms CoastlineQ.Own.Witnesses.generate
#print axioms CoastlineQ.Own.Witnesses.retained
