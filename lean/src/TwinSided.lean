import TwinMin

/-! A uniform machine on (m,a), without any readback, can issue
two answers. A shared answer is a stronger contract. Under P=NP the
exact best price in each model is attained already at the middle. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (best Built Public)
open Stars (W)
open Register (Gate)
open Plain (price sound)
open scoped Classical
noncomputable section
variable {g : W → W}

def atSide (i : Bool) : Gate := fun m a => decide (best (text m i) a)
def record (z : W) : W := [atSide false (pairFst z) (pairSnd z),
                           atSide true (pairFst z) (pairSnd z)]

theorem exact (b : ∀ x, Built x (g x)) (m : W) (i : Bool) :
    let x := text m i
    sound x (g x) (atSide i m) ∧ price x (g x) (atSide i m)=1 ∧
    Register.exactSecond x (g x) (atSide i m) :=
  let e := Register.exhaustive (b (text m i))
  ⟨e.1,e.2.1,e.2.2.1⟩

theorem quick_side (eq : P=NP) (i : Bool) : Public (atSide i) := by
  have q : BarrierRoundTrip.Boundary.peak∈P := by
    have c : coNP=P := (NP_eq_coNP_of_P_eq_NP eq).symm.trans eq.symm
    rw [←c];exact BarrierRoundTrip.Boundary.co_complete.1
  have p : FPPred (fun z => z∈BarrierRoundTrip.Boundary.peak) := exists_decisionFn_of_mem_P q
  have fast := p.comp (mem_FP_pair (mem_FP_comp pairFst_mem_FP (quick i)) pairSnd_mem_FP)
  exact fast.of_iff fun z => by
    simp only [BarrierRoundTrip.Boundary.peak,Set.mem_ofPred_eq,atSide,pairFst_pair,
      pairSnd_pair,Function.comp_apply,decide_eq_true_eq]

theorem one_program (eq : P=NP) : record∈FP := by
  have bit (i) : (fun z => [atSide i (pairFst z) (pairSnd z)])∈FP := by
    obtain ⟨f,r,h⟩ := quick_side eq i
    exact mem_FP_of_eq r fun z => congrArg (fun x => [x]) (Bool.eq_iff_iff.mpr (h z).symm)
  exact Cobham.appendFn_mem_FP (bit false) (bit true)

theorem reads (m a : W) :
    record (pair m a)=[atSide false m a,atSide true m a] := by simp [record]

theorem shared (m a : W) :
    Center.issued paths m a=(atSide false m a || atSide true m a) := by
  apply Bool.eq_iff_iff.mpr
  rw [Center.issued,decide_eq_true_iff,Bool.or_eq_true_iff,
    atSide,atSide,decide_eq_true_iff,decide_eq_true_iff]
  constructor
  · rintro ⟨x,p,h⟩
    rcases alternatives.mp p with e|e
    · exact .inl (e ▸ h)
    exact .inr (e ▸ h)
  exact fun h => h.elim (fun a => ⟨_,arm _ false,a⟩) (fun a => ⟨_,arm _ true,a⟩)

theorem opposed {m a h : W} (yes : m∈SAT.language)
    (l : best (text m false) a) (r : best (text m true) h) :
    record (pair m a)=[true,false] ∧ record (pair m h)=[false,true] ∧
      Center.issued paths m a=true ∧ Center.issued paths m h=true := by
  have t := order yes l r
  have no₁ : ¬best (text m true) a := fun m => not_lt_of_ge (m.2 _ r.1) t.1
  have no₂ : ¬best (text m false) h := fun m => t.2.2 m.1
  rw [reads,reads,shared,shared]
  simp [atSide,l,r,no₁,no₂]

theorem under (b : ∀ x, Built x (g x)) (eq : P=NP) :
    SAT.language∈P ∧ record∈FP ∧ Public (Center.issued paths) ∧
    Center.safe g paths (Center.issued paths) ∧
    ∀ m∈SAT.language,
      (∀ i, price (text m i) (g (text m i)) (atSide i m)=1) ∧
      (∀ i, Center.cost g (Center.issued paths) m (text m i)=3) ∧
      Center.observed g (Center.issued paths) m (text m false)=1 ∧
      Center.observed g (Center.issued paths) m (text m true)=3 :=
  ⟨question.1.mp eq,one_program eq,Center.uniform (P_subset_NP path_fp) eq,
    Center.honest b paths,fun m yes => ⟨fun i => (exact b m i).2.1,optimal b yes⟩⟩
end
end KnotRoundTrip.Next.Twin
