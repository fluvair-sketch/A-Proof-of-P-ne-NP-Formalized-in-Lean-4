import TwinDual

/-! Computable adjoints. Normalizing the public table uses no
knowledge of either maximum. It never raises the cost and works
under the same name at both endpoints. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip Finset
open Stars (W)
open Thread (Built best Public)
open Register (Gate origin)
open scoped Classical
noncomputable section
variable {g : W → W} {D F : Gate}

def upward (D : Gate) : Gate := fun m => push m (D m)
def downward (F : Gate) : Gate := fun m => pull m (F m)
def balanced (F : Gate) : Gate := upward (downward F)
def protects (D : Gate) := ∀ m a, best (centre m) a → D m a=true

theorem send_poly {m a : W → W} (p : m∈FP) (q : a∈FP) (i : Bool) :
    (fun z => send (m z) i (a z))∈FP := by
  have left := mem_FP_comp (mem_FP_comp p centre_fp) (Shores.repeated_fp false)
  have right := mem_FP_comp (mem_FP_comp p (quick false)) (Shores.repeated_fp false)
  exact (Board.eq_fp q left).ite_mem_FP right (promote_poly p q i)

theorem normal_poly {m a : W → W} (p : m∈FP) (q : a∈FP) :
    FPPred (fun z => Sign.normal (centre (m z)) (a z)) := by
  have test := (Sign.public_cut Register.quick).comp (mem_FP_pair (mem_FP_comp p centre_fp) q)
  exact test.of_iff fun z => by simp [Sign.lift,Sign.cut,Register.deny]

theorem public_down (p : Public F) : Public (downward F) := by
  have test (i) := p.comp (mem_FP_pair pairFst_mem_FP (send_poly pairFst_mem_FP pairSnd_mem_FP i))
  exact ((normal_poly pairFst_mem_FP pairSnd_mem_FP).and ((test false).and (test true))).of_iff
    fun z => by simp [downward,pull]

theorem public_up (p : Public D) : Public (upward D) := by
  have x := mem_FP_comp pairFst_mem_FP centre_fp
  have a := ticket_poly pairFst_mem_FP pairSnd_mem_FP
  have z := mem_FP_comp x (Shores.repeated_fp false)
  have new := mem_FP_comp (mem_FP_comp pairFst_mem_FP (quick false)) (Shores.repeated_fp false)
  have root := (Board.eq_fp pairSnd_mem_FP new).and (p.comp (mem_FP_pair pairFst_mem_FP z))
  have tag := (Board.eq_fp a z).not.and ((normal_poly pairFst_mem_FP a).and
    (p.comp (mem_FP_pair pairFst_mem_FP a)))
  have entry (i) := tag.and (Board.eq_fp (promote_poly pairFst_mem_FP a i) pairSnd_mem_FP)
  refine (root.or ((entry false).or (entry true))).of_iff fun t => ?_
  simp only [upward,push,joint,copy,domain,origin,decide_eq_true_iff,
    Function.comp_apply,pairFst_pair,pairSnd_pair,ne_eq]

theorem public_balanced (p : Public F) : Public (balanced F) := public_up (public_down p)

theorem safe_pull (b : ∀ x, Built x (g x)) :
    Center.safe g paths F ↔ protects (downward F) := by
  rw [Center.replies b]
  constructor
  · intro f m a h
    exact decide_eq_true ⟨Sign.normalized h,fun i =>
      f _ _ ⟨_,arm _ i,reaches h i⟩⟩
  rintro f m x ⟨w,q,h⟩
  obtain ⟨i,rfl⟩ : ∃ i,w=text m i := by
    rcases alternatives.mp q with e|e
    · exact ⟨false,e⟩
    exact ⟨true,e⟩
  obtain ⟨a,v,rfl⟩ := (owner m i x).mp h
  exact (of_decide_eq_true (f _ _ v)).2 i

theorem safe_up (b : ∀ x, Built x (g x)) (h : protects D) :
    Center.safe g paths (upward D) := by
  apply (Center.replies b).mpr
  rintro m a ⟨w,q,t⟩
  obtain ⟨i,rfl⟩ : ∃ i,w=text m i := by
    rcases alternatives.mp q with l|r
    · exact ⟨false,l⟩
    exact ⟨true,r⟩
  obtain ⟨v,r,u⟩ := (owner m i a).mp t
  exact (image _ _ _).mpr ⟨v,Sign.normalized r,h _ _ r,i,u⟩

theorem safe_balanced (b : ∀ x, Built x (g x)) (s : Center.safe g paths F) :
    Center.safe g paths (balanced F) := safe_up b ((safe_pull b).mp s)

theorem retract (F : Gate) :
    balanced (balanced F)=balanced F ∧ ∀ m, sub (balanced F m) (F m) := by
  exact ⟨funext fun m => (maximal m (F m)).2.1,fun m => (maximal m (F m)).1⟩

theorem mono (b : ∀ x, Built x (g x)) (s : Center.safe g paths F) (m : W) (i : Bool) :
    let x := text m i
    Center.cost g (balanced F) m x≤Center.cost g F m x ∧
    Center.observed g (balanced F) m x≤Center.observed g F m x := by
  let x := text m i
  have p := (retract F).2 m
  have q := Center.charge b s (arm m i)
  have r := Center.charge b (safe_balanced b s) (arm m i)
  have sub1 : Thread.marks x (balanced F m)⊆Thread.marks x (F m) := by
    intro a h
    obtain ⟨l,u⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨l,p a u⟩
  have sub2 : Reverse.firstSet (Center.atCenter (balanced F) m) x⊆
      Reverse.firstSet (Center.atCenter F m) x := by
    intro a h
    obtain ⟨l,u⟩ := Reverse.first_mem.mp h
    exact Reverse.first_mem.mpr ⟨p a l,u⟩
  have a := card_le_card sub1
  have c := card_le_card sub2
  unfold x at a c
  dsimp only;omega

end
end KnotRoundTrip.Next.Twin
