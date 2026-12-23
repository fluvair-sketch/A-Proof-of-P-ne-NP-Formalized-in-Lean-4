import ArmTickets

/-! Sharp information thresholds. A shared reply, raw price one
and positive price one are three different requirements. The
history space can be arbitrary. Only the number of different
histories employed by the centre is charged. -/
namespace KnotRoundTrip.Next.Arms
open Complexity BarrierRoundTrip
open Stars (W)
open Thread (Built)
open Fan (Block)
open Finset
open scoped Classical
noncomputable section
variable {n : ℕ} {C : Type} {f : Block n → C} {D : C → W → Bool} {g : W → W}

def single (_ : Block n) := ()
def rank (v : Block n) : Fin (n+1) :=
  ⟨levels v,Nat.lt_succ_of_le ((card_le_univ _).trans_eq (Fintype.card_fin n))⟩

theorem card (n : ℕ) : Fintype.card (Block n)=2^n := by simp [Block]
theorem largest (n : ℕ) : accepted (@single n) (fun _ => true)=univ := by
  ext u
  simp [accepted,pool,single,below,support]

theorem exponential (b : ∀ x, Built x (g x)) (n : ℕ) :
    let f := @single n
    let t : Block n := fun _ => true
    cost g f (optimum f) t+1=2^(n+1) ∧
      ∀ D, safe g f D → 2^(n+1)≤cost g f D t+1 := by
  have h := (formula b (@single n) (fun _ => true)).2
  rw [largest,card_univ,card,←pow_succ'] at h
  refine ⟨h,fun F s => ?_⟩
  have l := (minimum b s (fun _ => true)).2
  rw [largest,card_univ,card,←pow_succ'] at l
  exact l

theorem unique_name (b : ∀ x, Built x (g x)) (s : safe g f D)
    (e : ∀ v, raw g f D v=1) : Function.Injective f := by
  intro u v eq
  have q := (minimum b s v).1
  rw [e] at q
  have one : (pool f v).card≤1 := by omega
  exact card_le_one.mp one u (show u∈pool f v from mem_filter.mpr ⟨mem_univ _,eq⟩)
    v (mem_filter.mpr ⟨mem_univ v,rfl⟩)

theorem distinguish (b : ∀ x, Built x (g x)) (s : safe g f D)
    (e : ∀ v, cost g f D v=1) {u v} (h : below u v) (eq : f u=f v) : u=v := by
  have q := (minimum b s v).2
  rw [e] at q
  have one : (accepted f v).card≤1 := by omega
  exact card_le_one.mp one u
    (show u∈accepted f v from mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,eq⟩,h⟩)
    v (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ v,rfl⟩,Finset.Subset.refl _⟩)

theorem exact_positive (b : ∀ x, Built x (g x)) :
    (∃ F, safe g f F ∧ ∀ v, cost g f F v=1) ↔
    ∀ u v, below u v → f u=f v → u=v := by
  constructor
  · rintro ⟨D,s,e⟩ u v
    exact distinguish b s e
  intro free
  refine ⟨optimum f,honest b f,fun v => ?_⟩
  have set : accepted f v={v} := by
    ext a
    rw [accepted,mem_filter,pool,mem_filter,and_iff_right (mem_univ _),mem_singleton]
    exact ⟨fun h => free _ _ h.2 h.1,fun e => by subst a;exact ⟨rfl,Finset.Subset.refl _⟩⟩
  have t := (formula b f v).2
  rw [set,card_singleton] at t;omega

theorem thresholds (b : ∀ x, Built x (g x)) [Fintype C] (s : safe g f D) :
    ((∀ v, raw g f D v=1) → 2^n≤Fintype.card C) ∧
    ((∀ v, cost g f D v=1) → n+1≤Fintype.card C) := by
  refine ⟨fun e => (card n).symm.le.trans (Fintype.card_le_of_injective _ (unique_name b s e)),?_⟩
  intro e
  have inj : Function.Injective (f ∘ line n) := by
    intro i j eq
    apply along n
    rcases le_total i j with l|l
    · exact distinguish b s e (chain.mpr l) eq
    exact (distinguish b s e (chain.mpr l) eq.symm).symm
  exact (Fintype.card_fin _).symm.le.trans (Fintype.card_le_of_injective _ inj)

theorem reached (b : ∀ x, Built x (g x)) (n : ℕ) :
    (∃ F, safe g (@id (Block n)) F ∧ ∀ v, raw g id F v=1) ∧
    (∃ F, safe g (@rank n) F ∧ ∀ v, cost g rank F v=1) := by
  refine ⟨⟨optimum id,honest b id,fun v => ?_⟩,(exact_positive b).mpr ?_⟩
  · have p : pool id v={v} := by ext;simp [pool]
    have a := (formula b id v).1;rw [p,card_singleton] at a;omega
  exact fun _ _ h e => same_rank h (congrArg Fin.val e)
end
end KnotRoundTrip.Next.Arms
