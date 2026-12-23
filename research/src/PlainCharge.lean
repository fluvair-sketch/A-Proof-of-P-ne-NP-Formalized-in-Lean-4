import PlainResidue

/-! Compute the root term from the two straight, parallel families
of actual witness channels. A channel is counted once when it has a
witness, never once per satisfying assignment. Each corner gives the
same two counts. There is no external twist or duplicated history. -/
namespace BarrierRoundTrip.Plain
open Complexity
open Stars (W vertex edge live)
open Shores (span)
open Thread (ports allowed Built)
open Weave.OddCube (Corner)
open TwistSeal (Rail)
open scoped Classical
noncomputable section

def occupied (y a : W) (i : Corner) (s : Bool) :=
  if s then (∃ w, routed y a i i w) else (∃ w, firstRoute y a i w)
def family (x y : W) (i : Corner) (s : Bool) :=
  (ports x).filter fun a => occupied y a i s

theorem size_of_ports (x : W) : (ports x).card = 2^span x := by
  have all (m : ℕ) (a : W) : a.length=m ↔
      a ∈ (Finset.univ : Finset (Fin m → Bool)).image List.ofFn := by
    rw [Finset.mem_image]
    constructor
    · rintro rfl
      exact ⟨a.get,Finset.mem_univ _,List.ofFn_get a⟩
    · rintro ⟨v,_,rfl⟩
      exact List.length_ofFn
  have e : ports x = (Finset.univ : Finset (Fin (span x) → Bool)).image List.ofFn := by
    ext a;exact allowed.trans (all _ _)
  rw [e,Finset.card_image_of_injective _ List.ofFn_injective,Finset.card_univ]
  simp

theorem both {x y h : W} (b : Built x y) (u : Shores.hole y h) (i : Corner) :
    family x y i false = ports x ∧ family x y i true = (ports x).erase h := by
  constructor
  · ext a
    rw [family,Finset.mem_filter]
    exact ⟨And.left,fun q => ⟨q,show ∃ w, firstRoute y a i w from
      ⟨_,present b.1 ((b.2.1 _).mpr (allowed.mp q)) i⟩⟩⟩
  · ext a
    rw [family,Finset.mem_filter,Finset.mem_erase]
    have right : occupied y a i true ↔ live y a := by
      simp [occupied,literal b.1,Stars.live]
    rw [right,and_comm]
    exact and_congr_left fun q => by
      have v := (b.2.1 a).mpr (allowed.mp q)
      have e : ¬live y a ↔ a=h := (and_iff_right v).symm.trans (Thread.singleton b u a)
      exact not_not.symm.trans (not_congr e)

theorem counts {x y : W} (b : Built x y) (i : Corner) :
    (family x y i false).card = 2^span x ∧
    (family x y i true).card + 1 = 2^span x ∧
    (family x y i true).card + (∑ a ∈ ports x, weight y a) =
      (family x y i false).card := by
  obtain ⟨h,u,_⟩ := Thread.unique b
  have p := allowed.mpr ((b.2.1 _).mp u.1)
  obtain ⟨left,right⟩ := both b u i
  rw [left,right,unit b,Finset.card_erase_add_one p,size_of_ports]
  exact ⟨rfl,rfl,rfl⟩

/-- The only placement convention is to insert the block at column
zero. The value of each lane is obtained from the block by summing its
occupied addresses mod 2. -/
def input (x y : W) (i : Corner) (j : ℤ) : Rail := fun s =>
  decide (j=0) && decide ((family x y i s).card % 2 = 1)

theorem computed {x y : W} (b : Built x y) (i : Corner) :
    input x y i = TwistSeal.charge := by
  obtain ⟨l,r,_⟩ := counts b i
  have even : 2^span x % 2=0 := by
    rw [span,show 2*x.length+6=2*x.length+5+1 by omega,Nat.pow_succ,Nat.mul_mod_left]
  have parity : (family x y i true).card % 2 = 1 := by omega
  funext j s
  cases s <;> simp [input,TwistSeal.charge,parity,l,even]

/-- The transport rule is explicitly a premise. Enough internal
connections to pair the two sides give one common rung per column. -/
def conservative (x y : W) (i : Corner) (n : ℕ)
    (v : FiberBalance.Rails) (r : ℤ → Bool) :=
  ∀ j : ℤ, -(n:ℤ) ≤ j → j ≤ n → ∀ s,
    ((v (j-1) s ^^ v j s) ^^ r j) = input x y i j s

theorem one_opening {x y : W} (b : Built x y) (i : Corner) (n : ℕ)
    (v : FiberBalance.Rails) (r : ℤ → Bool) (flow : conservative x y i n v r) :
    ∃! s, v n s ≠ v (-(n:ℤ)-1) s := by
  rw [conservative,computed b i] at flow
  have jump := TwistSeal.jump (n:=n) (x:=v) (r:=r) flow
  by_cases e : v n false = v (-(n:ℤ)-1) false
  · have ne : v n true ≠ v (-(n:ℤ)-1) true := by
      intro q;apply jump;rw [TwistSeal.flux,TwistSeal.flux,e,q]
    refine ⟨true,ne,fun a h => ?_⟩
    cases a
    · exact (h e).elim
    · rfl
  · have eq : v n true = v (-(n:ℤ)-1) true :=
      (by decide : ∀ a b c d : Bool, (a ^^ b) ≠ (c ^^ d) → a≠c → b=d) _ _ _ _ jump e
    refine ⟨false,e,fun a h => ?_⟩
    cases a
    · rfl
    · exact (h eq).elim

theorem no_closed_flow {x y : W} (b : Built x y) (i : Corner) (n : ℕ) :
    ¬ ∃ v r, conservative x y i n v r ∧ PlainSeal.closed n v := by
  rintro ⟨v,r,flow,same⟩
  obtain ⟨s,bad,_⟩ := one_opening b i n v r flow
  exact bad (same s)

/-- Even arbitrary payload changes cannot provide a total injective
pairing from the complete first family to the occupied second family. -/
theorem no_pairing {x y : W} (b : Built x y) (i : Corner) (R : W → W)
    (all : ∀ a ∈ family x y i false, R a ∈ family x y i true) :
    ∃ a ∈ family x y i false, ∃ d ∈ family x y i false, a≠d ∧ R a=R d := by
  by_contra! no
  have inj : Set.InjOn R ↑(family x y i false) := by
    intro a ha d hd e
    exact Classical.byContradiction fun ne => no a ha d hd ne e
  have sub : (family x y i false).image R ⊆ family x y i true := by
    intro c m
    obtain ⟨a,q,rfl⟩ := Finset.mem_image.mp m
    exact all _ q
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injOn inj] at le
  obtain ⟨l,r,_⟩ := counts b i
  omega

end
end BarrierRoundTrip.Plain
#print axioms BarrierRoundTrip.Plain.counts
#print axioms BarrierRoundTrip.Plain.computed
#print axioms BarrierRoundTrip.Plain.one_opening
#print axioms BarrierRoundTrip.Plain.no_closed_flow
#print axioms BarrierRoundTrip.Plain.no_pairing
