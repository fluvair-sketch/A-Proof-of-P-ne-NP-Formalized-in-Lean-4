import WFree
namespace KnotRoundTrip.Next.Volume
open Complexity Complexity.SAT BarrierRoundTrip Brunnian
open Thread (Built allowed ports)
open Weave.OddCube (Corner)
open Stars (W)
open Shores (span)
open Jones.Laurent.Union (fixed)
open scoped Classical
noncomputable section
variable {x y a : W} {d : W → Bool} {i : Corner} {s : Bool}

theorem wire (a : W) (i : Corner) (s : Bool) : (lane a i s).length=8+a.length := by
  cases s <;> simp only [lane,Plain.cable,Static.main,Static.rows,Pinned.make,
    List.length_append,PanelFormula.length_candidate,ite_true,ite_false,Bool.false_eq_true]

theorem channel (y a : W) (i : Corner) (s : Bool) (w : W) :
    source y a i s w ↔ Stars.vertex y a ∧ Cut.tag (lane a i s)=s ∧
    ThreeSAT.Witness (pairFst y) w ∧ lane a i s<+:w := by cases s <;> rfl

theorem copies (b : Built x y) (m : a∈detected x y d i s) :
    2^exponent y ≤ ((fixed x y d i s).filter fun q => q.1=a).card := by
  obtain ⟨p,w,h⟩ := Finset.mem_filter.mp m
  obtain ⟨stop,t⟩ := (meaning _ _ _ _ _ _).1.mp h
  obtain ⟨v,u,yes,r⟩ := (channel _ _ _ _ _).mp t
  have width : (lane a i s).length=8+span x := by rw [wire,allowed.mp p]
  have sub : (full y (lane a i s)).image (Prod.mk a) ⊆
      (fixed x y d i s).filter (fun q => q.1=a) := by
    intro q hit
    obtain ⟨w,e,rfl⟩ := Finset.mem_image.mp hit
    obtain ⟨_,accept,prefix'⟩ := fit.mp e
    exact Finset.mem_filter.mpr ⟨Jones.Laurent.Union.occurs.mpr ⟨p,
      (meaning _ _ _ _ _ _).1.mpr ⟨stop,(channel _ _ _ _ _).mpr ⟨v,u,accept,prefix'⟩⟩⟩,rfl⟩
  have le := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)] at le
  exact (room b width yes r).trans le

theorem volume (b : Built x y) (d : W → Bool) (i : Corner) (s : Bool) :
    count x y d i s * 2^exponent y ≤ (fixed x y d i s).card := by
  have eq : (fixed x y d i s).card=
      ∑ a ∈ detected x y d i s, ((fixed x y d i s).filter fun q => q.1=a).card :=
    Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (by
      intro q h
      rw [Finset.mem_coe,←Jones.Laurent.Union.addresses]
      exact Finset.mem_image_of_mem _ h)
  rw [eq,count,←smul_eq_mul,←Finset.sum_const]
  exact Finset.sum_le_sum fun _ m => copies b m

def scale (x y : W) := max ((span x)^2) (y.length/4)
theorem many (b : Built x y) (g : Plain.sound x y d) (i : Corner) :
    2^scale x y≤(fixed x y d i false).card ∧
      (3≤Plain.price x y d ↔ 2^scale x y≤(fixed x y d i true).card) := by
  obtain ⟨a,c⟩ := growth b
  have power : 2^scale x y ≤ (2:ℕ)^exponent y :=
    Nat.pow_le_pow_right (by decide) (max_le a (by omega))
  obtain ⟨l,r,_⟩ := entries b g i
  refine ⟨power.trans ((Nat.le_mul_of_pos_left _ (by omega :
      0<count x y d i false)).trans (volume b _ _ _)),?_⟩
  constructor
  · intro pay
    rw [Plain.amount b] at pay
    have pos : 0<count x y d i true := by omega
    exact power.trans ((Nat.le_mul_of_pos_left _ pos).trans (volume b _ _ _))
  intro p
  obtain ⟨⟨u,w⟩,m⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) p)
  exact (on_right i b g).mp ⟨u,(Jones.Laurent.Union.occurs.mp m).1,w,(Jones.Laurent.Union.occurs.mp m).2⟩

end
end KnotRoundTrip.Next.Volume
