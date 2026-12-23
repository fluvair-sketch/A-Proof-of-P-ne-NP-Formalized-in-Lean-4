import ThirdMask
import ThirdPulse

/-! Exact first and second clock readings of a changed row. Every
quantity depending on the unbounded formula length is handled before
the finite check of five possible address extensions. -/
namespace Elevator.Third.Wide
open Complexity Complexity.SAT BarrierRoundTrip FixedTests SecondExchange
open Weave.OddCube (Corner origin add)
open PNP.TriangleSimulation Cone VerifierLift.Binary
open scoped Classical
noncomputable section

def front (f : CNF) (h : ℕ) := packed (Static.base (word f h))
def H (f : CNF) := 2^(Static.exponent (Screen.source true f) 2)
def lead (f : CNF) (h : ℕ) := (delimit (front f h)).length

theorem sizes (f : CNF) {h : ℕ} (le : h≤5) :
    4096≤H f ∧ lead f h+177+8*h=H f-1 := by
  have r := Static.radius Static.first (Screen.source true f) 2 [false,false] rfl none
  change (pair (packed (Static.root (Screen.source true f) 2))
    (PrefixView.rest [false,false] none)).length+2=H f at r
  rw [pair_length,PrefixView.rest_len,packed,Static.root,pair_length] at r
  have same := length f (show h≤pad f from le.trans ((by decide : 5≤13).trans (pad_room _)))
  rw [word,Tail.base,Screen.board,Static.pack,pair_length,pair_length,List.length_replicate,
    List.length_replicate] at same
  have lb : 378≤(Tail.π0 f).encode.length := by
    rw [Tail.π0,Pinned.exact3,Screen.strip,CNF.encode_append,List.length_append,front_length]
    omega
  have e : 4096≤H f := by
    have g : 128≤Static.target (Tail.π0 f).encode.length 2 := by unfold Static.target;omega
    have t : 8≤Nat.size (Static.target (Tail.π0 f).encode.length 2) :=
      Nat.lt_size.mpr (show 2^7≤Static.target (Tail.π0 f).encode.length 2 from g)
    have s := Nat.pow_le_pow_right (show 0<(2:ℕ) by decide) (show 12≤
      Nat.size (Static.target (Tail.π0 f).encode.length 2)+2+2 by omega)
    exact s
  refine ⟨e,?_⟩
  rw [lead,delimit_length,front,packed,Static.base,pair_length,word,pairFst_pair]
  simp only [List.length_nil,List.length_cons] at r ⊢
  omega

def full (f : CNF) (h : ℕ) (a : Bits) (i : Circuit.I) :=
  wire (front f h) (Static.main a i)

theorem radius_wire (f : CNF) {h : ℕ} (le : h≤5) {a : Bits} (len : a.length=2+4*h)
    (i : Circuit.I) : (full f h a i).length+2=H f+56*h := by
  have r := sizes f le
  change (delimit (front f h)++PrefixView.rest a i).length+2=_
  rw [List.length_append,PrefixView.rest_len,←lead,len]
  omega

def sampleLine (h : ℕ) (z : Corner) : Line :=
  fun j => atOffset (bands z (2+4*h) 8) (j+(177+8*(h:ℤ)))

def measure (h : ℕ) (z : Corner) := fast 9 (56*h) (sampleLine h z)

variable (f : CNF) {h : ℕ} (le : h≤5) {a : Bits} (len : a.length=2+4*h)
  (i j : Circuit.I) (s : Fin 5 → Bit)

def rowLine (f : CNF) (h : ℕ) (a : Bits) (i : Circuit.I) (s : Fin 5 → Bit) :=
  PNP.TriangleSimulation.initial s (full f h a i)
def difference (f : CNF) (h : ℕ) (a : Bits) (i j : Circuit.I) (s : Fin 5 → Bit) : Line :=
  rowLine f h a i s + rowLine f h a j s

include le len in
theorem focus (k : ℤ) : difference f h a i j s (k+H f)=
    (s 0+s 1)*sampleLine h (shiftRow i j) k := by
  have same := Nat.add_right_cancel ((radius_wire f le len i).trans (radius_wire f le len j).symm)
  obtain ⟨lb,eq⟩ := sizes f le
  rw [difference,Pi.add_apply,rowLine,rowLine,symbol_delta same,full,full,packed_rows,trim,
    ←lead,len,sampleLine]
  rw [show k+↑(H f)-1-↑(lead f h)=k+(177+8*(h:ℤ)) by omega]

include le len in
theorem support (k : ℤ) (outside : k<0 ∨ (H f:ℤ)+↑(56*h:ℕ)<k) :
    difference f h a i j s k=0 := by
  have r := radius_wire f le len i
  have same := Nat.add_right_cancel (r.trans (radius_wire f le len j).symm)
  rw [difference,Pi.add_apply,rowLine,rowLine,symbol_delta same]
  have eq : (dif (full f h a i) (full f h a j)).length=(full f h a i).length := by
    simp only [dif,List.length_zipWith,same,min_self]
  rcases outside with l|l
  · rw [atOffset,ite_eq_right (by rintro ⟨t,_⟩;omega),mul_zero]
  · rw [atOffset,List.getElem?_eq_none (by omega)];simp

include le len in
theorem first_clock :
    val (H f+56*h) (difference f h a i j s)=(s 0+s 1)*measure h (shiftRow i j) := by
  have l := (sizes f le).1
  rw [shifted _ (show H f=2^(Static.exponent (Screen.source true f) 2) from rfl) (by omega)
    (fun k lt => support f le len i j s k (.inl lt))]
  simp only [focus f le len i j s,measure,fast_correct 9 (56*h) _ (by omega)]
  exact times _ _ _ _

include le len in
theorem second_clock :
    val ((H f+56*h)^2) (difference f h a i j s)=0 :=
  outside _ (show H f=2^(Static.exponent (Screen.source true f) 2) from rfl) (sizes f le).1
    (by omega) (support f le len i j s)

end
end Elevator.Third.Wide
#print axioms Elevator.Third.Wide.first_clock
#print axioms Elevator.Third.Wide.second_clock
