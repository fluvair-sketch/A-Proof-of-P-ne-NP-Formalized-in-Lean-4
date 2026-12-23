import CrossingReader
import CrossingTwin

/-! At the crossing, the optimal short offer comes from a surviving positive packet, never from the old owner's negative packet. A single uniform function selects a typed row on which the very same code passes on the former packet and fails on the latter. -/
namespace KnotRoundTrip.Next.Crossing
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open CoastlineQ CoastlineQ.Own
open Coast.Native (Bits)
open scoped Classical
noncomputable section
variable {p c y r x z : Bits} {i j k a n t u : ℕ} {M : TM j} {T : ℕ → ℕ}

open Elevator.Third hiding Bits
variable {F J R : Bits → Bits} {B K C : ℕ}
def contest (R : Bits → Bits) := Coast.uniformRow Shore.dom Shore.body Shore.width R
def marked (x y c d r : Bits) :=
  r.length=Shore.width x ∧ r.length=Shore.width y ∧ Shore.rawTest y c r=[true] ∧
  Shore.rawTest x c r≠[true] ∧ Shore.rawTest x d r=[true]

theorem dispute (s : contest R) (xno : x∉Shore.Q) (g : Full x z)
    (ypos : y∈Shore.Q) (len : x.length=y.length) (ok : Full y c) (l : c.length≤x.length^3) :
    marked x y c z (R (pair x c)) := by
  have bad : ¬Coast.Good Shore.body Shore.width x c :=
    fun u => xno ((Shore.original x).mpr ⟨g.1,c,l,u⟩)
  obtain ⟨m,h⟩ := (s x g.1 c).mp bad
  obtain ⟨size,test⟩ := typed_both g.1 ypos len ok.2 m
  exact ⟨m,size,test,fun r => h ((Shore.applies ..).mpr ⟨g.1,r⟩),
    ((Shore.applies ..).mp (g.2 _ m)).2⟩

def delivered (M : TM j) (F J R : Bits → Bits) (x : Bits) (t : ℕ) :=
  let q := J (state M x t)
  let y := pairFst q
  let c := pairSnd q
  cutsAt M t x y ∧ c.length=price M x t ∧ c.length≤x.length^3 ∧
    marked x y c (F x) (R (pair x c)) ∧
    (∀ i≤t, price M x i ≤ x.length^3) ∧
    (∀ i, t < i → x.length^3<price M x i ∧ price M x i≤(F x).length) ∧
    ∀ i, M.halted (run M x i) → price M x i=(F x).length

theorem diagonal (d : M.DecidesInTime Shore.Q T)
    (p : Point M F B K C x) (v : t<B) (h : turning M x.length t)
    (g : best M x t (J (state M x t))) (s : contest R) :
    delivered M F J R x t := by
  let q := J (state M x t)
  let y := pairFst q
  let c := pairSnd q
  have same : samePast M (header M) x B := p.fromStart
  obtain ⟨_,n,r,a,l⟩ := g
  have w := p.vertical.2.1.1
  have b : price M x t≤x.length^3 := by
    obtain ⟨u,p,m,z⟩ := h.1
    exact (value w M t).mpr ⟨u,p,m,fun i j => (same i (j.trans v)).symm.trans (z _ j)⟩
  have live : y∈Shore.Q := (Shore.original _).mpr ⟨a.1,c,by rw [n];exact l.trans_le b,a.2⟩
  have old : samePast M (header M) y t :=
    fun i j => (same _ (j.trans v)).trans (r _ j)
  have cf : ∀ z : Bits, header M <+: z → samePast M (header M) z B ∧
      arrival M z ((header M).length+1) B := by
    intro z hz
    have g := p.horizontal.2.2.1
    obtain ⟨m,e⟩ := p.horizontal.1
    obtain ⟨l',h'⟩ := hz
    obtain ⟨u,r⟩ := same_arrival g (common e.symm h'.symm rfl)
    exact ⟨fun i j => (same _ j).trans (u _ j),r⟩
  have hit := transfer_cut v cf h old live n p.horizontal.1 rfl p.vertical.1
  exact ⟨hit,l,l.trans_le b,dispute s p.vertical.1 w live n.symm a (l.trans_le b),
    strict d p hit⟩

end
end KnotRoundTrip.Next.Crossing
