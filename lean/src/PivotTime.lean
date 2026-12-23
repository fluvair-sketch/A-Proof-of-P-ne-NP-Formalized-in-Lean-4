import PivotRows
import CutSupport

/-! First separate the late spurious commits of the fixed author.
Sort those by their actual time field, then by the unmodified
row word. The same order works for ALL analysis horizons. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Finset
open scoped Classical
noncomputable section
variable {p r s t c : Bits} {U V S : Finset Bits} {g : Bits → ℕ}

open CoastlineQ.Quant (Packet)
open Cut (ghost)
variable {P : Packet} {F : Verdict.Rule P.D.toTM} {j k : ℕ}
def weight (P : Packet) (F : Verdict.Rule P.D.toTM) (r : Bits) :=
  if ghost P F 0 r then Coast.Native.readNatField r 2 P.w+1 else 0
def rank (p : Bits) (P : Packet) (F : Verdict.Rule P.D.toTM) (r : Bits) :=
  weight P F r*2^Shore.width p+Nat.fromBits r

theorem timed : ghost P F j r ↔ j+1<weight P F r := by
  constructor
  · rintro ⟨t,l,m,a,v,d,h,w,x,k,q⟩
    have y : ghost P F 0 r := ⟨t,by omega,m,a,v,d,h,w,x,k,q⟩
    have g := (Coast.Native.closure_decoded_original_fields _ _ _ _ _ _ d).1
    rw [weight,ite_eq_left y,←g]
    omega
  intro u
  unfold weight at u;split at u
  · next b =>
    obtain ⟨t,l,m,a,v,d,h,w,x,k,q⟩ := b
    have g := (Coast.Native.closure_decoded_original_fields _ _ _ _ _ _ d).1
    rw [←g] at u
    exact ⟨t,by omega,m,a,v,d,h,w,x,k,q⟩
  omega

theorem ordered (l : r.length=Shore.width p) (h : weight P F r<weight P F s) :
    rank p P F r<rank p P F s := by
  have v := Nat.fromBits_lt_pow_length r
  rw [l] at v
  have w := Nat.mul_le_mul_right (2^Shore.width p) (show weight P F r+1≤weight P F s from h)
  rw [Nat.add_mul,one_mul] at w
  exact lt_of_lt_of_le (Nat.add_lt_add_left v (weight P F r*2^Shore.width p))
    (w.trans (Nat.le_add_right _ _))
theorem mono (l : s.length=Shore.width p) (e : rank p P F r≤rank p P F s) :
    weight P F r≤weight P F s := le_of_not_gt (fun t => (not_lt.mpr e) (ordered l t))

theorem coding (l : Cone.subset p U) : faithful U (rank p P F) := by
  intro r a s b k
  have eq := le_antisymm (mono (l s b) k.le) (mono (l r a) k.ge)
  unfold rank at k
  rw [eq] at k
  exact Nat.fromBits_inj_of_length_eq ((l r a).trans (l s b).symm) (Nat.add_left_cancel k)

theorem late (x : First p U (rank p P F) r) (l : Cone.subset p U)
    (h : ∀ S, Cone.subset p S → ¬fits p S → ∃ s∈S, ghost P F j s) :
    ghost P F j r := by
  obtain ⟨s,t,u⟩ := h _ (fun _ m => l _ (mem_filter.mp m).1) x.fails
  exact timed.mpr (lt_of_lt_of_le (timed.mp u) (mono (l _ x.member) (mem_filter.mp t).2))

theorem syntactic (q : Coast.Native.Negative P.D P.w P.d P.cfg) (a : Cut.Author F) :
    ghost P F j r ↔ ∃ t>j, ∃ m b v,
      Coast.Native.decodeTrialBits P.w P.state r=some (.closure t m b v) ∧
      CoastlineQ.Quant.Staged.active P t m b v ∧ m.state=F.hot ∧ m.outHead=1 ∧
      Coast.Native.dangerB b (CoastlineQ.Quant.Staged.contents P m b v)=true ∧
      r∈CoastlineQ.Quant.rows P := by
  constructor
  · rintro ⟨t,l,m,b,v,d,⟨_,u,_⟩,h,i,g,_⟩
    have w : r.length=Coast.Native.trialBitLength 2 P.w := by
      by_contra e
      simp [Coast.Native.decodeTrialBits,e] at d
    exact ⟨t,l,m,b,v,d,u,h,i,g,w⟩
  rintro ⟨t,l,m,b,v,d,u,h,i,g,w⟩
  have f : (CoastlineQ.Quant.Staged.after P m v).state=P.D.toTM.qhalt := by
    unfold CoastlineQ.Quant.Staged.after CoastlineQ.NativeJoin.future Coast.Native.nextMeta
    dsimp only
    rw [h]
    exact (a.2 _ _ _).1
  refine ⟨t,l,m,b,v,d,⟨⟨r,w,d⟩,u,f⟩,h,i,g,?_⟩
  intro y;rw [y] at h i
  exact Cut.not_here q a _ h i

end
end KnotRoundTrip.Next.Shore.Pivot
