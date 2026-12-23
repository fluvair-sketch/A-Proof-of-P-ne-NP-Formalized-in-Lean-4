import StretchWall

/-! Same short machine description, same negative run, same worker
and row list. Only the budget changes. All sufficiently large short
lengths occur as actual self packets. -/
namespace KnotRoundTrip.Next.Shore.Stretch
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {n m k j b K d : ℕ}

open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc)
open Complexity.CircuitCode
open Coast.Native (Bits Negative within)
open CoastlineQ.QuantOrigin (Key)
open CoastlineQ.Quant
open Verdict (pack rule cutoff probe)
variable {D : TM k} {P : Packet} {pad L : ℕ} {i : Key P.D.toTM} {C : RawCircuit}

variable {a : ℕ} {T : ℕ → ℕ}

theorem eventual_size (D : TM k) (l : ℕ) :
    ∃ n₀, ∀ pad, n₀≤(page D pad).length → l≤pad := by
  let f := fun pad => (page D pad).length
  refine ⟨(Finset.range l).sup f + 1,fun pad d => le_of_not_gt ?_⟩
  intro h
  exact Nat.not_succ_le_self _ (d.trans (Finset.le_sup (f:=f) (Finset.mem_range.mpr h)))

def intervalClass (D : TM k) (B pad : ℕ) :=
  let p := page D pad
  real D pad ∧ p∉Q ∧ p∈series B ∧ all_fit p ∧ ∃ S, transition p B S

theorem growth (d : D.DecidesInTime Q T) (u : BigO T (·^a)) (p : 1≤a) :
    ∃ l, ∀ n≥l, ∃ pad, (page D pad).length=n ∧ intervalClass D (4*a+3) pad := by
  obtain ⟨cut,q⟩ := cofinal d u
  obtain ⟨h,g⟩ := eventual_size D cut
  obtain ⟨c,N,l⟩ := Complexity.BigO.exists_nat_bound u
  obtain ⟨m,f⟩ := margins D a c
  refine ⟨max m (max h N),fun n x => ?_⟩
  obtain ⟨pad,e,v⟩ := f n (by omega)
  subst n
  obtain ⟨r,big⟩ := q _ (g pad (by omega))
  have bad := no r
  obtain ⟨z,t,zl,w,k,_,j⟩ := d (page D pad)
  have y := reverse_at p v (zl.trans (l _ (by omega))) w k
  have yes := y.mpr (fun h => Γ.noConfusion ((j bad).symm.trans h))
  obtain ⟨S,s,e,_⟩ := genuine r big
  exact ⟨pad,rfl,r,bad,yes,arbitrary r big,S,finite_cost s e yes⟩

theorem extended (v : Q∈Complexity.P) :
    ∃ (k a : ℕ) (D : TM k) (T : ℕ → ℕ), 1≤a ∧
    D.DecidesInTime Q T ∧ BigO T (·^a) ∧
    ∃ l, ∀ n≥l, ∃ pad, (page D pad).length=n ∧ intervalClass D (4*a+3) pad := by
  obtain ⟨a,k,D,T,d,h⟩ := Set.mem_iUnion.mp v
  have p : BigO T (·^(a+1)) := by
    apply h.trans
    apply Asymptotics.IsBigO.of_bound 1
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    simp only [Real.norm_natCast,one_mul]
    exact_mod_cast (Nat.pow_le_pow_right hn (show a≤a+1 by omega))
  exact ⟨k,a+1,D,T,Nat.succ_pos _,d,p,growth d p (Nat.succ_pos _)⟩

end
end KnotRoundTrip.Next.Shore.Stretch
