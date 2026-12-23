import OracleBoard

/-! Finite prescriptions and an arbitrary infinite side interface
are preserved while the rest of an oracle is completed so that
the two relativized classes coincide. -/
namespace KnotRoundTrip.Next.OracleControl
open Complexity BarrierRoundTrip
open BarrierRoundTrip.Relative (W fast)
open scoped Classical
noncomputable section

def exposes (U A : BooleanOracle) := ∀ z, A (false::z)=U z
def sameTo (m : ℕ) (A B : BooleanOracle) := ∀ z : W, z.length≤m → A z=B z
theorem sameTo.flip {m A B} (t : sameTo m A B) : sameTo m B A :=
  fun z u => (t z u).symm
theorem sameTo.chain {m n : ℕ} {A B C : BooleanOracle} (p : sameTo m A B)
    (q : sameTo n B C) (h : m≤n) : sameTo m A C :=
  fun z l => (p z l).trans (q z (l.trans h))

def pad (k : ℕ) := List.replicate (k+1) true
def addition (T : BooleanOracle) (k : ℕ) (A : BooleanOracle) (x : W) :=
  if x.length≤k ∨ x.head?=some false then T x
  else layer T A (x.drop (k+1))

theorem smaller (T : BooleanOracle) (k : ℕ) {A B : BooleanOracle} (z : W)
    (h : ∀ w : W, w.length < z.length → A w=B w) :
    addition T k A z=addition T k B z := by
  unfold addition
  split
  · rfl
  exact dependency T _ (fun w p => h w (p.trans_le (by rw [List.length_drop];omega)))

def fill (T : BooleanOracle) (k : ℕ) : BooleanOracle :=
  (measure (fun z : W => z.length)).wf.fix
    (C:=fun _ => Bool)
    (fun z prior => addition T k (fun x => if h : x.length < z.length then prior x h else false) z)

theorem read_fill (T : BooleanOracle) (k : ℕ) (z : W) :
    fill T k z=addition T k (fill T k) z := by
  unfold fill
  rw [WellFounded.fix_eq]
  apply smaller
  intro t h
  rw [dite_eq_left h]

theorem before (T : BooleanOracle) (k : ℕ) : sameTo k T (fill T k) := by
  intro z h
  rw [read_fill,addition,ite_eq_left (.inl h)]

theorem keeps {U T : BooleanOracle} (p : exposes U T) (k : ℕ) : exposes U (fill T k) := by
  intro w;rw [read_fill,addition,ite_eq_left (.inr rfl)];exact p w

theorem extended (T : BooleanOracle) (k : ℕ) (D : Spec) (x : W) :
    fill T k (pad k ++ request D x)=true ↔ accepts (fill T k) D x := by
  have a : ¬((pad k ++ request D x).length≤k ∨
      (pad k ++ request D x).head?=some false) := by
    rintro (p|p)
    · rw [List.length_append,pad,List.length_replicate] at p;omega
    rw [pad,List.replicate_succ,List.cons_append,List.head?_cons] at p
    contradiction
  have q : (pad k ++ request D x).drop (k+1)=request D x := by
    calc
      _ = (pad k ++ request D x).drop (pad k).length := by rw [pad,List.length_replicate]
      _ = _ := List.drop_left
  rw [read_fill,addition,ite_eq_right a,q]
  exact layer_true _ _ _ _

theorem filled (T : BooleanOracle) (k : ℕ) : det (fill T k)=nondet (fill T k) := by
  refine Set.Subset.antisymm (subset _) ?_
  intro L m
  obtain ⟨D,h⟩ := compiles m
  have p : (fun x => pad k++request D x)∈FP :=
    Cobham.appendFn_mem_FP (constFn_mem_FP _) (request_fp _)
  exact join _ p (fun x => (extended _ _ _ _).trans (h x))

end
end KnotRoundTrip.Next.OracleControl
