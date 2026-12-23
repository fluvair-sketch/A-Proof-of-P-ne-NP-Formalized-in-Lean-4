import PivotRegion

/-! A polynomial-time decision problem after collapse, uniformly
over all packets and candidate endpoints. Only the candidate bound
N³ of the ORIGINAL packet may be used. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section
variable {x y z p r c : Bits} {d j k t w u b : ℕ} {D : TMDesc}

open BarrierRoundTrip
variable {A : TM k} {pad : ℕ} {i : Bool} {q : Polynomial ℕ}

def prefixSet (q : Polynomial ℕ) (u b : ℕ) (i : Bool) :=
  polyExistsLang (Polynomial.X^3) (polyForallLang q (trial u b i))
def legal (u b : ℕ) (i : Bool) (p r c : Bits) :=
  c.length≤p.length^3 ∧ ∀ y, part u b i p r y → rawTest p c y=[true]
theorem check (h : Coast.Contract dom body Shore.width q) (w : p∈dom) :
    pair (pair p r) c∈polyForallLang q (trial u b i) ↔
    legal u b i p r c := by
  simp only [mem_polyForallLang,trial,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair]
  constructor
  · intro v
    refine ⟨(v [] (Nat.zero_le _)).1,fun y e => ?_⟩
    have ok : part u b i p r y := e
    have l : y.length≤q.eval (pair (pair p r) c).length := by
      rw [ok.1]
      exact (h.bound p).trans (polynomial_eval_mono_nat _ (by rw [pair_length,pair_length];omega))
    exact ((applies p c y).mp ((v y l).2 ok)).2
  rintro ⟨len,g⟩ y _
  exact ⟨len,fun e => (applies p c y).mpr ⟨w,g y e⟩⟩
theorem express {U : Finset Bits} (e : ∀ y, y∈U ↔ part u b i p r y) :
    legal u b i p r c ↔ c.length≤p.length^3 ∧ holds p c U := by
  unfold legal holds
  simp_rw [e]
theorem tests (h : Coast.Contract dom body Shore.width q) (w : p∈dom) :
    pair p r∈prefixSet q u b i ↔ ∃ c, legal u b i p r c := by
  rw [prefixSet,mem_polyExistsLang,Polynomial.eval_pow,Polynomial.eval_X]
  constructor
  · rintro ⟨c,_,g⟩
    exact ⟨c,(check h w).mp g⟩
  rintro ⟨c,t,y⟩
  exact ⟨c,t.trans (Nat.pow_le_pow_left (by rw [pair_length];omega) _),(check h w).mpr ⟨t,y⟩⟩

theorem fast (eq : P = NP) (q : Polynomial ℕ) (u b : ℕ) (i : Bool) :
    prefixSet q u b i∈P :=
  compact_SigmaP_two_in_P_under_collapse eq (sigma_two _ _ (trial_fp _ _ _))

def firstRow (q : Polynomial ℕ) (A : TM k) : Language :=
  {z | (pairSnd z).length=Shore.width (pairFst z)} ∩
    (prefixSet q (widthOf A) (stateOf A) true ∩ (prefixSet q (widthOf A) (stateOf A) false)ᶜ)
theorem row_fast (eq : P = NP) (q : Polynomial ℕ) (A : TM k) :
    firstRow q A∈P :=
  P_inter (length_fp pairFst_mem_FP pairSnd_mem_FP).mem_P
    (P_inter (fast eq q _ _ _) (P_compl (fast eq q _ _ _)))


variable {U : Finset Bits}
theorem align (h : real A pad) (m : rows (page A pad) U)
    (l : r.length=Shore.width (page A pad)) :
    (∀ x, x∈prior U (order A pad) r ↔ part (widthOf A) (stateOf A) true (page A pad) r x) ∧
    ∀ x, x∈through U (order A pad) r ↔ part (widthOf A) (stateOf A) false (page A pad) r x := by
  constructor
  · intro x
    rw [prior,Finset.mem_filter,m,part,ite_eq_left rfl]
    exact and_congr_right fun f => (compares h f l).symm
  intro x
  rw [through,Finset.mem_filter,m,part,ite_eq_right Bool.false_ne_true]
  exact and_congr_right fun f => by rw [compares h l f,not_lt]

theorem reform (d : Coast.Contract dom body Shore.width q) (h : real A pad)
    (m : rows (page A pad) U) (r : Bits) :
    pair (page A pad) r∈firstRow q A ↔ First (page A pad) U (order A pad) r := by
  have w : page A pad∈dom := uniformCompactDomain_own _ _
  simp only [firstRow,Set.mem_inter_iff,Set.mem_ofPred_eq,pairFst_pair,pairSnd_pair,
    tests d w,Set.mem_compl_iff]
  constructor
  · rintro ⟨l,⟨c,v⟩,u⟩
    obtain ⟨a,b⟩ := align h m l
    refine ⟨(m r).mpr l,⟨c,(express a).mp v⟩,?_⟩
    rintro ⟨y,k,t⟩
    exact u ⟨y,(express b).mpr ⟨k,t⟩⟩
  intro e
  have l := (m r).mp e.member
  obtain ⟨a,b⟩ := align h m l
  obtain ⟨c,k,t⟩ := e.fits_before
  exact ⟨l,⟨c,(express a).mpr ⟨k,t⟩⟩,fun ⟨y,p⟩ => e.fails ⟨y,(express b).mp p⟩⟩

theorem event_iff (d : Coast.Contract dom body Shore.width q) (h : real A pad) (r : Bits) :
    pair (page A pad) r∈firstRow q A ↔ event A pad r :=
  reform (U:=Cone.allRows (page A pad)) d h (fun x => Cone.member (p:=page A pad) (r:=x)) r

end
end KnotRoundTrip.Next.Shore.Pivot
