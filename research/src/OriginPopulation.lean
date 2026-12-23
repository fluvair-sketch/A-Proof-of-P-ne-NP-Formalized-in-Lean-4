import OriginSpread
import OwnDichotomy

/-! Count distinct misclassified words of a fixed language. Group them by the decoded packet. Each raw restriction is on the same original circuit, not separately purchased advice. -/
namespace CoastlineQ.Own.Origin
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open PNPBlueprint.FixedAlternation
open Quant Contest
open NativeJoin (prior Old)
open Backward (Forced layer allowed view closure follows trim)
open scoped Classical
noncomputable section
variable {P : Packet} {A B S : Set Bits} {z r : Bits} {h k t : ℕ}

open KnotRoundTrip.Next
variable {j n m k : ℕ} {M : TM j} {T : ℕ → ℕ} {x : Qualified M}

def falseSet {m k : ℕ} [NeZero m] (L : Language) (F : Circuit Basis.andOr2 m 1 k) :=
  (words m).filter (fun z => ∃ h : z.length=m,
    ¬(F.eval (BitString.ofList z h) 0=true ↔ z∈L))

def cluster (E : Finset Bits) (r : ℕ) (z : Bits) :=
  E.filter (fun w => pairFst (w.drop (4+r)) = z)

theorem multiply (E : Finset Bits) (r l s : ℕ) (f : Bits → Bits)
    (one : Function.Injective f)
    (large : ∀ y : Bits, y.length=s → l ≤ (cluster E r (f y)).card) :
    2^s*l≤E.card := by
  let G := fun y => cluster E r (f y)
  have d : (words s : Set Bits).PairwiseDisjoint G := by
    intro i _ j _ ne
    apply Finset.disjoint_left.mpr
    intro z p q
    exact ne (one ((Finset.mem_filter.mp p).2.symm.trans (Finset.mem_filter.mp q).2))
  have sub : (words s).biUnion G ⊆ E := by
    intro z p
    obtain ⟨y,_,g⟩ := Finset.mem_biUnion.mp p
    exact (Finset.mem_filter.mp g).1
  apply le_trans _ (Finset.card_le_card sub)
  rw [Finset.card_biUnion d]
  have g := Finset.sum_le_sum (s:=words s) (f:=fun _ => l)
    (g:=fun i => (G i).card) (fun i v => large i ((words_iff _ _).mp v))
  simpa only [Finset.sum_const,Cylinder.card,smul_eq_mul] using g

def prefixAt (r : ℕ) (M : TM j) (x : Qualified M) :=
  TraceEval.head r ++ delimit ((family M).packet x)

theorem prefix_len (r : ℕ) (M : TM j) (x : Qualified M) :
    (prefixAt r M x).length+width (packet M x).w = 16*length M x+33+r := by
  unfold prefixAt
  rw [List.length_append,TraceEval.head_length,delimit_length,Size.clock]
  change 4+r+(2*length M x+2)+_=_
  unfold width;omega

theorem printed_truth (i : Fin 16) (M : TM j) (x : Qualified M)
    (r : Bus.Reading (packet M x).D (packet M x).w) :
    prefixAt i M x ++ (Board (packet M x).D (packet M x).w).bits r ∈ TraceEval.Whole ↔
      truth (packet M x) ((Board (packet M x).D (packet M x).w).bits r) := by
  rw [truthful (Own.legal M x).1.fit]
  rw [prefixAt,List.append_assoc]
  exact TracePrice.on_prefix i j M x r.t r.m r.a r.v r.bound

theorem cluster_bound [NeZero m] {e : ℕ} (i : Fin 16) (p : Bits)
    (h : (TraceEval.head i ++ delimit p).length+width P.w=m)
    (s : dispersed P e)
    (spec : ∀ r : Bus.Reading P.D P.w,
      (TraceEval.head i ++ delimit p) ++ (Board P.D P.w).bits r ∈ TraceEval.Whole ↔
        truth P ((Board P.D P.w).bits r))
    (F : Circuit Basis.andOr2 m 1 k) (g : F.size+4≤e) :
    2^P.w*(e+1) ≤ (cluster (falseSet TraceEval.Whole F) i p).card := by
  let pre := TraceEval.head i ++ delimit p
  change pre.length+width P.w=m at h
  obtain ⟨G,v,c,f⟩ := Restrict.slice pre _ (by unfold width;omega) h F
  have cheap : baseCost G≤e := (min_le_left _ _).trans (c.trans g)
  let miss := bothTapes P G
  have count := (s G v cheap).2
  let put := fun q : Bits => pre ++ q
  have one : Function.Injective put := fun _ _ => List.append_cancel_left
  have sub : miss.image put ⊆ cluster (falseSet TraceEval.Whole F) i p := by
    apply Finset.image_subset_iff.mpr
    intro q d
    obtain ⟨r,a,_,_,bad⟩ := located d
    have l : q.length=width P.w := by rw [←a]; exact (Board P.D P.w).size r
    have size : (pre++q).length=m := by rw [List.length_append,l,h]
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨(words_iff _ _).mpr size,size,fun test => bad ?_⟩,?_⟩
    · change Binary.observe G q=true ↔ _
      rw [f q l]
      have pt := spec r
      rw [a] at pt
      exact test.trans pt
    unfold put pre
    rw [List.append_assoc,←TraceEval.head_length,List.drop_left]
    exact pairFst_pair _ _
  apply le_trans _ (Finset.card_le_card sub)
  rw [Finset.card_image_of_injective _ one]
  exact count

theorem population [NeZero m] {e : ℕ} (i : Fin 16)
    (len : m=16*n+33+i.val)
    (all : ∀ y : Bits, y.length=spare M T n →
      ∃ x : Qualified M, (family M).packet x=inputAt M T n y ∧ length M x=n ∧
        dispersed (packet M x) e)
    (F : Circuit Basis.andOr2 m 1 k) (g : F.size+4≤e) :
    2^(spare M T n+(2*n+3))*(e+1)≤(falseSet TraceEval.Whole F).card := by
  rw [pow_add,Nat.mul_assoc]
  apply multiply _ i _ _ (inputAt M T n) (Contest.injective M T n)
  intro y u
  obtain ⟨x,d,a,p⟩ := all y u
  have eq : (prefixAt i M x).length + width (packet M x).w=m := by
    rw [prefix_len,a,len]
  have z := cluster_bound i ((family M).packet x) eq p (printed_truth i M x) F g
  rw [d,Size.clock,a] at z
  exact z

end
end CoastlineQ.Own.Origin
