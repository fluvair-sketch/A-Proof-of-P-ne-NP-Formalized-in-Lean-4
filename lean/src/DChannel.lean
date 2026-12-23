import DPublic
import ClauseCount

/-! Why strengthening a single communication cut alone runs into a
ceiling in this unary 3-CNF encoding. At a clause boundary one side
need only send the set of its different clauses and the original bit
length. Local time is unrestricted in this communication statement. -/
namespace KnotRoundTrip.Next.Inside.Channel
open Complexity Complexity.SAT BarrierRoundTrip
open VerifierLift.Count (allowed constraints eligible)
open scoped Classical
noncomputable section

structure Front (L : ℕ) where
  body : CNF
  syntax_ok : body.Is3CNF
  length_le : body.encode.length ≤ L

abbrev Label (L : ℕ) := Fin (L+1) × ↥(allowed L)

variable {L k : ℕ} {M : Type}
def key (p : Front L) : Label L :=
  (⟨_,Nat.lt_succ_of_le p.length_le⟩,⟨_,eligible p.syntax_ok p.length_le⟩)
def full (p : Front L) (r : CNF) := CNF.encode (p.body++r)

/-- The answer must be correct for every column. Two long inputs
are never compared at this scale. -/
def faithful (f : Front L → M) := ∀ p q : Front L, f p=f q →
  ∀ r : CNF, r.Is3CNF → (full p r).length ≤ L → (full q r).length ≤ L → ∀ a,
    Thread.best (full p r) a ↔ Thread.best (full q r) a

theorem append (p : Front L) {r : CNF} (t : r.Is3CNF) :
    CNF.Is3CNF (p.body++r) := by
  intro c m
  exact (List.mem_append.mp m).elim (p.syntax_ok c) (t c)

theorem truth {φ : CNF} (h : φ.Is3CNF) (w : W) :
    ThreeSAT.Witness φ.encode w ↔ w.length ≤ φ.encode.length+1 ∧ CNF.eval w φ=true := by
  constructor
  · rintro ⟨⟨ψ,e,l,t⟩,_⟩
    have u := CNF.encode_injective e;subst ψ
    exact ⟨l,t⟩
  exact fun ⟨l,t⟩ => ⟨⟨_,rfl,l,t⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr h⟩

theorem correct : faithful (@key L) := by
  intro p q e r g _ _ a
  have len : p.body.encode.length=q.body.encode.length :=
    congrArg (fun z : Label L => z.1.val) e
  have same : p.body.toFinset=q.body.toFinset := congrArg (fun z : Label L => z.2.val) e
  have l : (full p r).length=(full q r).length := by
    rw [full,full,CNF.encode_append,CNF.encode_append,List.length_append,List.length_append,len]
  have w (u : W) : ThreeSAT.Witness (full p r) u ↔ ThreeSAT.Witness (full q r) u := by
    rw [full,full,truth (append p g),truth (append q g)]
    have t (c : Clause) : c∈p.body++r ↔ c∈q.body++r := by
      rw [List.mem_append,List.mem_append,←List.mem_toFinset,←List.mem_toFinset (a:=c) (l:=q.body),same]
    change (_ ≤ (full p r).length+1 ∧ _) ↔ (_ ≤ (full q r).length+1 ∧ _)
    rw [l]
    simp only [CNF.eval,List.all_eq_true,t]
  have c (u : W) : Thread.candidate (full p r) u ↔ Thread.candidate (full q r) u := by
    simp only [Thread.candidate,Thread.verifies,Shores.repeated,Shores.span,l,w]
  simp only [Thread.best,c]

theorem upper (h : 0<k) (t : L ≤ (7*k)^4) :
    faithful (@key L) ∧ Fintype.card (Label L) ≤ (L+1)*2^(1372*k^3) := by
  have a := constraints (show 0<7*k by omega) t
  rw [show 4*(7*k)^3=1372*k^3 by ring] at a
  refine ⟨correct,?_⟩
  unfold Label
  rw [Fintype.card_prod,Fintype.card_coe,Fintype.card_fin]
  exact Nat.mul_le_mul_left _ a

def front (u : Data k) : Front (span k) where
  body := left u
  syntax_ok := valid_half _
  length_le := by
    have e := dimension u u
    rw [source,formula,CNF.encode_append,List.length_append] at e;omega

def rest (v : Data k) : CNF := center k ++ half v
theorem legal (v : Data k) : (rest v).Is3CNF :=
  fun c m => exact3 v v c (List.mem_append.mpr (Or.inr m))

theorem inject {f : Front (span k) → M} (t : faithful f) :
    Function.Injective (fun u : Data k => f (front u)) := by
  intro u v e
  have same := t (front u) (front v) e (rest v) (legal v)
    (dimension u v).le (dimension v v).le (Guard.start (source v v))
  have yes : Thread.best (source u v) (Guard.start (source v v)) :=
    same.mpr ((test v v).mpr rfl)
  have z : Guard.start (source v v)=Guard.start (source u v) := by
    rw [Guard.start,Guard.start,Shores.span,Shores.span,dimension,dimension]
  rw [z] at yes
  exact (test u v).mp yes

theorem sharp (k : ℕ) (h : 0<k) :
    (∀ (B : Type) [Fintype B] (f : Front (span k) → B), faithful f →
      2^(k^3)≤Fintype.card B) ∧
    faithful (@key (span k)) ∧
    Fintype.card (Label (span k))≤(span k+1)*2^(1372*k^3) := by
  have b := maximum k h
  have a : span k ≤ (7*k)^4 := by
    rw [mul_pow];unfold total at b;norm_num;omega
  refine ⟨fun B _ f t => ?_,upper h a⟩
  rw [← population]
  exact Fintype.card_le_of_injective _ (inject t)

end
end KnotRoundTrip.Next.Inside.Channel
