import PivotSupport

/-! One row for every contender, on the very same raw packet.
The priority tier is fixed before any candidate and any horizon.
It can be specified without access to a true trajectory. -/
namespace KnotRoundTrip.Next.Shore.Pivot
open Complexity Complexity.TM Finset
open scoped Classical
noncomputable section
variable {p r s t c : Bits} {U V S : Finset Bits} {g : Bits → ℕ}

open PNPBlueprint.FixedAlternation
open PNPBlueprint.FixedAlternation.NativeSafety (fixedNativeDesc uniformCompactDomain_own)
open Verdict (pack rule)
open Cut (ready ghost Windows)
variable {k : ℕ} {D : TM k} {pad H b : ℕ} {V T : ℕ → ℕ}
def order (D : TM k) (pad : ℕ) := rank (page D pad) (pack D pad) (rule D)
def event (D : TM k) (pad : ℕ) (r : Bits) :=
  First (page D pad) (Cone.allRows (page D pad)) (order D pad) r
theorem complete (p : Bits) : Cone.subset p (Cone.allRows p) :=
  fun x => (Cone.member (p:=p) (r:=x)).mp

theorem forced (h : real D pad) : ∃! r, event D pad r :=
  pick (no_joint (p:=page D pad) (T:=Cone.allRows _) (uniformCompactDomain_own D pad)
    (no h) (fun x => Cone.member (r:=x))) (coding (complete _))
theorem delayed (e : event D pad r) (w : Windows (pack D pad) (page D pad).length H) :
    ghost (pack D pad) (rule D) H r := by
  refine late e (complete _) ?_
  intro S t v
  obtain ⟨z,p,q,_⟩ := Cut.forced w v t
  exact ⟨z,p,q⟩

def localFacts (p : Bits) (U : Finset Bits) (F : Bits → ℕ) (r : Bits)
    (carry : Finset Bits → Prop) :=
  let B := prior U F r
  let A := through U F r
  let G := contender p U F r
  (∃ c, G c) ∧ (∀ c, G c → rawTest p c r≠[true]) ∧
  (∀ n, ¬Shore.H p A n) ∧ (∀ S⊆B, ∀ n, ¬Shore.H p S n) ∧
  (∀ S⊆A, ∀ n, Shore.H p S n → r∈S ∧ carry S) ∧
  ∃ S⊆A, Obstruction p S ∧ r∈S ∧ Shore.H p S (S.card-2) ∧ carry S

theorem join (x : First p U g r) (e : faithful U g) (l : Cone.subset p U)
    (v : all_fit p) (b : 1024≤p.length) {carry : Finset Bits → Prop}
    (f : ∀ S, Cone.subset p S → ¬fits p S → carry S)
    (c : ∀ n, ¬Shore.H p (through U g r) n) : localFacts p U g r carry := by
  obtain ⟨S,t,q,z,k,_⟩ := obstruction x e l v b
  obtain ⟨a,s⟩ := common x e
  refine ⟨a,s,c,(top x e).2.2.1,?_,S,t,q,z,k,f S q.rows (fun u => Cone.flat u _ k)⟩
  intro W j n d
  have u : Cone.subset p W := fun y r => l y (mem_filter.mp (j r)).1
  exact ⟨membership x e j d,f W u (fun h => Cone.flat h n d)⟩

def facts (D : TM k) (pad H : ℕ) (U : Finset Bits) (r : Bits) :=
  First (page D pad) U (order D pad) r ∧ ghost (pack D pad) (rule D) H r ∧
  localFacts (page D pad) U (order D pad) r (Cut.forced_support D pad H)

theorem combine {P : CoastlineQ.Quant.Packet} {F : Verdict.Rule P.D.toTM}
    (a : First p U (rank p P F) r) (b : Cone.subset p U) (h : Cone.tip p∈U)
    (t : ghost P F H r) (v : all_fit p) (l : 1024≤p.length)
    {carry : Finset Bits → Prop} (f : ∀ S, Cone.subset p S → ¬fits p S → carry S) :
    localFacts p U (rank p P F) r carry := by
  have k : ghost P F 0 r :=
    timed.mpr (lt_of_le_of_lt (Nat.succ_le_succ (Nat.zero_le _)) (timed.mp t))
  exact join a (coding b) b v l f (coned b h k)

theorem port (w : Windows (pack D pad) (page D pad).length H) (S : Finset Bits)
    (c : Cone.subset (page D pad) S) (u : ¬fits (page D pad) S) :
    Cut.forced_support D pad H S := Cut.support w c u

def rows (p : Bits) (U : Finset Bits) := ∀ x, x∈U ↔ x.length=Shore.width p
theorem universal (p : Bits) : ∃ U, rows p U := Shore.universal (Shore.width p)
theorem tip_in (e : rows p U) : Cone.tip p∈U := by
  apply (e _).mpr
  exact Cone.two _ (Cone.long p)

theorem localized (h : real D pad) (l : 1024≤(page D pad).length)
    (w : Windows (pack D pad) (page D pad).length H) (m : rows (page D pad) U) :
    ∃! r, facts D pad H U r := by
  have v : Cone.subset (page D pad) U := fun _ => (m _).mp
  have n : ¬fits (page D pad) U := no_joint (uniformCompactDomain_own _ _) (no h) m
  have g : faithful U (order D pad) := coding (P:=pack D pad) (F:=rule D) v
  obtain ⟨r,x,u⟩ := pick n g
  have t : ghost (pack D pad) (rule D) H r := by
    refine late x v ?_
    intro S c p
    obtain ⟨z,f,q,_⟩ := Cut.forced w p c
    exact ⟨z,f,q⟩
  refine ⟨r,⟨x,t,?_⟩,fun _ z => u _ z.1⟩
  exact combine (P:=pack D pad) (F:=rule D) (U:=U) (p:=page D pad)
    (carry:=Cut.forced_support D pad H) x v (tip_in m) t (arbitrary h l) l (port w)

theorem always (d : D.DecidesInTime Q V) (t : BigO V (·^b))
    {α : ℝ} (p : α<3/2) (u : Slim.Time T α) :
    ∃ b, ∀ pad≥b, real D pad ∧ ∀ U, rows (page D pad) U →
      ∃! r, facts D pad (T (page D pad).length) U r := by
  obtain ⟨z,f⟩ := cofinal d t
  obtain ⟨m,g⟩ := Cut.eventually_paid (fixedNativeDesc D) (Slim.integer_bound p u)
  refine ⟨max z (2^m),fun pad e => ?_⟩
  obtain ⟨r,l⟩ := max_le_iff.mp e
  obtain ⟨h,size⟩ := f pad r
  have w := Cut.window_ok h (g _ (Stretch.grows D _ _ l))
  exact ⟨h,fun _ => localized h size w⟩

end
end KnotRoundTrip.Next.Shore.Pivot
