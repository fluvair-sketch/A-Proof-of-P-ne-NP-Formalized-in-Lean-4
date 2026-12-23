import FillingFour

/-! Pack a local obstruction as ordinary bit strings. The first
coordinate is always the one forgotten. Tabulate the two indicated
axis changes; the verifier never scans exponentially many corners. -/
namespace KnotRoundTrip.Next.Filling
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space unit corner cube pick draw)
open Offset (set erase here there)
open scoped Classical
noncomputable section
variable {p q : Space} {a b c : TotalAssignment} {d : Bool} {φ : CNF} {i j k : ℕ}

variable {x r t w : W}
def claim (x : W) := ∃ φ : CNF, x=φ.encode ∧ φ.Is3CNF ∧ differs φ 0
def language : Language := {x | claim x}
def word (x r t : W) (i k : ℕ) (u v d : Bool) :=
  Assignment.ofFn (x.length+1) (put 0 d (patch i k (Assignment.get r) (Assignment.get t) u v))
def checks (x r t : W) (i k : ℕ) :=
  let P := fun u v d => ThreeSAT.Witness x (word x r t i k u v d)
  (P false false false ∧ ¬P false false true) ∧
  (P true true true ∧ ¬P true true false) ∧
  ∀ u v, ∃ d, P u v d

theorem writes (φ : CNF) (a : TotalAssignment) :
    Assignment.get (Assignment.ofFn (width φ) a)=Chambers.trim (width φ) a := by
  funext i
  by_cases t : i<width φ
  · rw [Assignment.ofFn_get a t,Chambers.trim,ite_eq_left t]
  rw [Assignment.get_of_length_le (by rw [Assignment.ofFn_length];omega),
    Chambers.trim,ite_eq_right t]

theorem full (l : 0<width φ) (h : available φ 0 a d) :
    Assignment.get (Assignment.ofFn (width φ) a)=a := by
  rw [writes]
  funext i
  rw [Chambers.trim]
  split
  · rfl
  rename_i q
  have p := h.1 i (le_of_not_gt q)
  rw [off _ _ (by omega : i≠0)] at p
  exact p.symm

theorem trimmed (φ : CNF) (a b : TotalAssignment) (i k : ℕ) (u v d : Bool) :
    Chambers.trim (width φ) (put 0 d (patch i k a b u v))=
      put 0 d (patch i k (Chambers.trim (width φ) a) (Chambers.trim (width φ) b) u v) := by
  funext j
  by_cases h : j=0
  · subst j;rw [Chambers.trim,ite_eq_left (show 0<width φ from Nat.succ_pos _),bit,bit]
  simp only [Chambers.trim,off _ _ h,patch];split_ifs <;> rfl

theorem accepts (h : φ.Is3CNF) (r t : W) (i k : ℕ) (u v d : Bool) :
    ThreeSAT.Witness φ.encode (word φ.encode r t i k u v d) ↔
    available φ 0 (patch i k (Chambers.trim (width φ) (Assignment.get r))
      (Chambers.trim (width φ) (Assignment.get t)) u v) d := by
  let a := put 0 d (patch i k (Assignment.get r) (Assignment.get t) u v)
  change ThreeSAT.Witness φ.encode (Assignment.ofFn (width φ) a) ↔ _
  rw [Inside.Channel.truth h,Assignment.ofFn_length,←CNF.evalTotal_get_internal,
    writes,available,←trimmed]
  have q : (∀ j, width φ≤j → Chambers.trim (width φ) a j=false) :=
    fun _ t => ite_eq_right (not_lt_of_ge t)
  exact (and_iff_right le_rfl).trans (and_iff_right q).symm

theorem correct (h : φ.Is3CNF) (r t : W) (i k : ℕ) :
    checks φ.encode r t i k ↔
      tests φ 0 i k (Chambers.trim (width φ) (Assignment.get r))
        (Chambers.trim (width φ) (Assignment.get t)) := by
  simp only [checks,tests,accepts h]

theorem pack (h : φ.Is3CNF) (e : differs φ 0) :
    ∃ r t : W, ∃ i k, r.length=width φ ∧ t.length=width φ ∧ i<width φ ∧ k<width φ ∧
      checks φ.encode r t i k := by
  obtain ⟨a,b,i,k,u,v,w,p⟩ := (small h).mp e
  refine ⟨Assignment.ofFn (width φ) a,Assignment.ofFn (width φ) b,i,k,
    Assignment.ofFn_length _ _,Assignment.ofFn_length _ _,u,v,?_⟩
  have f := full (Nat.succ_pos _) p.1.1
  have g := full (Nat.succ_pos _) p.2.1.1
  have m : Chambers.trim (width φ) a=a := (writes _ _).symm.trans f
  have n : Chambers.trim (width φ) b=b := (writes _ _).symm.trans g
  rw [correct h,f,g,m,n];exact check w p

theorem sound (h : checks x r t i k) : claim x := by
  obtain ⟨⟨φ,e,_,_⟩,a⟩ := h.1.1
  subst x
  have u := (ThreeSAT.Syntax.encode_mem_language_iff _).mp a
  exact ⟨φ,rfl,u,sufficient ((correct u r t i k).mp h)⟩
end
end KnotRoundTrip.Next.Filling
