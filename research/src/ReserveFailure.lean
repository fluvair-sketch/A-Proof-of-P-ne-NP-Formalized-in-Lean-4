import ReserveWalk

/-! If a trial fails on an affirmative starting source, it fails
at a forced fork that actually occurs in its own trajectory. The
two queried public boards differ in obstruction and have the same
length. This conclusion is independent of P versus NP. -/
namespace KnotRoundTrip.Next.Feasible.Reserve
open Complexity Complexity.SAT BarrierRoundTrip
open PNP.PrefixLanguage (Live)
open Stars (W)
open Spot.Ordered (obstruction)
open scoped Classical
noncomputable section
variable {D : Language} {x i p : W}

def branch (x p : W) (d : Bool) := output x (p++[d])
theorem forced_step {b : Bool} (live : Live x p) (non : ¬ThreeSAT.Witness x p)
    (miss : ¬Live x (p++[b])) :
    ∀ c, Live x (p++[c]) ↔ c≠b := by
  obtain ⟨w,v,t,rfl⟩ := live
  cases t with
  | nil => rw [List.append_nil] at v;exact (non v).elim
  | cons a t =>
    have q : Live x (p++[a]) := ⟨_,v,t,List.append_assoc _ _ _⟩
    have bound : a≠b := fun e => miss (e ▸ q)
    intro c
    refine ⟨fun u e => miss (e ▸ u),fun e => ?_⟩
    have same := (by decide : ∀ i j k : Bool, i≠k → j≠k → i=j) a c b bound e
    exact same ▸ q

theorem activation (p0 : Live x p) (n : ¬ThreeSAT.Witness x p) (b : Bool) :
    branch x p b∈obstruction ↔ Live x (p++[b]) := by
  obtain ⟨w,v,u,rfl⟩ := p0
  have e : u≠[] := by
    rintro rfl;rw [List.append_nil] at v;exact n v
  have t := ThreeSAT.witness_length_le _ _ v
  rw [List.length_append] at t
  have r := List.length_pos_iff.mpr e
  obtain ⟨φ,h,_⟩ := v.1
  exact rigid h ((ThreeSAT.Syntax.encode_mem_language_iff _).mp (h ▸ v.2))
    (by rw [List.length_append,List.length_singleton];omega)

def errorAt (D : Language) (x i p : W) :=
  occurs D x i p ∧
  (∀ b, (branch x p b).length=width x ∧
    JointObservation.supported (branch x p b) ∧
    (branch x p b∈obstruction ↔ b≠select D x i p)) ∧
  ¬(pair (node x p) i∈D ↔ node x p∈obstruction)

theorem error (h : occurs D x i p) : errorAt D x i p := by
  have h' := h
  obtain ⟨_,_,_,_,v,t,m⟩ := h'
  have q (b) := (activation v t b).trans (forced_step v t m b)
  refine ⟨h,fun b => ⟨length _ _,legal _ _,q b⟩,?_⟩
  intro good
  have r : select D x i p=true ↔ true≠select D x i p :=
    decide_eq_true_iff.trans (good.trans (q true))
  cases select D x i p <;> simp at r

def guess (k : ℕ) := List.replicate k true
def enough (D : Language) (q : Polynomial ℕ) (x : W) :=
  ∃ j<q.eval (width x), success D x (guess j)

theorem enough_fp (d : D∈P) (q : Polynomial ℕ) : FPPred (enough D q) := by
  have cap := (UnaryFn.length (polyRulerFn_mem_FP q width_fp.mem_FP)).of_eq
    (g:=fun x => q.eval (width x)) (fun x => by rw [polyRuler_length,List.length_replicate])
  refine (FPPred.exists_lt cap (success_fp d)).of_iff fun x => ?_
  simp only [enough,guess,pairFst_pair,pairSnd_pair]

theorem covered {q : Polynomial ℕ} (u : enough D q x) : x∈ThreeSAT.language := by
  obtain ⟨j,_,v⟩ := u
  exact (ThreeSAT.mem_language_iff_witness _).mpr ⟨_,v⟩

theorem all_fail (sep : P≠NP) (d : D∈P) (q : Polynomial ℕ) (m : ℕ) :
    ∃ x∈ThreeSAT.language, m≤x.length ∧
      ∀ j<q.eval (width x), ∃ p, errorAt D x (guess j) p := by
  obtain ⟨y,v,t⟩ := Edge.missing 1 m sep _ (enough_fp d q) (fun x => covered)
  let x := Edge.instanceOf 1 m y
  have h := (Edge.reduction 1 m y).mp v
  refine ⟨x,h,(Edge.short 1 m v).1,?_⟩
  intro j b
  obtain ⟨p,e⟩ := failure D (guess j) h (fun u => t ⟨j,b,u⟩)
  exact ⟨_,error e⟩

end
end KnotRoundTrip.Next.Feasible.Reserve
