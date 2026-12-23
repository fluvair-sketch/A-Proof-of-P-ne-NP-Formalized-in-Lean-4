import CapForm

/-! After X is lowered, the last literal discharges each third
split clause. It is safe to force a suffix of the local variables
to one, from high indices towards low indices. In particular a
fresh second auxiliary is set before the corresponding first one. -/
namespace KnotRoundTrip.Next.Overall.Cap
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Chambers (vertex width)
open Chambers.Geo (Space cube draw unit corner)
open Thread (candidate Built Public)
open Shores (span payload)
open Plain (price sound discarded)
open Flags (co corner_of)
open Expand (inside join core challenge pins links)
open unitInterval
open scoped Classical ContinuousMap
noncomputable section
variable {z x y w v : W} {a b : TotalAssignment} {i j n : ℕ} {d r : Bool} {p q : Space}

variable {φ : CNF}
def above (n : ℕ) (φ : CNF) :=
  ∀ c∈φ, ∀ l∈c, Lit.var (Lit.mapVar (·+6) l)<n

theorem large (φ : CNF) : above (Expand.start φ) φ := by
  intro c h l k
  have s : Expand.guard c∈Expand.family φ := List.mem_map.mpr ⟨_,h,rfl⟩
  have v : Lit.mapVar (·+6) l∈Expand.guard c :=
    List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map.mpr ⟨_,k,rfl⟩))
  have u := ((Clause.var_le_maxVar v).trans (CNF.clause_maxVar_le_maxVar s)).trans
    (CNF.maxVar_le_encode_length _)
  unfold Expand.start;omega

theorem saturate (p : φ.Is3CNF) (l : 6≤n) (f : above n φ)
    (h : CNF.evalTotal a (CNF.to3Aux n (Expand.family φ)).1=true)
    (m : b 2=false) (s : b 3=a 3) (t : ℕ)
    (before : ∀ i<t, b i=a i) (after : ∀ i, t ≤ i → b i=true) :
    CNF.evalTotal b (CNF.to3Aux n (Expand.family φ)).1=true := by
  induction φ generalizing n with
  | nil => rfl
  | cons c φ ih =>
    by_cases e : t≤n
    · exact Expand.one_tail p l m (fun _ q => after _ (e.trans q))
    obtain ⟨v,w⟩ := CNF.is3CNF_cons.mp p
    rcases c with _|⟨x,_|⟨y,_|⟨z,r⟩⟩⟩
    · simp at v
    · simp at v
    · simp at v
    obtain rfl : r=[] := List.length_eq_zero_iff.mp (by simpa using v)
    have u (q) (g : q∈[x,y,z]) : Lit.evalTotal b (Lit.mapVar (·+6) q)=
        Lit.evalTotal a (Lit.mapVar (·+6) q) :=
      Lit.evalTotal_eq_of_agree_internal _ (before _ ((f _ List.mem_cons_self _ g).trans
        (lt_of_not_ge e)))
    have k : b n=a n := before n (lt_of_not_ge e)
    have bnd : above (n+2) φ := fun _ b _ q =>
      (f _ (List.mem_cons_of_mem _ b) _ q).trans (by omega)
    rw [Expand.split] at h ⊢
    obtain ⟨h₁,h₂,_,o⟩ := h
    refine ⟨?_,?_,.inr (.inr m),ih w (by omega) bnd o⟩
    · rw [s,u x (by simp),k];exact h₁
    rw [k,u y (by simp)]
    exact h₂.imp_right fun r => r.imp_right fun g =>
      if j : n+1<t then (before _ j).trans g else after _ (le_of_not_gt j)

theorem fill_tail (h : CNF.evalTotal a (core (challenge z))=true)
    (m : b 2=false) (s : b 3=a 3) (t : ℕ)
    (before : ∀ i<t, b i=a i) (after : ∀ i, t ≤ i → b i=true) :
    CNF.evalTotal b (core (challenge z))=true :=
  saturate (Expand.typed z) (le_max_left _ _) (large _) h m s t before after
end
end KnotRoundTrip.Next.Overall.Cap
