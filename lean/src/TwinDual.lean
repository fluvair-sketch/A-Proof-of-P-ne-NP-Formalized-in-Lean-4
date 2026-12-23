import TwinMeasure

/-! Direct and inverse images at a fixed readable middle board.
An address, not a whole board, is passed along each arm. Both
copies of a nonfallback address are required by the right adjoint.
The fallback is carried only once. -/
namespace KnotRoundTrip.Next.Twin
open Complexity Complexity.SAT BarrierRoundTrip
open Thread (best)
open Register (origin)
open Stars (W)
open scoped Classical
noncomputable section
variable {m a h t u : W} {i j : Bool} {D F : W → Bool}

def send (m : W) (i : Bool) (a : W) :=
  if a = origin (centre m) then origin (text m false) else promote m i a
def push (m : W) (D : W → Bool) := joint (fun _ => D) m
def pull (m : W) (F : W → Bool) := fun a =>
  decide (Sign.normal (centre m) a ∧ ∀ i, F (send m i a)=true)
def standard (m : W) (D : W → Bool) := ∀ a, D a=true → Sign.normal (centre m) a
def sub (D F : W → Bool) := ∀ a, D a=true → F a=true

theorem normal_origin (x : W) : Sign.normal x (origin x) := ⟨Thread.fallback _,.inl rfl⟩

theorem reaches (top : best (centre m) a) (i : Bool) :
    best (text m i) (send m i a) := by
  by_cases yes : m∈SAT.language
  · have ne := (canonical top ((middle_sat _).mpr yes)).1
    rw [send,ite_eq_right ne];exact maximum top yes _
  have v : a = origin (centre m) :=
    (Thread.max_unique _).unique top (Thread.zero_case (mt (middle_sat m).mp yes))
  rw [send,ite_eq_left v,common_zero m i]
  exact Thread.zero_case (mt (same_answer _ _).mp yes)

theorem owner (m : W) (i : Bool) (u : W) :
    best (text m i) u ↔ ∃ a, best (centre m) a ∧ send m i a=u := by
  constructor
  · obtain ⟨a,top,_⟩ := Thread.max_unique (centre m)
    exact fun q => ⟨a,top,(Thread.max_unique _).unique (reaches top i) q⟩
  rintro ⟨a,top,rfl⟩;exact reaches top _

theorem not_zero (m : W) (i : Bool) (a : W) :
    promote m i a≠origin (text m false) := by
  intro e
  have v : Shores.side (promote m i a)=true := rfl
  rw [e,origin,Shores.repeated_side] at v;contradiction

theorem regular (h : Sign.normal (centre m) a) (no : a≠origin (centre m)) :
    restoreTicket m (promote m i a)=a := by
  have eq := h.2.resolve_left no
  rw [h.1.1] at eq
  exact recover eq (ThreeSAT.witness_length_le _ _ (h.1.2.resolve_left no).2) _

theorem unique_preimage (q : Sign.normal (centre m) a) (r : Sign.normal (centre m) t)
    (e : send m i a=send m j t) :
    a=t ∧ (a = origin (centre m) ∨ i=j) := by
  by_cases p : a = origin (centre m) <;> by_cases u : t = origin (centre m)
  · exact ⟨p.trans u.symm,.inl p⟩
  · rw [send,send,ite_eq_left p,ite_eq_right u] at e
    exact (not_zero _ _ _ e.symm).elim
  · rw [send,send,ite_eq_right p,ite_eq_left u] at e
    exact (not_zero _ _ _ e).elim
  rw [send,send,ite_eq_right p,ite_eq_right u] at e
  have aeq := congrArg (restoreTicket m) e
  rw [regular q p,regular r u] at aeq
  have bit := branch m a i
  rw [e,branch] at bit
  exact ⟨aeq,.inr bit.symm⟩

theorem domain {D : W → Bool} (m a : W) :
    a∈TwistWord.positive (centre m) (fun _ => D) ↔
      a≠origin (centre m) ∧ Sign.normal (centre m) a ∧ D a=true := by
  rw [TwistWord.positive,Finset.mem_filter]
  exact and_iff_right_of_imp fun h => Thread.allowed.mpr h.2.1.1.1

theorem image (m : W) (D : W → Bool) (u : W) :
    push m D u=true ↔ ∃ a, Sign.normal (centre m) a ∧ D a=true ∧ ∃ i, send m i a=u := by
  rw [push,passes,zero_mem]
  constructor
  · have lift (i) (h : u∈copies (fun _ => D) m i) :
        ∃ a, Sign.normal (centre m) a ∧ D a=true ∧ ∃ i, send m i a=u := by
      obtain ⟨a,k,e⟩ := Finset.mem_image.mp h
      obtain ⟨n,c,t⟩ := (domain _ _).mp k
      exact ⟨a,c,t,i,(ite_eq_right n).trans e⟩
    rintro (⟨eq,p⟩|v|v)
    · exact ⟨_,normal_origin _,p,false,by rw [send,ite_eq_left rfl,eq]⟩
    · exact lift _ v
    exact lift _ v
  rintro ⟨a,c,t,i,rfl⟩
  by_cases n : a = origin (centre m)
  · subst a;left;exact ⟨ite_eq_left rfl,t⟩
  have hit : send m i a∈copies (fun _ => D) m i :=
    Finset.mem_image.mpr ⟨a,(domain _ _).mpr ⟨n,c,t⟩,(ite_eq_right n).symm⟩
  right;cases i
  · exact .inl hit
  exact .inr hit

theorem adjoint (std : standard m D) (F : W → Bool) :
    sub (push m D) F ↔ sub D (pull m F) := by
  constructor
  · intro f a t
    exact decide_eq_true ⟨std _ t,fun i => f _ ((image _ _ _).mpr ⟨a,std _ t,t,i,rfl⟩)⟩
  intro s u e
  obtain ⟨a,_,t,i,rfl⟩ := (image _ _ _).mp e
  exact (of_decide_eq_true (s _ t)).2 i

theorem pull_standard (m : W) (F : W → Bool) : standard m (pull m F) :=
  fun _ t => (of_decide_eq_true t).1

theorem recover_exact (std : standard m D) : pull m (push m D)=D := by
  funext a
  apply Bool.eq_iff_iff.mpr
  rw [pull,decide_eq_true_iff]
  constructor
  · rintro ⟨q,h⟩
    obtain ⟨v,r,t,i,e⟩ := (image _ _ _).mp (h false)
    rw [←(unique_preimage r q e).1];exact t
  exact fun t => ⟨std a t,fun i => (image _ _ _).mpr ⟨a,std a t,t,i,rfl⟩⟩

def trim (m : W) (F : W → Bool) := push m (pull m F)
theorem maximal (m : W) (F : W → Bool) :
    sub (trim m F) F ∧ trim m (trim m F)=trim m F ∧
    ∀ D, standard m D → sub (push m D) F → sub (push m D) (trim m F) := by
  refine ⟨(adjoint (pull_standard _ _) _).mpr (fun _ t => t),?_,?_⟩
  · rw [trim,trim,recover_exact (pull_standard _ _)]
  intro D s h
  apply (adjoint s _).mpr
  rw [trim,recover_exact (pull_standard _ _)];exact (adjoint s _).mp h
end
end KnotRoundTrip.Next.Twin
