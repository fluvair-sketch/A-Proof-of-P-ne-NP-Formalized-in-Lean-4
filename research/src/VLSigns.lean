import VLIntegerObs
import VLPolyTable

/-!
An integer isolation functional on words of the original length.
Replace each clause by a same-length tautology, or by the clause
whose unique falsifying local assignment is the given pattern.
The difference is its local equality indicator.
-/
namespace VerifierLift.Zeta
noncomputable section
open scoped Classical
open Complexity Complexity.SAT
open Source (Word)
open Area (used)

def taut (c : Clause) : Clause :=
  [⟨true,0⟩,⟨false,0⟩,⟨true,(c.map Lit.var).sum⟩]

def opp (p : ℕ → Bool) (c : Clause) : Clause :=
  c.map fun l => ⟨!(p l.var),l.var⟩

def fixes (w : Word) (p : ℕ → Bool) (c : Clause) :=
  ∀ l ∈ c, Assignment.get w l.var = p l.var

def agrees (w : Word) (p : ℕ → Bool) (φ : CNF) :=
  ∀ i ∈ used φ, Assignment.get w i = p i

theorem taut_ok (c : Clause) (w : Word) : Clause.eval w (taut c) = true := by
  simp only [Clause.eval,taut,List.any_cons,Lit.eval]
  cases Assignment.get w 0 <;> simp

theorem opp_iff (c : Clause) (p : ℕ → Bool) (w : Word) :
    Clause.eval w (opp p c) = true ↔ ¬ fixes w p c := by
  simp only [Clause.eval,List.any_eq_true,opp,List.mem_map,fixes,not_forall]
  constructor
  · rintro ⟨_,⟨l,mem,rfl⟩,ok⟩
    refine ⟨l,mem,?_⟩
    intro same
    simp only [Lit.eval,same] at ok
    cases p l.var <;> simp_all
  · rintro ⟨l,mem,ne⟩
    refine ⟨_,⟨l,mem,rfl⟩,?_⟩
    simp only [Lit.eval]
    cases h : p l.var <;> cases g : Assignment.get w l.var <;> simp_all

theorem lengths {c : Clause} (h : c.length=3) (p : ℕ → Bool) :
    (taut c).encode.length = c.encode.length ∧ (opp p c).encode.length = c.encode.length := by
  rcases c with _|⟨a,_|⟨b,_|⟨d,_|⟨e,t⟩⟩⟩⟩ <;> simp at h
  simp only [taut,opp,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
    Clause.length_encode,List.foldr_cons,List.foldr_nil,Lit.encodeRaw_length]
  constructor <;> omega

theorem agrees_cons (w : Word) (p : ℕ → Bool) (c : Clause) (φ : CNF) :
    agrees w p (c::φ) ↔ fixes w p c ∧ agrees w p φ := by
  simp [agrees,used,fixes,List.flatten_cons,List.map_append,or_imp,forall_and]

def isolate (p : ℕ → Bool) : CNF → Obs CNF
  | [] => Obs.point []
  | c::φ =>
    let prior := isolate p φ
    (prior.along (fun ψ => taut c :: ψ)).diff (prior.along (fun ψ => opp p c :: ψ))

theorem isize (p : ℕ → Bool) (φ : CNF) : (isolate p φ).mass = 2^φ.length := by
  induction φ with
  | nil => rfl
  | cons c φ ih =>
    change (isolate p φ).mass + (isolate p φ).mass = 2^((c::φ).length)
    rw [ih,List.length_cons,pow_succ,mul_two]

set_option maxHeartbeats 900000 in
theorem isolate_act (p : ℕ → Bool) (w : Word) {φ : CNF} (legal : φ.Is3CNF)
    (f : CNF → ℝ) (k : ℝ)
    (spec : ∀ ψ : CNF, ψ.Is3CNF → ψ.encode.length = φ.encode.length →
      f ψ = if CNF.eval w ψ = true then k else 0) :
    (isolate p φ).fn f = if agrees w p φ then k else 0 := by
  induction φ generalizing f k with
  | nil =>
    rw [isolate,Obs.at_point,spec [] (by simp) rfl]
    simp [agrees,used]
  | cons c φ ih =>
    obtain ⟨hc,ht⟩ := CNF.is3CNF_cons.mp legal
    have call (d : Clause) (hd : d.length=3) (ed : d.encode.length = c.encode.length) :
        (isolate p φ).fn (fun ψ => f (d::ψ)) =
        if agrees w p φ then (if Clause.eval w d = true then k else 0) else 0 := by
      apply ih ht
      intro ψ hψ eq
      have same : (CNF.encode (d::ψ)).length = (CNF.encode (c::φ)).length := by
        simp only [CNF.encode_cons,List.length_append,ed,eq]
      have h := spec _ (CNF.is3CNF_cons.mpr ⟨hd,hψ⟩) same
      rw [h,CNF.eval_cons]
      cases Clause.eval w d <;> cases CNF.eval w ψ <;> simp
    dsimp only [isolate]
    rw [Obs.at_diff,Obs.at_along,Obs.at_along,call _ rfl (lengths hc p).1,
      call _ (by simpa [opp] using hc) (lengths hc p).2,agrees_cons]
    by_cases fixed : fixes w p c <;> by_cases rest : agrees w p φ <;>
      simp [taut_ok,opp_iff,fixed,rest]

end
end VerifierLift.Zeta
