import OwnCubeExtract

/-! Explicit public K15 representation of the original Q, using
the actual code c at the outer address and an ordinary native row
at the inner address. The only varying cell is the diagonal hole k.
It is filled precisely by the existence of a failing row. -/
namespace CoastlineQ.Own.Cube.Public
open Complexity
open KnotRoundTrip.Next
open Feedback.Native
open Weave.OddCube Weave.Cauchy
open FinalWeave.Kernel
open BarrierRoundTrip ThreeBarriers
open scoped Classical
noncomputable section

variable (k : Corner) {q : Polynomial ℕ}

def rules : UniformStack.Rules := fun i j =>
  if i=j then (if i=k then Shore.bodyᶜ else ∅) else Set.univ

def matrix (q : Polynomial ℕ) (p c : W) : Panel :=
  UniformStack.cells q (rules k) (pair p c)

def hole (p c : W) := ¬ (p∈Shore.dom ∧ Coast.Good Shore.body Shore.width p c)

theorem public_rules : UniformStack.publicRules (rules k) := by
  obtain ⟨_,h⟩ := Shore.contract
  intro i j
  unfold rules
  split
  · split
    · exact P_compl h.cheap
    exact (FPPred.const False).mem_P
  exact (FPPred.const True).mem_P

theorem bad (contract : Coast.Contract Shore.dom Shore.body Shore.width q) (p c : W) :
    pair p c ∈ polyExistsLang q Shore.bodyᶜ ↔ hole p c := by
  rw [hole,←Coast.packet contract]
  simp only [CoastlineQ.Pass,mem_polyExistsLang]
  push Not
  rfl

theorem form (contract : Coast.Contract Shore.dom Shore.body Shore.width q) (p c : W) :
    matrix k q p c =
      if hole p c then overlay (pass id) (pulse (k,k)) else pass id := by
  have off : pair p c∉polyExistsLang q (∅ : Language) := by
    rintro ⟨_,_,bad⟩
    exact bad
  have on : pair p c∈polyExistsLang q (Set.univ : Language) :=
    ⟨[],Nat.zero_le _,Set.mem_univ _⟩
  funext i j
  by_cases same : i=j
  · subst j
    by_cases e : i=k
    · subst i
      by_cases hit : hole p c
      · simp [matrix,UniformStack.cells,rules,(bad contract p c).mpr hit,hit,overlay,pulse,
          pass,bitXor]
      have no := mt (bad contract p c).mp hit
      simp [matrix,UniformStack.cells,rules,no,hit,pass]
    by_cases hit : hole p c <;> simp [matrix,UniformStack.cells,rules,off,e,hit,overlay,pulse,
      pass,bitXor]
  have none : pulse (k,k) i j=false := by
    by_cases e : j=k
    · subst j;simp [pulse,same]
    simp [pulse,e]
  by_cases hit : hole p c <;> simp [matrix,UniformStack.cells,rules,same,on,hit,overlay,
    none,pass,bitXor]

theorem altered : SecondExchange.total K15Code.f (overlay (pass id) (pulse (k,k)))≠1 := by
  intro yes
  have fail := neutral yes
  rw [linear,neutral (same_kernel id).1,toggle] at fail
  contradiction

theorem exact (contract : Coast.Contract Shore.dom Shore.body Shore.width q) (p c : W) :
    SecondExchange.total K15Code.f (matrix k q p c)=1 ↔
      p∈Shore.dom ∧ Coast.Good Shore.body Shore.width p c := by
  rw [form k contract]
  by_cases h : hole p c
  · rw [ite_eq_left h]
    exact iff_of_false (altered k) h
  rw [ite_eq_right h]
  exact iff_of_true (same_kernel id).1 (not_not.mp h)

theorem eligible (contract : Coast.Contract Shore.dom Shore.body Shore.width q) (p c : W)
    (fee : c.length≤p.length^3) :
    SecondExchange.total K15Code.f (matrix k q p c)=1 ↔
      Coast.Eligible Shore.dom Shore.body Shore.width p c :=
  (exact k contract p c).trans ⟨fun h => ⟨h.1,fee,h.2⟩,fun h => ⟨h.1,h.2.2⟩⟩

theorem original (contract : Coast.Contract Shore.dom Shore.body Shore.width q) (p : W) :
    p∈Shore.Q ↔ ∃ c : W, c.length≤p.length^3 ∧ SecondExchange.total K15Code.f (matrix k q p c)=1 := by
  rw [Shore.original]
  constructor
  · rintro ⟨v,c,l,h⟩
    exact ⟨c,l,(exact k contract p c).mpr ⟨v,h⟩⟩
  rintro ⟨c,l,h⟩
  obtain ⟨v,g⟩ := (exact k contract _ _).mp h
  exact ⟨v,c,l,g⟩

theorem explicit (contract : Coast.Contract Shore.dom Shore.body Shore.width q) (p : W) :
    p∈Shore.Q ↔ Stack.accepts K15Code.f (Stack.explicit (Polynomial.X^3) q (rules k) p) := by
  rw [Stack.explicit_iff,original k contract]
  simp only [UniformStack.lang,Set.mem_ofPred_eq,Polynomial.eval_pow,Polynomial.eval_X,matrix,
    same_fold]

theorem level : ThreeBarriers.PublicForm Shore.Q ∧ Shore.Q∈SigmaP 2 := by
  obtain ⟨q,h⟩ := Shore.contract
  have form : ThreeBarriers.PublicForm Shore.Q :=
    ⟨Polynomial.X^3,q,rules origin,public_rules origin,explicit origin h⟩
  exact ⟨form,(explicit_level _).mp form⟩

end
end CoastlineQ.Own.Cube.Public
#print axioms CoastlineQ.Own.Cube.Public.form
#print axioms CoastlineQ.Own.Cube.Public.eligible
#print axioms CoastlineQ.Own.Cube.Public.explicit
#print axioms CoastlineQ.Own.Cube.Public.level
