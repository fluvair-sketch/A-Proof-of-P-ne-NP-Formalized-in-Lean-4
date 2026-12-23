import StaticGate
import PinnedDiagonal

/-! For any input CNF, not just one of width three, the fixed guard
sets the start of each Tseitin chain to true. The auxiliary variables
can thus all stay false on the diagonal. -/
namespace BarrierRoundTrip.Static
open Complexity Complexity.SAT
open Pinned (exact3 gated counter guardLit units inner translate easy switch alternate)
open Weave.OddCube (Corner origin)
open PanelFormula (candidate)
open TapeCuts (fits possible value)
open PNP.PrefixLanguage (Live)

private theorem first_true (α : TotalAssignment) (j : ℕ) (l : Lit) (c : Clause)
    (on : Lit.evalTotal α l = true) (off : ∀ v ≥ j, α v = false) :
    CNF.evalTotal α (Clause.to3CNF j (l::c)) = true := by
  match c with
  | [] | [_] | [_,_] =>
    rw [Clause.to3CNF]
    simp [CNF.evalTotal,Clause.evalTotal,on]
  | a::b::d::more =>
    rw [Clause.to3CNF]
    have neg : Lit.evalTotal α (Lit.negVar j) = true := by
      rw [Lit.evalTotal_negVar_internal,off j le_rfl];rfl
    have tail := first_true α (j+1) (Lit.negVar j) (b::d::more) neg
      (fun v le => off v (by omega))
    change (Clause.evalTotal α [l,a,Lit.pos j] && CNF.evalTotal α _) = true
    rw [tail]
    simp [Clause.evalTotal,on]
termination_by c.length

private theorem all_true (α : TotalAssignment) (φ : CNF) (j : ℕ)
    (on : ∀ c ∈ φ, ∃ l ls, c = l :: ls ∧ Lit.evalTotal α l = true)
    (off : ∀ v ≥ j, α v = false) :
    CNF.evalTotal α (CNF.to3Aux j φ).1 = true := by
  induction φ generalizing j with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨l,ls,rfl,ok⟩ := on c List.mem_cons_self
    rw [CNF.to3Aux]
    dsimp only
    rw [Pinned.eval_append,first_true α j _ _ ok off,Bool.true_and]
    exact ih _ (fun d hd => on d (List.mem_cons_of_mem _ hd)) (fun v le => off v (by omega))

theorem diagonal (φ : CNF) (a : W) (small : a.length ≤ φ.encode.length) :
    ThreeSAT.Witness (formula φ a.length).encode (easy ++ a) := by
  have len : (easy ++ a).length = 8+a.length := by rw [List.length_append,Pinned.easy_length]
  refine ⟨⟨_,rfl,len.trans_le (long φ a.length),?_⟩,
    (ThreeSAT.Syntax.encode_mem_language_iff _).mpr (three φ a.length)⟩
  rw [← CNF.evalTotal_get_internal,eval]
  apply all_true
  · intro c hc
    rcases List.mem_append.mp hc with old | body
    · simp only [units,List.mem_cons,List.not_mem_nil,or_false] at old
      rcases old with rfl | rfl | rfl <;> exact ⟨_,_,rfl,rfl⟩
    · rcases List.mem_append.mp body with src | last
      · obtain ⟨d,_,rfl⟩ := List.mem_map.mp src
        exact ⟨_,_,rfl,rfl⟩
      · rw [List.mem_singleton.mp last]
        exact ⟨_,_,rfl,rfl⟩
  · intro j bound
    have cap := counter_room φ
    exact Assignment.get_of_length_le (by omega)

private theorem respects (p a t : W) (len : p.length=8) :
    fits a (Pinned.rest (Assignment.get ((p++a)++t))) := by
  intro i hi
  rw [Pinned.rest,Assignment.get,List.append_assoc,List.getElem?_append_right (by omega),
    show i+8-p.length=i by omega,List.getElem?_append_left hi]
  rfl

theorem necessary (φ : CNF) (p a : W) (len : p.length=8)
    (ok : Live (formula φ a.length).encode (p ++ a)) :
    ∃ t : W, let α := Assignment.get ((p++a)++t)
             α 0 = true ∧ α 2 = true ∧ α 4 = false ∧ (α 6 = true ∨ possible φ a) := by
  obtain ⟨w,⟨⟨ψ,e,_,hit⟩,_⟩,t,rfl⟩ := ok
  have same := CNF.encode_injective e
  subst ψ
  rw [← CNF.evalTotal_get_internal,eval] at hit
  have pre := CNF.evalTotal_to3Aux_sound_internal _ (counter φ) (gated φ) hit
  obtain ⟨u,v,b,d⟩ := (Pinned.semantics _ φ).mp pre
  exact ⟨t,u,v,b,d.imp_right (fun yes => ⟨_,respects p a t len,yes⟩)⟩

private theorem realize (φ : CNF) (m : ℕ) (p : W) (size : p.length=8+m)
    (α : TotalAssignment) (agree : ∀ i < p.length, α i = Assignment.get p i)
    (sat : CNF.evalTotal α (formula φ m) = true) : Live (formula φ m).encode p := by
  let N := (formula φ m).encode.length+1
  have cap : p.length ≤ N := size.trans_le (long φ m)
  let w := Assignment.ofFn N α
  have len : w.length = N := Assignment.ofFn_length _ _
  have pre : p <+: w := by
    rw [List.prefix_iff_eq_take]
    apply List.ext_getElem
    · rw [List.length_take,len,min_eq_left cap]
    · intro i hi hj
      rw [List.getElem_take]
      have atI := agree i hi
      rw [Assignment.get,List.getElem?_eq_getElem hi,Option.getD_some] at atI
      have read : Assignment.get w i = α i := Assignment.ofFn_get _ (hi.trans_le cap)
      rw [Assignment.get,List.getElem?_eq_getElem (by omega),Option.getD_some] at read
      exact (read.trans atI).symm
  have hit : CNF.eval w (formula φ m) = true := by
    rw [← CNF.evalTotal_get_internal,← sat]
    apply CNF.evalTotal_eq_of_agree_internal
    intro c mem l e
    apply Assignment.ofFn_get
    exact Nat.lt_succ_of_le (((Clause.var_le_maxVar e).trans
      (CNF.clause_maxVar_le_maxVar mem)).trans (CNF.maxVar_le_encode_length _))
  exact ⟨w,⟨⟨_,rfl,len.le,hit⟩,(ThreeSAT.Syntax.encode_mem_language_iff _).mpr
    (three φ m)⟩,pre⟩

theorem reopened (φ : CNF) (a : W) (small : a.length ≤ φ.encode.length)
    (sat : possible φ a) : Live (formula φ a.length).encode (candidate switch ++ a) := by
  obtain ⟨β,fixAddr,hit⟩ := sat
  let p := candidate switch
  let α := fun i => if i < 8 then Assignment.get p i else β (i-8)
  have same : Pinned.rest α = β := by funext i;simp [Pinned.rest,α]
  have pre : CNF.evalTotal α (gated φ) = true :=
    (Pinned.semantics α φ).mpr ⟨rfl,rfl,rfl,Or.inr (by rw [same];exact hit)⟩
  obtain ⟨γ,agree,yes⟩ := CNF.exists_evalTotal_to3Aux_internal _ _ α (Pinned.fresh φ) pre
  have len : p.length=8 := rfl
  have la : (p++a).length = 8+a.length := by rw [List.length_append,len]
  apply realize φ _ _ la γ
  · intro i bound
    have cap := counter_room φ
    rw [agree i (by omega)]
    unfold α
    by_cases low : i < 8
    · rw [ite_eq_left low,Assignment.get,Assignment.get,
        List.getElem?_append_left (low.trans_eq len.symm)]
    · rw [ite_eq_right low,fixAddr _ (by omega),Assignment.get,
        List.getElem?_append_right (by omega),len]
      rfl
  · rw [eval];exact yes

end BarrierRoundTrip.Static
#print axioms BarrierRoundTrip.Static.diagonal
#print axioms BarrierRoundTrip.Static.necessary
#print axioms BarrierRoundTrip.Static.reopened
