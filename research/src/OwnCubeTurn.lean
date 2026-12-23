import OwnCubeOrient

/-! Seven retained checks and one actual returned row. The eighth
column is evaluated on the code issued at the normalized positive
endpoint of a dependency. Each crossing is detected by the old
K15 predicate on a single paid code. The negative endpoint supplies
a different code with the opposite verdict on these very checks. -/
namespace CoastlineQ.Own.Cube.Orient
open KnotRoundTrip.Next Feedback.Native
open Weave.OddCube Weave.Cauchy
open FinalWeave.Cube FinalWeave.Kernel
open scoped Classical
noncomputable section

variable {p : W} {a d : W → W} {S : List W} {T : Finset W}
  (u : Feedback.Native.Ring (Shore.width p) a d) (g : Fin (Shore.width p) → Bool)
  (i : Fin u.n) (held : Corner → W)

def checks (j : Corner) := if j = origin then check u g i false else held j

def panel (bit : Bool) : Panel :=
  single (fun j => decide (demand p (code u g i bit) (checks u g i held j)))

def basis : Panel := single (fun _ => true)

theorem clean : SecondExchange.total K15Code.f basis=1 :=
  (single_test _).mpr fun _ => rfl

theorem in_set (good : Strong p S a d) (known : ∀ j, held j∈S) (sub : S.toFinset⊆T)
    (core : Core p T) : ∀ j, checks u g i held j∈T := by
  intro j
  rw [checks]
  split
  · exact all_cores core (actual u g i good false).1
  exact sub (List.mem_toFinset.mpr (known j))

theorem different_checks (good : Strong p S a d) (known : ∀ j, held j∈S)
    (inj : Function.Injective held) : Function.Injective (checks u g i held) := by
  have out := (actual u g i good false).2
  intro j k eq
  rw [checks,checks] at eq
  split at eq <;> split at eq
  · next z v => exact z.trans v.symm
  · exact (out (eq.symm ▸ known k)).elim
  · exact (out (eq ▸ known j)).elim
  exact inj eq

theorem load (good : Strong p S a d) (known : ∀ j, held j∈S) (bit : Bool) :
    SecondExchange.total K15Code.f (panel u g i held bit)=1 ↔
      demand p (code u g i bit) (check u g i false) := by
  rw [panel,single_test]
  constructor
  · intro all
    simpa [checks] using all origin
  intro hit j
  apply decide_eq_true
  rw [checks]
  split
  · exact hit
  exact (pair u g i good bit).1.2 _ (known j)

theorem read (good : Strong p S a d) (known : ∀ j, held j∈S) :
    (SecondExchange.total K15Code.f (panel u g i held true)=1 ↔ ¬fault u g i) ∧
    (SecondExchange.total K15Code.f (panel u g i held false)=1 ↔ fault u g i) := by
  rw [load u g i held good known,load u g i held good known]
  have c := crossing u g i good
  exact ⟨not_not.symm.trans (not_congr c.1),
    not_not.symm.trans ((not_congr c.2).trans not_not)⟩

theorem native_bit (good : Strong p S a d) (known : ∀ j, held j∈S) :
    panel u g i held true =
      if fault u g i then overlay basis (pulse (origin,origin)) else basis := by
  funext l j
  have value (j : Corner) (diff : j≠origin) :
      demand p (code u g i true) (checks u g i held j) := by
    rw [checks,ite_eq_right diff]
    exact (pair u g i good true).1.2 _ (known j)
  by_cases old : j = origin
  · subst j
    have k := (crossing u g i good).1
    by_cases fire : fault u g i
    · have m := k.mpr fire
      by_cases row : l = origin <;>
        simp [panel,single,checks,fire,basis,overlay,pulse,bitXor,row,m]
    have m : demand p (code u g i true) (check u g i false) := Classical.byContradiction
      (fun e => fire (k.mp e))
    simp [panel,single,checks,fire,basis,m]
  have m := value j old
  by_cases fire : fault u g i <;> by_cases row : l = origin <;>
    simp [panel,single,fire,basis,overlay,pulse,bitXor,row,m,old]

theorem lost (good : Strong p S a d) (known : ∀ j, held j∈S) :
    ∃ i : Fin u.n, SecondExchange.total K15Code.f (panel u g i held true)≠1 ∧
      SecondExchange.total K15Code.f (panel u g i held false)=1 ∧
      code u g i true≠code u g i false := by
  obtain ⟨k,h,hit⟩ := cannot_clear u g
  let i : Fin u.n := ⟨k,h⟩
  have tested := read u g i held good known
  have no := mt tested.1.mp (not_not.mpr hit)
  have yes := tested.2.mpr hit
  refine ⟨i,no,yes,fun eq => no ?_⟩
  unfold panel at yes ⊢
  rw [eq]
  exact yes

theorem place (good : Strong p S a d) (known : ∀ j, held j∈S)
    (k : Fin u.n) : ∃ g : Fin (Shore.width p) → Bool, ∀ i : Fin u.n,
      SecondExchange.total K15Code.f (panel u g i held true)≠1 ↔ i=k := by
  obtain ⟨g,f⟩ := place_one u k k.isLt
  refine ⟨g,fun i => ?_⟩
  rw [ne_eq,(read u g i held good known).1,not_not,f i i.isLt,Fin.ext_iff]

end
end CoastlineQ.Own.Cube.Orient
#print axioms CoastlineQ.Own.Cube.Orient.native_bit
#print axioms CoastlineQ.Own.Cube.Orient.lost
#print axioms CoastlineQ.Own.Cube.Orient.place
