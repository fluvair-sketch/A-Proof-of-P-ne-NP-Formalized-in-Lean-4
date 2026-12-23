import ExpoSweep
import Complexitylib.Models.TuringMachine.UTM.Diagonal

/-! The exact initialization and terminal conventions demanded by
the same eight-tape universal diagonalizer used by Complexitylib. -/
namespace KnotRoundTrip.Next.Expo
open Complexity
open Complexity.TM (regCells regTape regCells_one regCells_blank)
open Tally (Act safe apply preserve)
open scoped Classical
noncomputable section

def limit (n : ℕ) := 2^n

theorem pinned : TM.ClockWitness machine 5 limit := by
  intro x w h c b i l o u
  obtain ⟨inputs,k,t,v,g,e⟩ := u
  subst l
  have ih : i=input x 1 := Tape.ext k inputs
  subst i
  have on : o.read≠Γ.start := by rw [Tape.read,v];exact e 1 le_rfl
  let f : Frame := ⟨w,o,fun i => (h i).2,on⟩
  have startState : ({state:=machine.qstart,input:=input x 1,work:=w,output:=o} :
      Cfg 8 machine.Q)=line f x .seed 1 0 := by
    have same : assign w (regTape 0) (regTape 0)=w := by
      rw [TM.Tape.init_move_right_eq_regT_zero] at c b
      funext j
      by_cases l : j=5
      · subst j;simp [assign,c]
      by_cases m : j=6
      · subst j;simp [assign,b]
      simp [assign,l,m]
    change _=Cfg.mk Mode.seed (input x 1) (assign w (regTape 0) (regTape 0)) o
    rw [same]
  refine ⟨line f x .done 1 (2^x.length),elapsed x.length,bound _,?_,rfl,
    rfl,rfl,?_,?_,v,g,e⟩
  · rw [startState];exact count f x
  · intro j ne
    change assign w (regTape 0) (regTape (2^x.length)) j=w j
    by_cases a : j=5
    · subst j;rw [TM.Tape.init_move_right_eq_regT_zero] at c;simp [assign,c]
    simp [assign,a,ne]
  change assign w (regTape 0) (regTape (2^x.length)) 6=regTape (2^x.length)
  simp [assign]

theorem constructible : TM.ClockConstructible (fun n => 2^n) :=
  TM.clockConstructible_iff.mpr ⟨machine,5,pinned⟩

end
end KnotRoundTrip.Next.Expo
