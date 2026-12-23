import OwnExpandMachine

/-! The prefix phase writes exactly delimit x and the first padding
bit. At the boundary the original input head is at position |x|. -/
namespace CoastlineQ.Own.Expand
open Complexity Complexity.TM
open Pace (raw ready parked)
open scoped Classical
noncomputable section

variable (c : ℕ)
def scan (x p : List Bool) :=
  cfg (c:=c) .scan (tape x (p.length+1)) (pairReg false 0) (pen (front p))

def count (x : List Bool) (p : ℕ) (b : Bool) (r : Fin (c+1)) (m : ℕ) :=
  cfg (c:=c) (.count b r) (tape x p) (pairReg b m) (pen (zeros x m))

theorem initial (x : List Bool) :
    (printer c).step ((printer c).initCfg x)=some (scan c x []) := by
  change (printer c).step (cfg (c:=c) .boot (raw x) (fun _ => Tape.init []) (Tape.init []))=_
  rw [tick]
  · rw [scan,←nilReg]
    rfl
  intro h; cases h

theorem letter (p s : List Bool) (b : Bool) :
    (tape (p++b::s) (p.length+1)).read=Γ.ofBool b := by
  change (raw (p++b::s)).cells (p.length+1)=_
  rw [raw,Tape.init_ofBool_cells_lt _ _ (by simp)]
  simp

theorem two (p s : List Bool) (b : Bool) :
    (printer c).reachesIn 2 (scan c (p++b::s) p) (scan c (p++b::s) (p++[b])) := by
  let mid := cfg (c:=c) .again (tape (p++b::s) (p.length+1)) (pairReg false 0)
    (pen (front p++[b]))
  have no : Γ.ofBool b≠Γ.blank := by cases b <;> decide
  have a : (printer c).step (scan c (p++b::s) p)=some mid := by
    rw [scan,tick]
    · simp only [rule,letter,no,ite_false,effect,steady,rest,copy_bit,append,mid]
    intro e;cases e
  have d : (printer c).step mid=some (scan c (p++b::s) (p++[b])) := by
    unfold mid
    rw [tick]
    · simp only [rule,letter,effect,progress,rest,copy_bit,append,scan,List.length_append,
        List.length_singleton,front,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,
        List.append_nil,List.append_assoc,List.singleton_append]
    intro e;cases e
  exact .step a (.step d .zero)

theorem letters (p s : List Bool) :
    (printer c).reachesIn (2*s.length) (scan c (p++s) p) (scan c (p++s) (p++s)) := by
  induction s generalizing p with
  | nil => simp only [List.append_nil,List.length_nil,Nat.mul_zero]; exact .zero
  | cons b s ih =>
    have h := ih (p++[b])
    rw [List.append_assoc,List.singleton_append] at h
    rw [List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact (printer c).reachesIn_trans (two c p s b) h

theorem endHeader (x : List Bool) :
    (printer c).reachesIn 3 (scan c x x) (count c x x.length false 0 1) := by
  let mid := cfg (c:=c) .sep (tape x (x.length+1)) (pairReg false 0)
    (pen (front x++[false]))
  let tail := cfg (c:=c) .seed (tape x (x.length+1)) (pairReg false 0)
    (pen (delimit x))
  have blank : (tape x (x.length+1)).read=Γ.blank := Tape.init_ofBool_cells_ge x _ le_rfl
  have a : (printer c).step (scan c x x)=some mid := by
    rw [scan,tick]
    · simp only [rule,blank,ite_true,effect,steady,rest,append,mid]
    intro e;cases e
  have d : (printer c).step mid=some tail := by
    unfold mid
    rw [tick]
    · simp only [rule,effect,steady,rest,append,tail,List.append_assoc]
      rfl
    intro e;cases e
  have e : (printer c).step tail=some (count c x x.length false 0 1) := by
    unfold tail
    rw [tick]
    · simp only [rule,effect,retreat,append,count,pairReg,both,tall_hold,tall_more]
      rfl
    intro bad; cases bad
  exact .step a (.step d (.step e .zero))

theorem header (x : List Bool) :
    (printer c).reachesIn (2*x.length+4) ((printer c).initCfg x)
      (count c x x.length false 0 1) :=
  .step (initial c x) ((printer c).reachesIn_trans (letters c [] x) (endHeader c x))

end
end CoastlineQ.Own.Expand
#print axioms CoastlineQ.Own.Expand.header
