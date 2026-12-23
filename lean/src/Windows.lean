import QuotientWalk
import OddTrace

/-!
# Every bounded odd return can be excluded uniformly

This proof uses the word of action labels, not a bound on the number of
states. Representatives of one name need not be the same vertex.
-/
namespace Windows
open QuotientWalk OddTrace
variable {X Y : Type} (M : Machine X)

abbrev Scan := List Bool → Bool → Bool

def scan (r : ℕ) (x : X) : Scan := fun w a =>
  if w.length ≤ r then M.solo a (run M.J x w) else false

def name (W : X → Y) (r : ℕ) (x : X) := (W x,scan M r x)

theorem follows {W : X → Y} {r : ℕ} {u v : Y × Scan} {w : List Bool}
    (p : Walk M (name M W r) u w v) (x : X) (atX : name M W r x = u)
    (witness : List Bool) (bound : w.length + witness.length ≤ r) (a : Bool) :
    M.solo a (run M.J (run M.J x w) witness) = v.2 witness a := by
  induction p generalizing x witness with
  | stay y =>
    rw [← atX]
    change M.solo a (run M.J x witness) = scan M r x witness a
    exact (ite_eq_left (by simpa using bound : witness.length ≤ r)).symm
  | @step y b tail z _ ih =>
    have shorter : tail.length+witness.length ≤ r := by simp only [List.length_cons] at bound;omega
    have eq := congrFun (congrFun (congrArg Prod.snd atX) (b::(tail++witness))) a
    have fits : (b::(tail++witness)).length ≤ r := by simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using bound
    simp only [name,scan,ite_eq_left fits,run,List.foldl_cons,List.foldl_append] at eq
    exact eq.trans (ih (M.J b y) rfl witness shorter)

theorem long {W : X → Y} {r : ℕ} {u : Y × Scan} {w : List Bool}
    (p : Walk M (name M W r) u w u) (odd : w.length%2=1) : r < 2*w.length := by
  have nonempty {s t : Y × Scan} {xs} (p : Walk M (name M W r) s xs t) (ne : xs ≠ []) :
      ∃ x, name M W r x = s := by
    cases p with
    | stay => contradiction
    | step x => exact ⟨x,rfl⟩
  obtain ⟨x,eq⟩ := nonempty p (by intro h; rw [h] at odd;cases odd)
  obtain ⟨t,len,b,ne⟩ := OddTrace.separates M.J M.inv M.solo M.shade x w odd
  by_contra low
  have h := follows M p x eq t (by omega) b
  rw [← eq] at h
  change M.solo b (run M.J (run M.J x w) t) = scan M r x t b at h
  rw [scan,ite_eq_left (by omega)] at h
  exact ne h.symm

/-- Physical closed walks never have odd length. No global choice was
assumed; the two single-action colorings suffice to exclude a stabilizer. -/
theorem physical (x : X) (w : List Bool) (e : run M.J x w = x) : w.length % 2 = 0 := by
  by_contra diff
  obtain ⟨t,_,b,ne⟩ := OddTrace.separates M.J M.inv M.solo M.shade x w (by omega)
  exact ne (by rw [e])

/-- Extra observation cannot create a need for a different coloring. -/
theorem more {W : X → Y} (r : ℕ) (h : Bicolor M W) : Bicolor M (name M W r) := by
  obtain ⟨d,hd⟩ := h
  exact ⟨fun v => d v.1,hd⟩
end Windows
