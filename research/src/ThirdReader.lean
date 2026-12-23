import ThirdRun
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod

/-! A control TM with no work tapes and one retained Boolean.
The counters are fixed in the finite control. It moves right, latches
the bit at p, and on reading r writes the NAND to the first output
cell and stops. It is total even on words shorter than r. -/
namespace Elevator.Third.Reader
open Complexity
abbrev Q (r : ℕ) := Option (Fin (r+1) × Bool)
def digit (g : Γ) := decide (g=Γ.one)
def save (p i : ℕ) (b : Bool) (s : Γ) := if i=p then digit s else b
def advance (p r : ℕ) (q : Q r) (s : Γ) : Q r :=
  match q with
  | none => none
  | some (i,b) =>
    if h : i.val<r then some (⟨i.val+1,Nat.succ_lt_succ h⟩,save p i.val b s) else none
def emit (r : ℕ) (q : Q r) (s : Γ) : Γw :=
  match q with
  | none => Γw.blank
  | some (i,b) => if i.val<r then Γw.blank else Γw.ofBool (!(b && digit s))

def writeDir (o : Γ) := if o=Γ.start then Dir3.right else Dir3.stay

def machine (p r : ℕ) : TM 0 where
  Q := Q r
  qstart := some (⟨0,Nat.succ_pos _⟩,false)
  qhalt := none
  δ := fun q s _ o =>
    (advance p r q s,fun _ => Γw.blank,emit r q s,Dir3.right,fun _ => Dir3.right,writeDir o)
  δ_right_of_start := fun _ _ _ _ =>
    ⟨fun _ => rfl,fun _ _ => rfl,fun h => ite_eq_left h⟩

def outTape (i : ℕ) : Tape := ⟨if i=0 then 0 else 1,(Tape.init []).cells⟩
def data (x : Bits) (p : ℕ) := digit (tape x p)
def kept (p : ℕ) (x : Bits) (i : ℕ) := if p<i then data x p else false

def cfg (p r : ℕ) (x : Bits) (i : ℕ) (le : i≤r) : Cfg 0 (machine p r).Q where
  state := (some (⟨i,Nat.lt_succ_of_le le⟩,kept p x i) : Q r)
  input := ⟨i,tape x⟩
  work := fun _ => Tape.init []
  output := outTape i

theorem idle (i : ℕ) :
    (outTape i).writeAndMove Γw.blank (writeDir (outTape i).read)=outTape (i+1) := by
  cases i with
  | zero => rfl
  | succ i =>
    apply Tape.ext
    · rfl
    · funext j
      rw [Tape.writeAndMove,Tape.move_cells]
      have h : (outTape (i+1)).head=1 := rfl
      rw [Tape.write,ite_eq_right (show (outTape (i+1)).head≠0 by rw [h];decide)]
      change Function.update (Tape.init []).cells 1 Γ.blank j=(Tape.init []).cells j
      by_cases p : j=1
      · subst j;rw [Function.update_self];rfl
      · exact Function.update_of_ne p _ _

theorem keeps (p i : ℕ) (x : Bits) :
    save p i (kept p x i) (tape x i)=kept p x (i+1) := by
  by_cases e : i=p
  · subst i;simp [save,kept,data]
  · have eq : p<i+1 ↔ p<i := by omega
    simp [save,kept,e,eq]

variable {p r i : ℕ} (x : Bits)

theorem step (p : ℕ) (l : i<r) :
    (machine p r).step (cfg p r x i l.le)=some (cfg p r x (i+1) l) := by
  rw [TM.step,ite_eq_right (show (cfg p r x i l.le).state≠(machine p r).qhalt by
    simp only [cfg,machine];intro h;cases h)]
  apply congrArg some
  refine Cfg.ext ?_ ?_ ?_ ?_
  · change advance p r (some (⟨i,Nat.lt_succ_of_le l.le⟩,kept p x i)) (tape x i)=
      some (⟨i+1,Nat.succ_lt_succ l⟩,kept p x (i+1))
    simp only [advance,dite_eq_left l,keeps]
  · rfl
  · exact funext fun a => Fin.elim0 a
  · change (outTape i).writeAndMove (emit r (some (⟨i,Nat.lt_succ_of_le l.le⟩,kept p x i)) (tape x i))
      (writeDir (outTape i).read)=outTape (i+1)
    rw [emit,ite_eq_left l]
    exact idle _

theorem trace (p : ℕ) (l : i≤r) :
    (machine p r).reachesIn i ((machine p r).initCfg x) (cfg p r x i l) := by
  induction i with
  | zero => exact .zero
  | succ i ih => exact TM.reachesIn_snoc (ih (Nat.le_of_succ_le l)) (step x p l)

theorem point (p : ℕ) (l : i≤r) :
    run (machine p r) x i=cfg p r x i l := sim (machine p r) (trace x p l)

theorem physical (p : ℕ) (l : i≤r) : pos (machine p r) x i=i ∧
    read (machine p r) x i=tape x i ∧ ¬(machine p r).halted (run (machine p r) x i) := by
  rw [read_at,pos,point x p l]
  exact ⟨rfl,rfl,by intro h;cases h⟩

theorem memory (e : p<i) (l : i≤r) :
    (run (machine p r) x i).state=(some (⟨i,Nat.lt_succ_of_le l⟩,data x p) : Q r) := by
  rw [point x p l];simp only [cfg,kept,ite_eq_left e];rfl

end Elevator.Third.Reader
#print axioms Elevator.Third.Reader.trace
#print axioms Elevator.Third.Reader.memory
