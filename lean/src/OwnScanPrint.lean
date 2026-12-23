import OwnScanBank

/-! Low words handle regular intervals. Full-width checks, applied
once, remove aliases from the high bits of time and all three heads. -/
namespace CoastlineQ.Own.Motion
open Complexity Complexity.TM Complexity.CircuitCode
open KnotRoundTrip.Next.Coast.Native
open Bus (Reading Calc Has)
open scoped Classical
noncomputable section

variable {D : TMDesc} {w b u p T R : ℕ} {C : RawCircuit} {F : Model D.toTM}

def short (b : ℕ) (n : ℕ) := n%2^b

def observe (F : Model D.toTM) (b u p : ℕ) (e : Window) (z : Meta D.toTM.Q)
    (x : Reading D w) :=
  inside b e.lo e.hi x →
    phaseMatch F b u p e.lo (F.color z.state) x ∧
    short b x.m.inputHead=z.inputHead ∧ short b x.m.outHead=z.outHead ∧
    offset (F.dir z.state) e.lo z.workHead (shortTime b x) (short b x.m.workHead)

theorem location (g : Common D w p R C) (l : b≤w) (d : Dir3) (a s : ℕ) :
    Calc (Bus.panel D w) C (128*(b+1))
      (fun x => offset d s a (shortTime b x) (short b x.m.workHead)) := by
  have h := Bus.work (D:=D) g.top
  have t := Bus.time (D:=D) g.top
  cases d with
  | left => exact Bus.sum_eq h t l (a+s)
  | right => exact Bus.shift_eq h t l s a
  | stay => exact (Bus.low_eq h l a).raise (by omega)

theorem render_line (g : Common D w p R C) (l : b≤w) (F : Model D.toTM)
    (u : ℕ) (e : Window) (z : Meta D.toTM.Q) :
    Calc (Bus.panel D w) C ((phaseCost D u p+170)*(b+1)) (observe F b u p e z) := by
  have a := Bus.low_eq (Bus.inp (D:=D) g.top) l z.inputHead
  have o := Bus.low_eq (Bus.out (D:=D) g.top) l z.outHead
  have m := location g l (F.dir z.state) z.workHead e.lo
  have v := (predict g l F u e.lo (F.color z.state)).and (a.and (o.and m))
  exact ((span g l e.lo e.hi).imp v).raise (by rw [Nat.add_mul];omega)

theorem line_eq {M : TM 1} {G : Model M} {s t : ℕ} {z r : Meta M.Q}
    (truth : line G s z t r) (m : Meta M.Q) :
    line G s z t m ↔ same G m r := by
  obtain ⟨a,b,c,d⟩ := truth
  unfold line same
  have h : offset (G.dir z.state) s z.workHead t m.workHead ↔ m.workHead=r.workHead := by
    cases q : G.dir z.state <;> rw [q] at d <;> simp only [offset] at * <;> omega
  rw [h,←a,←b,←c]
  tauto

theorem read_one (period : Repeats F.predict u p) (e : Window) (z : Meta D.toTM.Q)
    (x : Reading D w) (time : x.t<2^b) (heads : metaAtMost (2^b-1) x.m) :
    observe F b u p e z x ↔ (During e x.t → line F e.lo z x.t x.m) := by
  obtain ⟨i,h,o⟩ := heads
  unfold observe inside shortTime short
  rw [Nat.mod_eq_of_lt time,Nat.mod_eq_of_lt (by omega : x.m.inputHead<2^b),
    Nat.mod_eq_of_lt (by omega : x.m.outHead<2^b),Nat.mod_eq_of_lt (by omega : x.m.workHead<2^b)]
  apply imp_congr_ctx Iff.rfl
  intro l
  unfold phaseMatch shortTime line
  rw [Nat.mod_eq_of_lt time,period.decode l.1]

def schedule (F : Model D.toTM) (c : Cfg 1 D.toTM.Q) (T R b u p : ℕ)
    (E : List Window) (x : Reading D w) :=
  x.t≤T ∧ metaAtMost R x.m ∧ ∀ e∈E, observe F b u p e (ctrl D.toTM c e.lo) x

def unit (D : TMDesc) (u p : ℕ) := phaseCost D u p+171

theorem write_schedule (g : Common D w p R C) (l : b≤w) (F : Model D.toTM)
    (c : Cfg 1 D.toTM.Q) (T u : ℕ) (E : List Window) :
    Calc (Bus.panel D w) C
      (40*(w+1)+unit D u p*(b+1)*E.length)
      (schedule F c T R b u p E) := by
  have times := Bus.below (Bus.time (D:=D) g.top) (T+1)
  have inp := Bus.below (Bus.inp (D:=D) g.top) (R+1)
  have mid := Bus.below (Bus.work (D:=D) g.top) (R+1)
  have out := Bus.below (Bus.out (D:=D) g.top) (R+1)
  have h := Bus.all (P:=fun e => observe (w:=w) F b u p e (ctrl D.toTM c e.lo))
    E (fun e _ => render_line g l F u e _)
  apply (times.and ((inp.and (mid.and out)).and h)).adjust
  · have a : ((phaseCost D u p+170)*(b+1)+1)*E.length ≤ unit D u p*(b+1)*E.length := by
      apply Nat.mul_le_mul_right;unfold unit;rw [Nat.add_mul,Nat.add_mul];omega
    omega
  intro x
  simp only [schedule,metaAtMost,Bus.first,Bus.inNo,Bus.outNo,Bus.workNo,Nat.lt_succ_iff]

variable {c f : Cfg 1 D.toTM.Q} {E : List Window}

theorem read_schedule (period : Repeats F.predict u p)
    (low : T<2^b) (narrow : R<2^b)
    (path : D.toTM.reachesIn T c f) (init : marked (M:=D.toTM) c)
    (small : radius D.toTM c T R)
    (run : splits (fun j => calm F (frame D.toTM c j)) T E)
    (x : Reading D w) :
    schedule F c T R b u p E x ↔ (test F c T R).state x.t x.m := by
  have eq (l : x.t≤T) (h : metaAtMost R x.m) (e : Window) (mem : e∈E) :
      observe F b u p e (ctrl D.toTM c e.lo) x ↔
        (During e x.t → same F x.m (ctrl D.toTM c x.t)) := by
    have bound : metaAtMost (2^b-1) x.m :=
      ⟨h.1.trans (by omega),h.2.1.trans (by omega),h.2.2.trans (by omega)⟩
    rw [read_one period e _ x (l.trans_lt low) bound]
    apply imp_congr_ctx Iff.rfl
    intro hit
    exact line_eq (segment path init (run.1 e mem) hit).1 x.m
  constructor
  · rintro ⟨l,h,m⟩
    obtain ⟨e,u,y⟩ := run.2 x.t l
    exact ⟨l,(eq l h e u).mp (m e u) y⟩
  rintro ⟨l,h⟩
  obtain ⟨i,m,o⟩ := small _ l
  have bound : metaAtMost R x.m :=
    ⟨h.2.1.trans_le i,h.2.2.1.trans_le m,h.2.2.2.trans_le o⟩
  exact ⟨l,bound,fun e v => (eq l bound e v).mpr fun _ => h⟩

end
end CoastlineQ.Own.Motion
#print axioms CoastlineQ.Own.Motion.write_schedule
#print axioms CoastlineQ.Own.Motion.read_schedule
