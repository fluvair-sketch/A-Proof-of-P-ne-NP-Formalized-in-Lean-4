import ThirdOrigin

/-! Return a failed native row from a physical crossing. Conversely
one shared upstream table that accounts for every surviving old ONE
and every final writer yields a concrete witness in the original cap.
The no-false-acceptance premise is deliberately separate from the
common-source premise. -/
namespace CoastlineQ.Feedback
open Complexity Complexity.TM Complexity.CircuitCode
open Elevator.Third NativeJoin
open KnotRoundTrip.Next.Coast.Native (Meta Trial BoolInv extendAddr Consistent
  decodeTrialBits)
open scoped Classical
noncomputable section

variable (M : TM 1) (c : Cfg 1 M.Q) (d : ℕ) (A : BoolInv 2 M.Q)
  (on : Stage M.Q) (L : Language)

def permitted (t : ℕ) (m : Meta M.Q) (a : Loc) (v : Old) :=
  t<d ∧ m.state≠M.qhalt ∧ Function.Injective a ∧ Consistent (extendAddr m a) v ∧
    prior (late A on) t m a v=true ∧ on (t+1) (future M c m v)=true

def realAction (m : Meta M.Q) (v : Old) :=
  Origin.represents M L m.state (c.input.cells m.inputHead) (v (.inr false)) (v (.inr true))
def writesOne (m : Meta M.Q) (v : Old) :=
  m.outHead≠0 ∧ (M.δ m.state (c.input.cells m.inputHead) (fun _ => v (.inr false))
    (v (.inr true))).2.2.1.toΓ=Γ.one
def carried (t : ℕ) (m : Meta M.Q) (a : Loc) (v : Old) :=
  on t m=false ∧ ∃ i : Fin 2, ∃ h, a i = .out h ∧
    ¬(m.outHead≠0 ∧ h=m.outHead) ∧ v (.inl i)=Γ.one
def gapAt (t : ℕ) (m : Meta M.Q) (a : Loc) (v : Old) :=
  carried M on t m a v ∨ (writesOne M c m v ∧ ¬realAction M c L m v)

/-- A sufficient source obligation limited to genuine decoded
KEEP rows. It does not ask every raw lookup to be realizable. -/
def supported (w : ℕ) (state : ℕ → Option M.Q) :=
  ∀ r : List Bool, r.length=KnotRoundTrip.Next.Coast.Native.trialBitLength 2 w →
    ∀ t m a v, decodeTrialBits (k:=2) w state r=some (.closure t m a v) →
      permitted M c d A on t m a v →
      ¬carried M on t m a v ∧ (writesOne M c m v → realAction M c L m v)

variable {M c d A on L}

theorem identify (sound : Origin.reliable M L) {t : ℕ} {m : Meta M.Q} {a : Loc} {v : Old}
    (failure : leak M c d A on (.closure t m a v)) :
    permitted M c d A on t m a v ∧ gapAt M c on L t m a v := by
  obtain ⟨lt,go,inj,consistent,prev,_,active,i,h,slot,reason⟩ := failure
  refine ⟨⟨lt,go,inj,consistent,prev,active⟩,?_⟩
  rcases reason with ⟨move,_,mark⟩|⟨miss,off,old⟩
  · exact Or.inr ⟨⟨move,mark⟩,fun actual => Origin.excludes sound go actual mark⟩
  · exact Or.inl ⟨off,i,h,slot,miss,old⟩

variable {dom body : Language} {width : Bits → ℕ} {q : Polynomial ℕ} {f : Bits → Bits}
  {D : TMDesc} {w : ℕ} {start : Cfg 1 D.toTM.Q} {state : ℕ → Option D.toTM.Q}
  {p : Bits} {C : RawCircuit} {h g : ℕ} {zone : Stage D.toTM.Q}
  {n j : ℕ} {F : TM n}

theorem locate (rules : Cross.Rows dom body width q) (red : CorrectReduction bodyᶜ q f)
    (link : Bridge.Link dom body width p D w d start state)
    (layout : Layout D w C h g zone)
    (core : Core D.toTM start d (arm D w C h) zone)
    (budget : C.encode.length+81*w+6*C.length+h+g+108≤p.length^3)
    (right : Origin.reliable D.toTM L)
    (cut : Cross.clears F (panel f p (finish C w h g).encode) j) :
    ∃ r : Bits, r.length=width p ∧ pair (pair p (finish C w h g).encode) r∉body ∧
      ∃ t m a v, decodeTrialBits (k:=2) w state r=some (.closure t m a v) ∧
        permitted D.toTM start d (arm D w C h) zone t m a v ∧
        gapAt D.toTM start zone L t m a v := by
  obtain ⟨r,l,no⟩ := (Cross.same_code rules red link.legal cut.1).2.mp cut
  obtain ⟨z,decoded,err⟩ := (Bridge.exact_failure link layout core budget r l).mp no
  refine ⟨r,l,no,?_⟩
  cases z with
  | initial => exact False.elim err
  | forbid => exact False.elim err
  | closure t m a v => exact ⟨t,m,a,v,decoded,identify right err⟩

/-- No need to assume either that a code passes or that a successful
candidate can be found by search. The construction uses exactly the
pool and wire numbers in the two source hypotheses. -/
theorem produce (link : Bridge.Link dom body width p D w d start state)
    (layout : Layout D w C h g zone)
    (core : Core D.toTM start d (arm D w C h) zone)
    (budget : C.encode.length+81*w+6*C.length+h+g+108≤p.length^3)
    (right : Origin.reliable D.toTM L)
    (pay : supported D.toTM start d (arm D w C h) zone L w state) :
    let b := (finish C w h g).encode
    b.length≤p.length^3 ∧ (∀ r : Bits, r.length=width p → pair (pair p b) r∈body) ∧
    Original dom width body p := by
  intro b
  have len : b.length≤p.length^3 := by unfold b;rw [cost];exact budget
  have yes (r : Bits) (l : r.length=width p) : pair (pair p b) r∈body := by
    by_contra bad
    obtain ⟨z,dec,fail⟩ := (Bridge.exact_failure link layout core budget r l).mp bad
    cases z with
    | initial => exact False.elim fail
    | forbid => exact False.elim fail
    | closure t m a v =>
      obtain ⟨ok,err⟩ := identify right fail
      obtain ⟨no,present⟩ := pay r (l.trans link.size) t m a v dec ok
      exact err.elim no (fun h => h.2 (present h.1))
  exact ⟨len,yes,link.legal,b,len,yes⟩

end
end CoastlineQ.Feedback
#print axioms CoastlineQ.Feedback.identify
#print axioms CoastlineQ.Feedback.locate
#print axioms CoastlineQ.Feedback.produce
