import Observation

/-! # An observer may explore both matching rules to ANY fixed depth

For the starting pair the guard prevents these explorations from looking
at the answer. The direct full signatures of the public addresses are
still supplied in addition to the two entire labeled neighborhoods.
-/
namespace StartWindow
open Book Shutters Shutters.Node LivePairs LiveFork Observation PNP
open scoped Classical
noncomputable section

def near (r : ℕ) : Node → Prop
  | .start _ => True
  | .stop _ => False
  | .port i _ _ | .gap i _ _ => i < r

def step (a : Bool) : Node → Node
  | .start u => port 0 (!a) u
  | .stop u => stop u
  | .port i b u => if a=b then gap i b u else if i=0 then start u else gap (i-1) b u
  | .gap i b u => if a=b then port i b u else port (i+1) b u

def visible : Node → Bool
  | .port _ _ _ => true
  | _ => false

theorem shallow (p : Page) (a : Bool) (r : ℕ) (lo : r ≤ cap p.q) (h : near r p.node) :
    (Book.next a p).node = step a p.node ∧ near (r+1) (step a p.node) ∧
    machine.solo a p = visible p.node := by
  rcases p with ⟨q,x,hx⟩
  cases x with
  | start u => simp [Book.next,step,Shutters.flip,near,machine,Shutters.solo,visible]
  | stop u => exact (show False from h).elim
  | port i b u =>
    change i < r at h
    change r ≤ cap q at lo
    have hi := h.trans_le lo
    have lw : i < width q := by unfold width;omega
    by_cases e : a=b
    · simp [Book.next,step,Shutters.flip,hit,hi,e,near,lw.ne,machine,Shutters.solo,visible];omega
    · by_cases z : i=0
      · simp [Book.next,step,Shutters.flip,e,z,near,machine,Shutters.solo,visible]
      · simp [Book.next,step,Shutters.flip,e,z,near,machine,Shutters.solo,visible];omega
  | gap i b u =>
    change i < r at h
    change r ≤ cap q at lo
    have hi := h.trans_le lo
    by_cases e : a=b <;> simp [Book.next,step,Shutters.flip,hit,hi,e,near,machine,Shutters.solo,visible] <;> omega

theorem follow (p t : Page) (w : List Bool) (r : ℕ) (same : p.node=t.node) (h : near r p.node)
    (l : r+w.length ≤ cap p.q) (k : r+w.length ≤ cap t.q) (b : Bool) :
    machine.solo b (OddTrace.run machine.J p w) = machine.solo b (OddTrace.run machine.J t w) := by
  induction w generalizing r p t with
  | nil =>
    have a := (shallow p b r l h).2.2
    have c := (shallow t b r k (same ▸ h)).2.2
    exact a.trans ((congrArg visible same).trans c.symm)
  | cons i w ih =>
    rw [List.length_cons] at l k
    obtain ⟨a,v,_⟩ := shallow p i r (by omega) h
    obtain ⟨c,_,_⟩ := shallow t i r (by omega) (same ▸ h)
    exact ih (Book.next i p) (Book.next i t) (r+1)
      (a.trans ((congrArg (step i) same).trans c.symm)) (a.symm ▸ v)
      (show r+1+w.length ≤ cap p.q by omega) (show r+1+w.length ≤ cap t.q by omega)

theorem match_scan {p t : Query} {k : ℕ} (l : k ≤ cap p) (h : k ≤ cap t) (b : Bool) :
    Windows.scan machine k (startAt p b) = Windows.scan machine k (startAt t b) := by
  funext w a
  unfold Windows.scan
  split
  next le =>
    exact follow (startAt p b) (startAt t b) w 0 rfl (show True from trivial)
      (show 0+w.length ≤ cap p by omega) (show 0+w.length ≤ cap t by omega) a
  next => rfl

/-- Two physical instances have exactly the same two start reports, one
requiring opposite colors and the other equal colors. The instances are
children of two SOLVABLE forced parents, not artificial array labels. -/
theorem collision (src : ArithmeticTransfer.SourceTransfer) (k : ℕ) :
    ∃ p q : Query, Forced p false ∧ Forced q true ∧
      ∀ b, panel k (startAt (child p false) b) = panel k (startAt (child q false) b) := by
  obtain ⟨z,sw⟩ := one_switch.mp src
  obtain ⟨j,eq⟩ := start_level k
  obtain ⟨a,H,len,_,same⟩ := SameCenter.square sw j k
  refine ⟨a.1,a.2,H.1,H.2.1,fun b => Prod.ext (eq _ _ (same false) b) ?_⟩
  apply match_scan
  · change k ≤ a.1.1.length+1;omega
  · change k ≤ a.2.1.length+1;have := H.2.2;omega

theorem blocks (src : ArithmeticTransfer.SourceTransfer) (k : ℕ) :
    ¬ QuotientWalk.Bicolor machine (panel k) := by
  rintro ⟨d,h⟩
  obtain ⟨p,q,l,r,same⟩ := collision src k
  have diff := (read_phase (f:=d ∘ panel k) h (child p false)).mpr ((l.2 false).mpr rfl)
  simp only [Function.comp_apply,same] at diff
  have bad := (read_phase (f:=d ∘ panel k) h (child q false)).mp diff
  exact Bool.false_ne_true ((r.2 false).mp bad)
end
end StartWindow
