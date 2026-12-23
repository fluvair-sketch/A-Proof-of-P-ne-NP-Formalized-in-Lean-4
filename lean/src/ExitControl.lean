import ShoreSelf

/-! A structural inspection of the native compiler's actual last
machine. A valid transition into the commit state reads the
output marker. A final positive write has one control state. -/
namespace KnotRoundTrip.Next.Shore.Verdict
open Complexity Complexity.TM Complexity.CircuitCode
open PNPBlueprint.FixedAlternation
open scoped Classical
noncomputable section
variable {k j t w n pad : ℕ} {A B M : TM 1}

structure Monitor (Q : Type) where
  valid : Q → Prop
  armed : Q → Prop
  hot : Q
def Ok {Q : Type} (F : Monitor Q) (halt q r : Q) (o : Γ) (z : Γw) : Prop :=
  (r≠halt → F.valid r ∧ (F.armed r → o=Γ.start)) ∧
  (r=halt → F.armed q ∧ (z.toΓ=Γ.one → q=F.hot))

structure Rule (M : TM 1) extends Monitor M.Q where
  start : toMonitor.valid M.qstart ∧ ¬toMonitor.armed M.qstart ∧ M.qstart≠M.qhalt
  move : ∀ q, toMonitor.valid q → ∀ i w o,
    let d := M.δ q i (fun _ => w) o
    Ok toMonitor M.qhalt q d.1 o d.2.2.1

abbrev End (k : ℕ) := Fin 6 × Fin (3*k+3) × Γ × Bool
def ready (k : ℕ) (b : Bool) : End k := (4,0,.blank,b)
def mode (k : ℕ) : Monitor (End k) where
  valid q := q.1.val<4 ∨ ∃ b, q=ready k b
  armed q := q.1.val=4
  hot := ready k true

theorem walk (k : ℕ) (q : End k) (v : (mode k).valid q) (i w o : Γ) :
    let d := (writePackedVerdictTM k).δ q i (fun _ => w) o
    Ok (mode k) (writePackedVerdictTM k).qhalt q d.1 o d.2.2.1 := by
  rcases v with v|⟨b,rfl⟩
  · rcases q with ⟨p,r,a,b⟩
    change p.val<4 at v
    have step (u : End k) (h : u.1.val<4) (z : Γw) :
        Ok (mode k) (5,0,.blank,false) (p,r,a,b) u o z := by
      refine ⟨fun _ => ⟨Or.inl h,fun e => ?_⟩,fun e => ?_⟩
      · change u.1.val=4 at e;omega
      subst u;contradiction
    simp only [writePackedVerdictTM]
    split
    · exact step _ (by change 1<4;decide) _
    split
    · split
      · exact step _ (by change 2<4;decide) _
      exact step _ (by change 1<4;decide) _
    split
    · exact step _ (by change 3<4;decide) _
    split
    · by_cases h : o=Γ.start
      · rw [ite_eq_left h]
        exact ⟨fun _ => ⟨Or.inr ⟨b,rfl⟩,fun _ => h⟩,fun e =>
          False.elim ((by decide : (4 : Fin 6)≠5) (congrArg Prod.fst e))⟩
      rw [ite_eq_right h]
      exact step _ (by change 3<4;decide) _
    omega
  change Ok (mode k) (5,0,.blank,false) (ready k b) (5,0,.blank,false) o (Γw.ofBool b)
  refine ⟨fun u => (u rfl).elim,fun _ => ⟨rfl,?_⟩⟩
  cases b
  · exact fun e => by contradiction
  exact fun _ => rfl

def last (k : ℕ) : Rule (writePackedVerdictTM k) where
  toMonitor := mode k
  start := ⟨.inl (by change 0<4;decide),by change ¬(0:ℕ)=4;decide,
    fun q => (by decide : (0:Fin 6)≠5) (congrArg Prod.fst q)⟩
  move := walk k

end
end KnotRoundTrip.Next.Shore.Verdict
