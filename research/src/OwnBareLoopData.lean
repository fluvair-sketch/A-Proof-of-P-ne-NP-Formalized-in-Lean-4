import OwnSelectProofCode

/-! A fixed source with no work tapes. Its only active control is
closed under every input and output symbol, including markers. -/
namespace CoastlineQ.Own.Bare
open Complexity Complexity.TM

def loop : TM 0 where
  Q := Bool
  qstart := false
  qhalt := true
  δ _ i w o := (false,fun a => readBackWrite (w a),readBackWrite o,
    idleDir i,fun a => idleDir (w a),idleDir o)
  δ_right_of_start := fun _ _ _ _ =>
    ⟨idleDir_right_of_start,fun _ => idleDir_right_of_start,idleDir_right_of_start⟩

theorem active : loop.qstart≠loop.qhalt := Bool.false_ne_true

theorem next (q : loop.Q) (i : Γ) (w : Fin 0 → Γ) (o : Γ) :
    (loop.δ q i w o).1≠loop.qhalt := Bool.false_ne_true

theorem running (t : ℕ) (c : Cfg 0 loop.Q) (go : c.state≠loop.qhalt) :
    ∃ f, loop.reachesIn t c f ∧ f.state≠loop.qhalt := by
  induction t generalizing c with
  | zero => exact ⟨_,.zero,go⟩
  | succ t ih =>
    obtain ⟨z,step,live⟩ : ∃ z, loop.step c=some z ∧ z.state≠loop.qhalt := by
      rw [TM.step,ite_eq_right go]
      exact ⟨_,rfl,active⟩
    obtain ⟨f,p,h⟩ := ih z live
    exact ⟨f,.step step p,h⟩

theorem forever (p : List Bool) (t : ℕ) : ∃ f, loop.reachesIn t (loop.initCfg p) f := by
  obtain ⟨f,r,_⟩ := running t (loop.initCfg p) active
  exact ⟨f,r⟩

end CoastlineQ.Own.Bare
#print axioms CoastlineQ.Own.Bare.active
#print axioms CoastlineQ.Own.Bare.forever
