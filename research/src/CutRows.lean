import CutMotion

/-! Every admissible cut has an independent raw circuit for which
the sole errors are precisely the genuine KEEP rows at that tick. -/
namespace KnotRoundTrip.Next.Shore.Cut
open Complexity Complexity.TM Complexity.CircuitCode
open Coast.Native
open CoastlineQ.Quant
open CoastlineQ.Quant.Early
open CoastlineQ.NativeJoin (prior prior_at heads_available Loc Old)
open scoped Classical
noncomputable section
variable {P : Packet} {j t u H n k B G : ℕ} {r : Bits}
  {m : Meta P.D.toTM.Q} {a : Addr} {v : Old}
  {A : BoolInv 2 P.D.toTM.Q} {C : RawCircuit}

def realRow (P : Packet) (j : ℕ) (r : Bits) :=
  ∃ m a v, decodeTrialBits P.w P.state r=some (.closure j m a v) ∧
    Staged.active P j m a v ∧ follows P j m a v

theorem accepts (c : computed P j A)
    (d : decodeTrialBits P.w P.state r=some (.closure t m a v))
    (ok : Staged.active P t m a v) :
    prior A t m a v=true ↔ t≤j ∧ follows P t m a v := by
  obtain ⟨l,q⟩ := Early.oldFits (P:=P) d
  constructor
  · intro h
    have seen := (c _ _ _ _ q).mp (heads_available h)
    exact ⟨seen.1,before d ok (fun _ _ x g => ((c _ _ _ _ x).mp g).2) h⟩
  rintro ⟨time,f,z⟩
  apply (testAllKeep_iff _).mpr
  intro O vO
  let k := keepSelector O vO
  have bound (i : Fin 2 ⊕ Bool) : addressAtMost (2^P.w-1) (extendAddr m a i) := by
    rcases i with i|b
    · exact l.2.2.2.2 i
    cases b
    · exact q.2.2.2.2 0
    exact q.2.2.2.2 1
  dsimp only
  split
  · exact (c _ _ _ _ ⟨l.1,l.2.1,l.2.2.1,l.2.2.2.1,fun i => bound (k i)⟩).mpr
      ⟨time,f,fun i => z (k i)⟩
  rfl

theorem gate (b : Limited P B) (cap : B+j+1<2^P.w) (c : computed P j A)
    (d : decodeTrialBits P.w P.state r=some (.closure t m a v))
    (ok : Staged.active P t m a v) (p : prior A t m a v=true) :
    A (t+1) (Staged.after P m v) a (Staged.contents P m a v)=true ↔ t<j := by
  obtain ⟨l,g⟩ := (accepts c d ok).mp p
  have z := next b g ok.2.1
  have w := fits (j:=j+1) b (by omega) (Nat.succ_le_succ l) (Stop.closureBound d) z
  rw [c _ _ _ _ w,exactRead,and_iff_left z]
  exact Iff.rfl

theorem only (n : Negative P.D P.w P.d P.cfg)
    (b : Limited P B) (cap : B+j+1<2^P.w) (c : computed P j A) (r : Bits) :
    testTrialBits P.D.toTM P.cfg P.d P.w P.state A r≠true ↔ realRow P j r := by
  constructor
  · intro e
    unfold testTrialBits at e
    cases d : decodeTrialBits (k:=2) P.w P.state r with
    | none => rw [d] at e; exact (e rfl).elim
    | some z =>
      rw [d] at e
      cases z with
      | initial a =>
        exfalso
        apply e
        simp only [testTrial]
        split
        · have k : Known P 0 (viewMeta P.cfg) a (fun i => viewCell P.cfg (a i)) :=
            ⟨rfl,fun _ => rfl⟩
          exact (c _ _ _ _ (fits (j:=j) b (by omega) (Nat.zero_le _) (Stop.initialBound d) k)).mpr
            ⟨Nat.zero_le _,k⟩
        rfl
      | forbid t m a v =>
        exfalso
        apply e
        simp only [testTrial]
        split
        · next g =>
          rw [Bool.not_eq_true',Bool.eq_false_iff]
          intro h
          have falseDanger := no_danger n ((c _ _ _ _ (Clip.valid d)).mp h).2 g.2.1
          exact Bool.false_ne_true (falseDanger.symm.trans g.2.2.2)
        rfl
      | closure t m a v =>
        have l := mt (Stop.transition P A t m a v).mpr e
        push Not at l
        obtain ⟨h,k,p⟩ := l
        have g := (accepts c d h).mp k
        have eq := le_antisymm g.1 (le_of_not_gt (mt (gate b cap c d h k).mpr p))
        subst t
        exact ⟨_,_,_,d,h,g.2⟩
  rintro ⟨m,a,v,d,h,p⟩ e
  rw [testTrialBits_valid _ _ _ _ _ _ _ _ d] at e
  have k := (accepts c d h).mpr ⟨le_rfl,p⟩
  exact lt_irrefl j ((gate b cap c d h k).mp ((Stop.transition _ _ _ _ _ _).mp e h k))

theorem exclusive (p : realRow P t r) (q : realRow P j r) : t=j := by
  obtain ⟨_,_,_,a,_⟩ := p
  obtain ⟨_,_,_,b,_⟩ := q
  exact (Trial.closure.inj (Option.some.inj (a.symm.trans b))).1

end
end KnotRoundTrip.Next.Shore.Cut
