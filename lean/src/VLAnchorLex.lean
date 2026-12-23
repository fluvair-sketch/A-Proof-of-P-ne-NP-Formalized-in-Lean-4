import VLAnchorCode

/-! The least admissible suffix is determined by the actual pairFst
decoder and its witness length cap, even on noncanonical input words.
This prevents malformed addresses in a dummy interval from replacing
the hidden witness. -/
namespace VerifierLift.Anchor
noncomputable section
open scoped Classical
open Complexity Complexity.SAT BarrierRoundTrip
open Source (Word)
open Shores (span payload)
open Loop (live)
variable {x y u v t s w : Word} {m d : ℕ}

theorem strip (p z : Word) : pairFst (doubleBits p ++ z) = p ++ pairFst z := by
  induction p with
  | nil => rfl
  | cons a p ih =>
    rw [doubleBits_cons,List.cons_append,List.cons_append]
    cases a <;> simp [pairFst,ih]

theorem pack (p z pad : Word) : pair (p++z) pad=doubleBits p ++ pair z pad := by
  induction p with
  | nil => rfl
  | cons a p ih => rw [List.cons_append,pair_cons_eq,ih,doubleBits_cons];rfl

theorem common {p l h : Word} (left : p++l ≤ v) (right : v < p++h) :
    ∃ t, v=p++t ∧ l≤t ∧ t<h := by
  induction p generalizing v with
  | nil => exact ⟨v,rfl,left,right⟩
  | cons a p ih =>
    cases v with
    | nil => exact (not_lt_of_ge left (List.nil_lt_cons _ _)).elim
    | cons b q =>
      rw [List.cons_append] at left right
      have hba : b≤a := (List.cons_lt_cons_iff.mp right).elim
        (fun lt => lt.le) (fun h => h.1.le)
      have hab : a≤b := by
        rcases left.eq_or_lt with e|e
        · exact (List.cons.inj e).1.le
        · exact (List.cons_lt_cons_iff.mp e).elim (fun lt => lt.le) (fun h => h.1.le)
      have eq : a=b := le_antisymm hab hba
      subst b
      have lower : p++l ≤ q := by
        rcases left.eq_or_lt with e|e
        · exact (List.cons.inj e).2.le
        · exact (List.cons_lt_cons_self.mp e).le
      obtain ⟨t,rfl,u,w⟩ := ih lower (List.cons_lt_cons_self.mp right)
      exact ⟨t,rfl,u,w⟩

theorem end_min (v : Word) (size : v.length=2*d+3) (short : (pairFst v).length≤d) :
    pair (List.replicate d false) [false] ≤ v := by
  induction d generalizing v with
  | zero =>
    have small : v.length=3 := size
    obtain ⟨a,b,c,rfl⟩ : ∃ a b c, v=[a,b,c] := by
      rcases v with _|⟨a,_|⟨b,_|⟨c,_|⟨d,t⟩⟩⟩⟩ <;> simp_all
    cases a <;> cases b <;> cases c <;> first | decide | simp [pairFst] at short
  | succ d ih =>
    rw [List.replicate_succ,pair_cons_eq]
    rcases v with _|⟨a,_|⟨b,v⟩⟩
    · simp at size
    · simp at size
    cases a
    · cases b
      · have z : v.length=2*d+3 := by simp at size;omega
        have c : (pairFst v).length≤d := by simpa [pairFst] using short
        exact List.cons_le_cons _ (List.cons_le_cons _ (ih v z c))
      · apply List.cons_le_cons
        exact (List.cons_lt_cons_iff.mpr (Or.inl (by decide))).le
    · exact (List.cons_lt_cons_iff.mpr (Or.inl (by decide))).le

theorem head_high (g : Assignment.get (pairFst v) 0=true) :
    ∃ z, v=true::true::z := by
  rcases v with _|⟨a,_|⟨b,v⟩⟩
  · exact (Bool.false_ne_true g).elim
  · cases a <;> exact (Bool.false_ne_true g).elim
  cases a <;> cases b <;> first | exact ⟨_,rfl⟩ | exact (Bool.false_ne_true g).elim

/-- The payload is always extended to the largest permitted length, not
the first convenient successful certificate. -/
def fill (y w : Word) := w ++ List.replicate (y.length+1-w.length) false
def send (y w : Word) := true :: pair (fill y w) [false]
def anchor (y t : Word) := send y (t++Pinned.easy)

theorem payload_send (y w : Word) : payload (send y w)=fill y w := by
  simp [payload,send]

theorem written (ok : ThreeSAT.Witness y w) : live y (send y w) := by
  have le := ThreeSAT.witness_length_le _ _ ok
  have len : (fill y w).length=y.length+1 := by simp [fill];omega
  have size : (send y w).length=span y := by
    rw [send,List.length_cons,pair_length,len,span];simp;omega
  have sat : Thread.verifies y (send y w) := by
    rw [Thread.verifies,payload_send]
    obtain ⟨⟨φ,e,_,hit⟩,legal⟩ := ok
    exact ⟨⟨φ,e,len.le,(CNF.eval_append_replicate_false w _ φ).trans hit⟩,legal⟩
  refine ⟨⟨size,Or.inr ⟨rfl,sat⟩⟩,fun e => ?_⟩
  have h : Shores.side (send y w)=true := rfl
  rw [e,Loop.root,Shores.repeated_side] at h
  contradiction

theorem anchor_good (x : Word) (e : t.length=m) :
    live (board m x) (anchor (board m x) t) := written (trivial_yes x e)

theorem injective (y : Word) (e : t.length=s.length)
    (h : anchor y t=anchor y s) : t=s := by
  have k := congrArg payload h
  rw [anchor,anchor,payload_send,payload_send,fill,fill,List.append_assoc,List.append_assoc] at k
  exact List.append_inj_left k e

theorem send_fp {y w : Word → Word} (hy : y ∈ FP) (hw : w ∈ FP) :
    (fun z => send (y z) (w z)) ∈ FP := by
  have count := ((UnaryFn.length hy).add (UnaryFn.const 1)).sub (UnaryFn.length hw)
  have b := mem_FP_pair (Cobham.appendFn_mem_FP hw (count.replicate_mem_FP false))
    (constFn_mem_FP [false])
  exact Cobham.appendFn_mem_FP (constFn_mem_FP [true]) b

theorem anchor_fp {y t : Word → Word} (hy : y ∈ FP) (ht : t ∈ FP) :
    (fun z => anchor (y z) (t z)) ∈ FP :=
  send_fp hy (Cobham.appendFn_mem_FP ht (constFn_mem_FP Pinned.easy))

end
end VerifierLift.Anchor
