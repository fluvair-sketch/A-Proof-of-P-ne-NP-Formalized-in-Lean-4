import OwnVisitControl

/-! Existence and uniqueness of the physical high-cell visit on each
qualified packet, with the original post-checkpoint deadline. -/
namespace CoastlineQ.Own.Visit
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation PNPBlueprint.FixedAlternation.NativeSafety
open scoped Classical
noncomputable section

namespace Cut
variable {M : TM 1} {Z : Zones M} (C : Cut M Z) (law : Law M Z)
    {t s : ℕ} {a b f : Cfg 1 M.Q}
include law

theorem advance (h : M.step a=some b) (v : Z.valid a.state) :
    Z.valid b.state ∧ (C.seen b.state ↔ C.seen a.state ∨ a.state=Z.readHi) := by
  have l := M.state_ne_qhalt_of_step h
  rw [TM.step,ite_eq_right l] at h
  rw [←Option.some.inj h]
  have e : (fun i => (a.work i).read)=(fun _ : Fin 1 => (a.work 0).read) :=
    funext fun i => by rw [Subsingleton.elim i 0]
  rw [e]
  exact ⟨(law.step _ _ _ _ v l).1,C.move _ _ _ _ v l⟩

theorem cross (r : M.reachesIn t a f) (v : Z.valid a.state)
    (early : ¬C.seen a.state) (late : C.seen f.state) :
    ∃ u<t, ∃ b, M.reachesIn u a b ∧ b.state=Z.readHi := by
  induction r with
  | zero => exact (early late).elim
  | @step a b f n h _ ih =>
    by_cases eq : a.state=Z.readHi
    · exact ⟨0,Nat.succ_pos _,a,.zero,eq⟩
    obtain ⟨vb,m⟩ := C.advance law h v
    obtain ⟨u,l,c,p,q⟩ := ih vb (fun s => (m.mp s).elim early eq) late
    exact ⟨u+1,Nat.succ_lt_succ l,c,.step h p,q⟩

theorem retain (r : M.reachesIn t a b) (v : Z.valid a.state) :
    Z.valid b.state ∧ (C.seen a.state → C.seen b.state) := by
  induction r with
  | zero => exact ⟨v,id⟩
  | step h _ ih =>
    obtain ⟨w,m⟩ := C.advance law h v
    obtain ⟨u,n⟩ := ih w
    exact ⟨u,fun s => n (m.mpr (Or.inl s))⟩

theorem later (r : M.reachesIn t a b) (v : Z.valid a.state)
    (high : a.state=Z.readHi) (pos : 0<t) : C.seen b.state := by
  cases r with
  | zero => exact (Nat.lt_irrefl _ pos).elim
  | step h g =>
    obtain ⟨w,m⟩ := C.advance law h v
    exact (C.retain law g w).2 (m.mpr (Or.inr high))

include C in
theorem compare (r : M.reachesIn t a b) (g : M.reachesIn s a f)
    (v : Z.valid a.state) (hb : b.state=Z.readHi) (hf : f.state=Z.readHi) : s≤t := by
  by_contra! l
  obtain ⟨c,p,q⟩ := reachesIn_prefix_internal g l.le
  obtain rfl := TM.reachesIn_right_unique r p
  have late := C.later law q (C.retain law r v).1 hb (by omega)
  exact C.prior (hf ▸ late)
end Cut

variable {j : ℕ} (A : TM j) (x : Qualified A) {t s : ℕ}
    {c f : Cfg 1 (machine A).toTM.Q}

theorem first :
    ∃ t<(packet A x).d, ∃ c, (machine A).toTM.reachesIn t (packet A x).cfg c ∧
      c.state=(zones A).readHi := by
  obtain ⟨T,b,f,r,h,_⟩ := nativeQuadraticPacket_rawReplay A 2 x.val x.property
  have late : (cut A).seen f.state := by
    change f.state=(machine A).toTM.qhalt at h
    rw [h]
    exact (cut A).final
  obtain ⟨t,l,c,p,q⟩ := (cut A).cross (laws A) r (entry A x.val).1 (before A x) late
  exact ⟨t,lt_of_lt_of_le l b,c,p,q⟩

theorem unique (r : (machine A).toTM.reachesIn t (packet A x).cfg c)
    (g : (machine A).toTM.reachesIn s (packet A x).cfg f)
    (hc : c.state=(zones A).readHi) (hf : f.state=(zones A).readHi) :
    t=s ∧ c=f := by
  have eq := Nat.le_antisymm
    ((cut A).compare (laws A) g r (entry A x.val).1 hf hc)
    ((cut A).compare (laws A) r g (entry A x.val).1 hc hf)
  subst s
  exact ⟨rfl,TM.reachesIn_right_unique r g⟩

end
end CoastlineQ.Own.Visit
#print axioms CoastlineQ.Own.Visit.first
#print axioms CoastlineQ.Own.Visit.unique
