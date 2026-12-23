import PlainConclusion

/-! A deadline samples a Boolean signal now. A first-arrival timer
retains the first true time, or none. Time zero and a never-reached
event are distinct. These definitions operate on the SAME history. -/
namespace BarrierRoundTrip.Timing
open scoped Classical
noncomputable section

abbrev Signal := ℕ → Bool
def alarm (s : Signal) (T : ℕ) := s T
def start (s : Signal) : Option ℕ :=
  if h : ∃ t, s t = true then some (Nat.find h) else none
def byTime (o : Option ℕ) (T : ℕ) := decide (∃ t, o=some t ∧ t≤T)
def watch (s : Signal) (T : ℕ) := byTime (start s) T
def latched (s : Signal) := ∀ i j, i ≤ j → s i=true → s j=true
def mix (s t : Signal) : Signal := fun i => s i ^^ t i

theorem absent (s : Signal) : start s=none ↔ ∀ t, s t=false := by
  rw [start]
  split
  · rename_i hit
    obtain ⟨t,a⟩ := hit
    exact iff_of_false (by simp) (fun h => by rw [h t] at a;contradiction)
  · rename_i no
    push Not at no
    exact iff_of_true rfl (by simpa using no)

theorem first (s : Signal) (t : ℕ) :
    start s=some t ↔ s t=true ∧ ∀ i<t, s i=false := by
  constructor
  · intro h
    rw [start] at h
    split at h
    · rename_i hit
      have e := Option.some.inj h
      subst t
      refine ⟨Nat.find_spec hit,fun i lt => ?_⟩
      simpa using (Nat.find_min hit lt)
    · contradiction
  · rintro ⟨yes,prior⟩
    have hit : ∃ j, s j=true := ⟨t,yes⟩
    rw [start,dif_pos hit]
    apply congrArg some
    exact Nat.le_antisymm (Nat.find_min' hit yes) (le_of_not_gt fun lt => by
      have on := Nat.find_spec hit
      rw [prior _ lt] at on;contradiction)

theorem watch_iff (s : Signal) (T : ℕ) :
    watch s T = true ↔ ∃ t ≤ T, s t=true := by
  rw [watch,byTime,decide_eq_true_iff]
  constructor
  · rintro ⟨t,h,le⟩;exact ⟨t,le,((first _ _).mp h).1⟩
  · rintro ⟨t,le,on⟩
    have hit : ∃ j, s j=true := ⟨t,on⟩
    exact ⟨Nat.find hit,by rw [start,dif_pos hit],(Nat.find_min' hit on).trans le⟩

theorem instant (s : Signal) (T : ℕ) (p : s T=true) : watch s T=true :=
  (watch_iff _ _).mpr ⟨T,le_rfl,p⟩

theorem retained (s : Signal) : latched (watch s) := by
  intro i j le hit
  obtain ⟨t,lt,on⟩ := (watch_iff _ _).mp hit
  exact (watch_iff _ _).mpr ⟨t,lt.trans le,on⟩

theorem same {s : Signal} (h : latched s) (T : ℕ) : watch s T = s T := by
  apply Bool.eq_iff_iff.mpr
  rw [watch_iff]
  exact ⟨fun ⟨t,le,on⟩ => h _ _ le on,fun yes => ⟨_,le_rfl,yes⟩⟩

theorem equivalent (s : Signal) : (∀ T, alarm s T = watch s T) ↔ latched s := by
  constructor
  · intro all
    exact (show s=watch s from funext all).symm ▸ retained s
  · exact fun h T => (same h T).symm

theorem opposite (s : Signal) (T : ℕ) :
    alarm s T ≠ watch s T ↔ (∃ t<T, s t=true) ∧ s T=false := by
  constructor
  · intro ne
    have off : s T=false := by
      cases h : s T
      · rfl
      · exact (ne (h.trans (instant _ _ h).symm)).elim
    have yes : watch s T=true := by
      cases e : watch s T
      · exact (ne (off.trans e.symm)).elim
      · rfl
    obtain ⟨t,le,on⟩ := (watch_iff _ _).mp yes
    exact ⟨⟨t,lt_of_le_of_ne le (fun e => by subst t;rw [off] at on;contradiction),on⟩,off⟩
  · rintro ⟨⟨t,lt,on⟩,off⟩
    rw [alarm,off,(watch_iff s T).mpr ⟨t,lt.le,on⟩]
    decide

theorem mix_watch (s t : Signal) (T : ℕ) :
    watch (mix s t) T=true ↔ ∃ i ≤ T, s i ≠ t i := by
  rw [watch_iff]
  exact exists_congr fun i => and_congr_right fun _ =>
    (by decide : ∀ a b : Bool, (a ^^ b)=true ↔ a≠b) _ _

/-- The first-arrival operation fails to distribute over the woven
readout precisely when both inputs have fired and they were different
at some sampled time. There is no assumption about monotonicity here. -/
theorem interchange (s t : Signal) (T : ℕ) :
    watch (mix s t) T ≠ (watch s T ^^ watch t T) ↔
    watch s T=true ∧ watch t T=true ∧ ∃ i ≤ T, s i ≠ t i := by
  have a (yes : watch s T=true) (no : watch t T=false) : watch (mix s t) T=true := by
    obtain ⟨i,le,on⟩ := (watch_iff _ _).mp yes
    exact (mix_watch _ _ _).mpr ⟨i,le,fun e => Bool.false_ne_true (no.symm.trans
      ((watch_iff t T).mpr ⟨_,le,e.symm.trans on⟩))⟩
  have b (no : watch s T=false) (yes : watch t T=true) : watch (mix s t) T=true := by
    obtain ⟨i,le,on⟩ := (watch_iff _ _).mp yes
    exact (mix_watch _ _ _).mpr ⟨i,le,fun e => Bool.false_ne_true (no.symm.trans
      ((watch_iff s T).mpr ⟨_,le,e.trans on⟩))⟩
  have c (l : watch s T=false) (r : watch t T=false) : watch (mix s t) T=false := by
    have lo := fun i le hit => Bool.false_ne_true
      (l.symm.trans ((watch_iff s T).mpr ⟨i,le,hit⟩))
    have ro := fun i le hit => Bool.false_ne_true
      (r.symm.trans ((watch_iff t T).mpr ⟨i,le,hit⟩))
    by_contra! eq
    obtain ⟨i,le,d⟩ := (mix_watch _ _ _).mp (by simpa using eq)
    exact d ((by decide : ∀ a b : Bool, (a=true → False) → (b=true → False) → a=b)
      _ _ (lo i le) (ro i le))
  rw [← mix_watch]
  cases l : watch s T <;> cases r : watch t T
  · rw [c l r];decide
  · rw [b l r];decide
  · rw [a l r];decide
  · cases watch (mix s t) T <;> decide

theorem prefix_eq {s t : Signal} (hs : latched s) (ht : latched t) (T : ℕ)
    (a : s T=true) (b : t T=true) :
    (∃ i ≤ T, s i≠t i) ↔ start s ≠ start t := by
  constructor
  · rintro ⟨i,_,ne⟩ eq
    have u := same hs i
    rw [watch,eq,← watch] at u
    exact ne (u.symm.trans (same ht i))
  · intro ne
    by_contra! sameAt
    obtain ⟨i,hi,le⟩ := of_decide_eq_true (show byTime (start s) T=true from instant _ _ a)
    obtain ⟨hit,firstAt⟩ := (first _ _).mp hi
    apply ne
    rw [hi]
    exact ((first t i).mpr ⟨(sameAt i le).symm.trans hit,fun j lt =>
      (sameAt _ (lt.le.trans le)).symm.trans (firstAt _ lt)⟩).symm

theorem staggered {s t : Signal} (hs : latched s) (ht : latched t) (T : ℕ) :
    watch (mix s t) T ≠ (s T ^^ t T) ↔ s T=true ∧ t T=true ∧ start s ≠ start t := by
  have law := interchange s t T
  rw [same hs,same ht] at law
  exact law.trans (and_congr_right fun a => and_congr_right fun b => prefix_eq hs ht T a b)

end
end BarrierRoundTrip.Timing
#print axioms BarrierRoundTrip.Timing.equivalent
#print axioms BarrierRoundTrip.Timing.opposite
#print axioms BarrierRoundTrip.Timing.interchange
#print axioms BarrierRoundTrip.Timing.staggered
