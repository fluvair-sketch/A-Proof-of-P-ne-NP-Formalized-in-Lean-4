import ForkCover

/-! # Six measurements with context-private validation bits

This second protocol permits every candidate grid. On a side certified by
child b it logs a failed check only on the b-family of contexts. Contexts
retain the same three grid cells, plus one private bit. This makes a
simultaneous five-reading comparison meaningful for a fixed pair.
-/
namespace SixReceipts
open MagicGrid ForkCover LiveFork LivePairs PNP
open scoped Classical
noncomputable section

abbrev Record := Triple × Bool

def flag (b : Bool) (c : Context) (X : Grid) := decide (c.1 = b ∧ ¬ ok X c)
def logLine (b : Bool) (X : Grid) (c : Context) : Record := (see X c,flag b c X)

theorem on_side {b : Bool} {c : Context} (e : c.1=b) (X : Grid) :
    flag b c X = false ↔ ok X c := by simp [flag,e]

theorem off_side {b : Bool} {c : Context} (e : c.1≠b) (X : Grid) :
    flag b c X = false := by simp [flag,e]

theorem both (c : Context) (X : Grid) :
    logLine false X c = logLine true X c ↔ ok X c := by
  cases e : c.1
  · have h : c.1 ≠ true := by rw [e];decide
    simp only [logLine,Prod.mk.injEq,true_and,off_side h,on_side e]
  · have h : c.1 ≠ false := by rw [e];decide
    simp only [logLine,Prod.mk.injEq,true_and,off_side h,eq_comm (a:=false),on_side e]

/-- One pair of actual grids now works on all five specified readings. -/
theorem five (missing : Context) : ∃ X : Grid, ∀ d,
    logLine false X d = logLine true X d ↔ d ≠ missing :=
  ⟨puncture missing, fun d => (both d _).trans (one_fault missing d)⟩

theorem all_cells {X Y : Grid} (h : ∀ c, see X c = see Y c) : X = Y :=
  funext fun i => h (false,i)

theorem never (X Y : Grid) : ¬ ∀ c, logLine false X c = logLine true Y c := by
  intro h
  have eq : X=Y := all_cells (fun c => congrArg Prod.fst (h c))
  subst Y
  exact no_table X (fun c => (both _ _).mp (h c))

/-- The final result cannot be avoided by resampling a grid after learning
which measurements will be kept. The choice may depend on the omitted line. -/
theorem exact (S : Set Context) : (∃ X Y : Grid, ∀ c ∈ S, logLine false X c = logLine true Y c)
    ↔ ∃ c, c ∉ S := by
  constructor
  · rintro ⟨X,Y,h⟩
    by_contra no
    exact never X Y (fun c => h c (Classical.byContradiction fun miss => no ⟨c,miss⟩))
  · rintro ⟨c,hc⟩
    obtain ⟨X,good⟩ := five c
    exact ⟨X,X,fun d hd => (good _).mpr (fun e => hc (e ▸ hd))⟩

/-- Each active query may choose a child, its witnessing word, and one
complete grid for the whole retained list. The public transcript is shared. -/
def simultaneous (S : Set Query) (D : Set Context) := ∃ F : Context → Record,
  ∀ q ∈ S, active q → ∃ (b : Bool) (w : PrefixLanguage.Word) (X : Grid),
    Follow.Ext (child q b) w ∧ ∀ c ∈ D, logLine b X c = F c

theorem punctured (S : Set Query) (c : Context) :
    simultaneous S {d | d ≠ c} := by
  obtain ⟨X,ok⟩ := five c
  refine ⟨logLine true X,?_⟩
  intro q _ a
  obtain ⟨b,w,h⟩ := some_child a
  refine ⟨b,w,X,h,?_⟩
  intro d hd
  cases b
  · exact (ok d).mpr hd
  · rfl

theorem all_iff (S : Set Query) : simultaneous S Set.univ ↔ universal S := by
  constructor
  · rintro ⟨F,h⟩
    by_contra bad
    have conflict := (no_common_iff _).mp bad
    obtain ⟨p,hp,l⟩ := conflict false
    obtain ⟨q,hq,r⟩ := conflict true
    obtain ⟨b,u,X,wu,sx⟩ := h p hp (active_of_forced l)
    obtain ⟨d,v,Y,wv,sy⟩ := h q hq (active_of_forced r)
    have e := (l.2 b).mp ⟨_,wu⟩
    have f := (r.2 d).mp ⟨_,wv⟩
    subst b; subst d
    exact never X Y (fun c => (sx c (Set.mem_univ _)).trans (sy c (Set.mem_univ _)).symm)
  · rintro ⟨b,ok⟩
    refine ⟨logLine b (template b),?_⟩
    intro q hq a
    obtain ⟨w,hw⟩ := ok q hq a
    exact ⟨b,w,template b,hw,fun _ _ => rfl⟩

theorem any_menu (S : Set Query) (D : Set Context) :
    simultaneous S D ↔ (∃ c, c ∉ D) ∨ ¬ mixed S := by
  constructor
  · intro h
    by_cases hole : ∃ c, c ∉ D
    · exact Or.inl hole
    · have eq : D=Set.univ := Set.eq_univ_of_forall fun c =>
        Classical.byContradiction fun miss => hole ⟨c,miss⟩
      rw [eq,all_iff] at h
      exact Or.inr fun hi => (no_common_iff _).mpr hi h
  · rintro (⟨c,hc⟩|clear)
    · obtain ⟨F,h⟩ := punctured S c
      refine ⟨F,fun q hq a => ?_⟩
      obtain ⟨b,w,X,hw,e⟩ := h q hq a
      exact ⟨b,w,X,hw,fun d hd => e d (fun eq => hc (eq ▸ hd))⟩
    · exact (all_iff _).mpr (Classical.byContradiction fun no => clear ((no_common_iff _).mp no)) |>.elim
        fun F h => ⟨F,fun q hq a => by
          obtain ⟨b,w,X,hw,e⟩ := h q hq a
          exact ⟨b,w,X,hw,fun d _ => e d (Set.mem_univ _)⟩⟩
end
end SixReceipts
