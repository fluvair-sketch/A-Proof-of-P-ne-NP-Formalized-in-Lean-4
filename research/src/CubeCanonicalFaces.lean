import CubeCanonical

/-! A globally total repair policy can respect restrictions and unions
whenever the same legal answer survives. This does not exchange the
quantifiers over faces. -/
namespace KnotRoundTrip.Next.Saturation.Canonical
open Complexity BarrierRoundTrip ReturnSearch
open Feedback.Native
open scoped Classical
noncomputable section
variable {A : W → W} {s u v : List W} {p c : W}

abbrev pickList := first Coast.power Feedback.Native.body

theorem charged_iff (t : widthOK p s) :
    valid Coast.power Feedback.Native.body (pack p s) c ↔ agrees p c s := by
  rw [valid,Feedback.Native.check t]
  refine ⟨And.right,fun g => ⟨?_,g⟩⟩
  rw [Coast.power,Polynomial.eval_pow,Polynomial.eval_X]
  exact g.1.trans (Nat.pow_le_pow_left (by simp only [pack,pair_length];omega : p.length≤(pack p s).length) _)

theorem picks : chooses pickList := by
  rintro x l t ⟨c,a⟩
  exact (charged_iff t).mp (valid_value ⟨c,(charged_iff t).mpr a⟩)

def subset (p : W) (s u : List W) := ∀ z, agrees p z u → agrees p z s
def steady (A : W → W) := ∀ p s u, widthOK p s → widthOK p u →
    subset p s u → agrees p (Feedback.Native.print A p s) u →
    Feedback.Native.print A p u=Feedback.Native.print A p s

theorem stable : steady pickList := by
  intro p s u ts tu le still
  refine restriction ?_ ?_ ((charged_iff tu).mpr still)
  · intro z hit
    exact (Feedback.Native.check ts).mpr (le _ ((Feedback.Native.check tu).mp hit))
  intro z hit
  exact (charged_iff ts).mpr (le _ ((charged_iff tu).mp hit))

theorem union (g : steady A) (yes : chooses A)
    (ts : widthOK p s) (tu : widthOK p u) (ok : ∃ c, agrees p c s)
    (ok' : ∃ c, agrees p c u)
    (e : Feedback.Native.print A p s=Feedback.Native.print A p u) :
    agrees p (Feedback.Native.print A p s) (s++u) ∧
      Feedback.Native.print A p (s++u)=Feedback.Native.print A p s := by
  have left := yes _ _ ts ok
  have right := yes _ _ tu ok'
  rw [←e] at right
  have all : agrees p (Feedback.Native.print A p s) (s++u) := by
    refine ⟨left.1,fun y h => ?_⟩
    exact (List.mem_append.mp h).elim (left.2 _) (right.2 _)
  have ty : widthOK p (s++u) :=
    fun y h => (List.mem_append.mp h).elim (ts y) (tu y)
  exact ⟨all,g p s (s++u) ts ty
    (fun _ k => ⟨k.1,fun _ m => k.2 _ (List.mem_append.mpr (.inl m))⟩) all⟩

theorem normalized (e : Complexity.P=Complexity.NP) : ∃ A∈FP, chooses A ∧ steady A :=
  ⟨pickList,fast e _ Feedback.Native.cheap,picks,stable⟩

theorem truth_action (s : List W) (f : W → W)
    (h : Aliases.faithful p f) (c : W) :
    agrees p c (s.map f) ↔ agrees p c s := by
  simp only [agrees,List.forall_mem_map,(h _).2 c]

theorem invariant (g : steady A) (yes : chooses A) (ts : widthOK p s)
    (ok : ∃ c, agrees p c s) {f : W → W} (h : Aliases.faithful p f) :
    Feedback.Native.print A p (s.map f)=Feedback.Native.print A p s := by
  have w : widthOK p (s.map f) := by
    intro y k
    obtain ⟨x,inS,rfl⟩ := List.mem_map.mp k
    exact (h x).1.trans (ts x inS)
  exact g _ _ _ ts w (fun _ => (truth_action _ _ h _).mp)
    ((truth_action _ _ h _).mpr (yes _ _ ts ok))

end
end KnotRoundTrip.Next.Saturation.Canonical
