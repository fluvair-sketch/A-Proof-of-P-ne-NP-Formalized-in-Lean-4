import RingTopology

/-! # Public input, hidden witness and closed-ring record

The extension of a legal child supplies its own half of the ring, not
a scalar solution for both halves. The transport is conditional on the
public observation cell still containing opposite live forced parents.
-/
namespace RingBridge
open PNP LivePairs LiveFork OnePoint ForkCover GermSquare OpenRail RingPlay ReturnChoice TwistSeal
open scoped Classical
noncomputable section

def supported (q : Query) (n : ℕ) (x : ℤ → Rail) (r : ℤ → Bool) :=
  ∃ (b : Bool) (w : PrefixLanguage.Word), Follow.Ext (child q b) w ∧ Valid n b x r

def commonRing (S : Set Query) (n : ℕ) :=
  ∃ x r, ∀ q ∈ S, active q → supported q n x r

theorem common_iff (S : Set Query) {n : ℕ} (hn : 0<n) :
    commonRing S n ↔ universal S := by
  constructor
  · rintro ⟨x,r,h⟩
    by_contra bad
    obtain ⟨p,hp,f⟩ := (no_common_iff _).mp bad false
    obtain ⟨q,hq,g⟩ := (no_common_iff _).mp bad true
    obtain ⟨a,v,wv,va⟩ := h p hp (active_of_forced f)
    obtain ⟨b,w,ww,vb⟩ := h q hq (active_of_forced g)
    rw [(f.2 _).mp ⟨_,wv⟩] at va
    rw [(g.2 _).mp ⟨_,ww⟩] at vb
    exact no_joint va vb
  · rintro ⟨b,h⟩
    let m : Mask := fun _ => false
    let s : Seed := (false,false)
    refine ⟨wire m s n b,rung m s,?_⟩
    intro q hq a
    obtain ⟨w,hw⟩ := h q hq a
    exact ⟨b,w,hw,valid _ _ _ hn _⟩

/-- After any legal script there is one witness for this query and one
side choice through all stages. All its old responses are realized by the
current closed board, for every seed. -/
theorem survives (u : Script) (ok : allowed u) (p : Query) (live : active p) :
    ∃ (b : Bool) (w : PrefixLanguage.Word), Follow.Ext (child p b) w ∧
      ∀ (s : Seed) (n : ℕ), 0<n → Valid n b (wire (choose u) s n b) (rung (choose u) s) ∧
        ∀ m, 0<m → m ≤ n → logLine (choose u) s n b (u m).1 (u m).2 = reply u s m := by
  obtain ⟨b,w,h⟩ := some_child live
  exact ⟨b,w,h,fun s n hn => ⟨valid _ _ _ hn _,fun _ hm le => all_past _ ok s b hm le⟩⟩

/-- A single limit point in the space of public queries is still required.
Growing the ring is not an operation that increases public resolution. -/
theorem criterion (size : ℕ → ℕ) (large : ∀ i, 0 < size i) :
    ArithmeticTransfer.SourceTransfer ↔
    ∃ z : Point, ∀ k, ¬ commonRing (cell z k) (size k) := by
  rw [one_switch]
  apply exists_congr
  intro z
  rw [persistent]
  apply forall_congr'
  intro k
  rw [common_iff _ (large k),no_common_iff]

/-- In particular the native test positions from the executable are
separated at complete level three, uniformly in the new ring size. -/
theorem fixed_repair (x : PrefixLanguage.Word) (k : ℕ) (le : 3 ≤ k) :
    view k (x,[false,false,false]) ≠ view k (x,[false,false,false,false,false]) :=
  TernarySplit.separates _ _ le
end
end RingBridge
