import OwnNeedleProbeData

/-! Along the baseline path, each distinct relevant address can
remove at most one index. The rest have a common answer if any.
If the process is correct on every legal input, even that answer
must wait until at most one unqueried index remains. -/
namespace CoastlineQ.Own.Needle
open Finset
open scoped Classical
noncomputable section

variable {σ Y : Type} {P : Probe σ Y} {D : Finset ℕ} {code : ℕ → Bits}
    {baseline : Bits} {loc : ℕ → ℕ} {ok : ℕ → Y → Prop}
    (data : Family D code baseline loc) (sep : Separate D ok)

def visited (D : Finset ℕ) (loc : ℕ → ℕ) (u : Finset ℕ) := D.filter (fun i => loc i∈u)
def unseen (D : Finset ℕ) (loc : ℕ → ℕ) (u : Finset ℕ) := D.filter (fun i => loc i∉u)

theorem partition (d : Finset ℕ) (loc : ℕ → ℕ) (u : Finset ℕ) :
    (visited d loc u).card+(unseen d loc u).card=d.card :=
  card_filter_add_card_filter_not (s:=d) (p:=fun i => loc i∈u)

include data in
theorem relevant {s : Finset ℕ} (sub : s⊆D) (u : Finset ℕ) :
    (visited s loc u).card≤(u ∩ D.image loc).card := by
  have belongs : visited s loc u⊆D := fun _ m => sub (mem_filter.mp m).1
  have unique : Set.InjOn loc (↑(visited s loc u) : Set ℕ) :=
    fun _ a _ b => data.inj (belongs a) (belongs b)
  rw [←card_image_of_injOn unique]
  apply card_le_card
  intro a m
  obtain ⟨i,p,rfl⟩ := mem_image.mp m
  exact mem_inter.mpr ⟨(mem_filter.mp p).2,mem_image_of_mem _ (belongs p)⟩

include data sep

/-- A budget of t counts repetitions. This stronger statement only
charges distinct useful probes on the baseline path. -/
theorem success_used (P : Probe σ Y) (t : ℕ) :
    (wins P D code ok t).card≤(P.used baseline t ∩ D.image loc).card+1 := by
  let s := wins P D code ok t
  let u := P.used baseline t
  have sub : s⊆D := filter_subset _ _
  have small : (unseen s loc u).card≤1 := by
    apply card_le_one.mpr
    intro i mi j mj
    obtain ⟨wi,li⟩ := mem_filter.mp mi
    obtain ⟨wj,lj⟩ := mem_filter.mp mj
    obtain ⟨hi,a,ei,ai⟩ := mem_filter.mp wi
    obtain ⟨hj,b,ej,bj⟩ := mem_filter.mp wj
    have eq := Option.some.inj
      (ei.symm.trans ((data.equal hi li).trans ((data.equal hj lj).symm.trans ej)))
    exact sep _ hi _ hj a ai (eq.symm ▸ bj)
  exact (partition s loc u).symm.trans_le (Nat.add_le_add (relevant data sub u) small)

theorem success (P : Probe σ Y) (t : ℕ) : (wins P D code ok t).card≤t+1 :=
  (success_used data sep P t).trans
    (Nat.succ_le_succ ((card_le_card inter_subset_left).trans (P.size _ _)))

theorem error (P : Probe σ Y) (t : ℕ) :
    D.card-(t+1)≤(D.filter (fun i => ¬done P code ok i t)).card := by
  have all := card_filter_add_card_filter_not (s:=D) (p:=fun i => done P code ok i t)
  have low := success data sep P t
  unfold wins at low
  omega

variable (total : solves P D code ok)
include total

private theorem final_unique {t i : ℕ} (hi : i∈D) (li : loc i∉P.used baseline t)
    (close : P.depth (code i)≤t) :
    ∀ j∈D, loc j∉P.used baseline t → i=j := by
  obtain ⟨a,ei,ai⟩ := total.at_depth hi
  intro j hj lj
  obtain ⟨u,b,ej,bj⟩ := total _ hj
  have atT : P.answer (code j) t=some a :=
    (data.equal hj lj).trans ((data.equal hi li).symm.trans (P.frozen ei close))
  have eq := Option.some.inj ((P.frozen atT (le_max_left t u)).symm.trans
    (P.frozen ej (le_max_right t u)))
  exact sep _ hi _ hj a ai (eq.symm ▸ bj)

/-- If two legal inputs are still unresolved, the entire unprobed
group must stay active on the true inputs. -/
theorem tail_count (t : ℕ) (lt : t+1<D.card) :
    D.card≤t+(D.filter (fun i => t<P.depth (code i))).card := by
  let u := P.used baseline t
  have tested : (visited D loc u).card≤t :=
    (relevant data (Subset.refl D) u).trans ((card_le_card inter_subset_left).trans (P.size _ _))
  have all := partition D loc u
  have rest : unseen D loc u⊆D.filter (fun i => t<P.depth (code i)) := by
    intro i m
    obtain ⟨hi,off⟩ := mem_filter.mp m
    refine mem_filter.mpr ⟨hi,lt_of_not_ge (fun le => ?_)⟩
    have only := final_unique data sep total hi off le
    have few : (unseen D loc u).card≤1 := by
      apply card_le_one.mpr
      intro j a k b
      obtain ⟨aj,ej⟩ := mem_filter.mp a
      obtain ⟨ak,ek⟩ := mem_filter.mp b
      exact (only _ aj ej).symm.trans (only _ ak ek)
    omega
  exact all.symm.trans_le (Nat.add_le_add tested (card_le_card rest))

theorem two_long (many : 2≤D.card) :
    2≤(D.filter (fun i => D.card-1≤P.depth (code i))).card := by
  have h := tail_count data sep total (D.card-2) (by omega)
  have eq : D.filter (fun i => D.card-2<P.depth (code i))=D.filter (fun i => D.card-1≤P.depth (code i)) := by
    ext i
    rw [mem_filter,mem_filter]
    exact and_congr_right (fun _ => by omega)
  rw [eq] at h
  omega

theorem worst (nonempty : D.Nonempty) : ∃ i∈D, D.card-1≤P.depth (code i) := by
  by_cases many : 2≤D.card
  · obtain ⟨i,m⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0<2) (two_long data sep total many))
    exact ⟨i,mem_filter.mp m⟩
  obtain ⟨i,m⟩ := nonempty
  exact ⟨i,m,by omega⟩

end
end CoastlineQ.Own.Needle
#print axioms CoastlineQ.Own.Needle.success
#print axioms CoastlineQ.Own.Needle.tail_count
#print axioms CoastlineQ.Own.Needle.worst
