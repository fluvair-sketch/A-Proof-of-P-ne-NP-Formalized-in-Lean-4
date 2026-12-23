import OwnCubeQuarterData

/-! At least one quarter of the free words are centers. Each core and
    each string within the original budget have a row that fails without
    any change of code on at least a quarter of the equal-length pages. -/
namespace CoastlineQ.Own.Cube.Quarter
open Complexity Complexity.TM
open PNPBlueprint.FixedAlternation
open KnotRoundTrip.Next Feedback.Native
open Coast.Native (words words_iff)
open FinalWeave.Cube (Core)
open scoped Classical
noncomputable section

variable {k n : ℕ} {A : TM k} {x : Qualified A} {s c r : W} {L H T : Finset W}

private theorem collect (all : All A n) (hs : s∈words n)
    (page : Shore.page A x.val=Cylinder.code A s)
    (typed : r.length=Shore.width (Shore.page A x.val))
    (fee : c.length≤(Shore.page A x.val).length^3) (miss : ¬demand (Shore.page A x.val) c r)
    (V : Finset W) (sub : V⊆words n) (count : 2^(n-2)≤V.card)
    (move : ∀ v∈V, ∀ j, Shore.page A j=Cylinder.code A v → s.length=v.length →
      Migrate.Same A x.val j → ¬demand (Shore.page A j) c r) :
    ∃ D, Donors A n s c r D := by
  have inc : insert s V⊆words n := Finset.insert_subset hs sub
  refine ⟨insert s V,inc,count.trans (Finset.card_le_card (Finset.subset_insert ..)),
    Finset.mem_insert_self ..,fun v hv => ?_⟩
  have len := ((words_iff n s).mp hs).trans ((words_iff n v).mp (inc hv)).symm
  have get : ∃ y : Qualified A, Shore.page A y.val=Cylinder.code A v ∧
      ¬demand (Shore.page A y.val) c r := by
    rcases Finset.mem_insert.mp hv with rfl|inV
    · exact ⟨x,page,miss⟩
    obtain ⟨y,there⟩ := all v (sub inV)
    exact ⟨y,there,move v inV y.val there len (Hull.same A page there len)⟩
  obtain ⟨y,there,bad⟩ := get
  have same := Hull.same A page there len
  have valid : Shore.page A y.val∈Shore.dom := NativeSafety.uniformCompactDomain_own A y.val
  rw [←page,←there]
  exact ⟨⟨y,rfl⟩,same,typed.trans (Migrate.fields A same).2.2,
    fee.trans_eq (congrArg (fun m : ℕ => m^3) same),bad,
    fun ok => bad ((Shore.applies ..).mpr ⟨valid,ok⟩)⟩

theorem at_center (all : All A n) (big : 131072≤n) (hs : s∈words n)
    (page : Shore.page A x.val=Cylinder.code A s)
    (left : L⊆words n) (right : H⊆words n)
    (lc : 2^(n-2)≤L.card) (hc : 2^(n-2)≤H.card)
    (lo : ∀ v∈L, Nat.fromBitsLE v < Nat.fromBitsLE s)
    (hi : ∀ v∈H, Nat.fromBitsLE s < Nat.fromBitsLE v)
    (core : Core (Cylinder.code A s) T) (fee : c.length≤(Cylinder.code A s).length^3) :
    ∃ r∈T, ¬demand (Cylinder.code A s) c r ∧ ∃ V, Donors A n s c r V := by
  have len := (words_iff n s).mp hs
  have large : 131072≤(Shore.page A x.val).length := by
    rw [page,Cylinder.size,len]
    exact big.trans (Nat.le_add_left ..)
  rw [←page] at core fee
  obtain ⟨r,hit,miss,cases⟩ := refusal (x:=x) large core fee
  refine ⟨r,hit,by rwa [←page],?_⟩
  have send := collect (x:=x) all hs page (core.typed r hit) fee miss
  rcases cases with prior|later|⟨i,j,matching⟩
  · apply send L left lc
    intro v hv d there eq same
    exact prior d ((Hull.ordered A there page eq.symm).mpr (lo v hv).le) same
  · apply send H right hc
    intro v hv d there eq same
    exact later d ((Hull.ordered A page there eq).mpr (hi v hv).le) same
  obtain ⟨V,sub,count,agree⟩ := Free.fix s {i,j}
  rw [len] at sub count
  have two : ({i,j} : Finset ℕ).card≤2 := Finset.card_le_two
  apply send V sub ((Nat.pow_le_pow_right (by decide) (by omega)).trans count)
  intro v hv d there eq same
  exact matching d same
    ⟨Hull.agrees A page there eq (agree v hv i (by simp)).symm,
     Hull.agrees A page there eq (agree v hv j (by simp)).symm⟩

theorem quarter (A : TM k) (speed : fast A) :
    ∃ N, ∀ n≥N, ∃ M : Finset W, M⊆words n ∧ 2^(n-2)≤M.card ∧
      ∀ s∈M, ∃ x : Qualified A, Shore.page A x.val=Cylinder.code A s ∧
        ∀ T : Finset W, Core (Cylinder.code A s) T →
        ∀ c : W, c.length≤(Cylinder.code A s).length^3 →
        ∃ r∈T, ¬demand (Cylinder.code A s) c r ∧ ∃ V, Donors A n s c r V := by
  obtain ⟨N,full⟩ := ready A speed
  refine ⟨N,fun n enough => ?_⟩
  obtain ⟨big,all⟩ := full n enough
  obtain ⟨M,L,H,sub,left,right,mc,lc,hc,order⟩ := Free.many_middle n (by omega)
  refine ⟨M,sub,mc.ge,fun s hs => ?_⟩
  obtain ⟨x,page⟩ := all s (sub hs)
  obtain ⟨lo,hi⟩ := order s hs
  exact ⟨x,page,fun _ core _ fee =>
    at_center (x:=x) all big (sub hs) page left right lc.ge hc.ge lo hi core fee⟩

end
end CoastlineQ.Own.Cube.Quarter
#print axioms CoastlineQ.Own.Cube.Quarter.at_center
#print axioms CoastlineQ.Own.Cube.Quarter.quarter
