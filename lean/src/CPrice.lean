import CGrid

/-! A clock-price lower bound on the genuine compiled Board. No
geometric action by the machine is assumed. The restriction is only
which column observations can be distinguished on a fixed row. -/
namespace KnotRoundTrip.Next.Cost
open Complexity BarrierRoundTrip
open PNP.TriangleSimulation (Probe)
open Thread (candidate best ports Built)
open Stars (W)
open Plain (sound discarded price)
open Compare (Eligible)
open Grid (volume)
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J]

def matchSet (p : J → Probe) (X Y : I → W) (i : I) :=
  Finset.univ.filter fun j => ∀ a, (p a).answer (pair (X i) (Y j)) =
    (p a).answer (pair (X i) (Y i))

def respects (p : J → Probe) (F G : W → W) (x : W) (d : W → Bool) :=
  ∀ a ∈ ports x, ∀ b ∈ ports x,
    (∀ j, (p j).answer (pair (F x) (G a))=(p j).answer (pair (F x) (G b))) → d a=d b

/-- The same bad row for *all* sound decision functions respecting
the indicated observations. F and G act separately. -/
theorem lost {p : J → Probe} {F G : W → W} (X Y : I → W)
    (top : ∀ i, best (X i) (Y i)) (fit : ∀ i j, Y j∈ports (X i))
    (inj : Function.Injective Y) (i : I) {y : W} (ok : Built (X i) y)
    {d : W → Bool} (good : sound (X i) y d)
    (agree : respects p F G (X i) d) :
    2*(matchSet p (F ∘ X) (G ∘ Y) i).card ≤ price (X i) y d+1 := by
  let T := matchSet p (F ∘ X) (G ∘ Y) i
  have hole := (Thread.missing ok _).mpr (top i)
  have stop := Plain.says_no ok hole _ good
  have sub : (T.erase i).image Y ⊆ discarded (X i) y d := by
    intro a m
    obtain ⟨j,h,rfl⟩ := Finset.mem_image.mp m
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp h
    have e := (Finset.mem_filter.mp mem).2
    have drop := agree _ (fit i j) _ (fit i i) e
    have vertex := (ok.2.1 _).mpr (Thread.allowed.mp (fit i j))
    have live : Stars.live y (Y j) := Classical.byContradiction fun no =>
      ne (inj ((Thread.singleton ok hole _).mp ⟨vertex,no⟩))
    exact Finset.mem_filter.mpr ⟨fit i j,drop.trans stop,live⟩
  have le := Finset.card_le_card sub
  have atI : i∈T := Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩
  rw [Finset.card_image_of_injective _ inj,Finset.card_erase_of_mem atI] at le
  rw [Plain.amount ok]
  change 2*T.card≤_
  omega

theorem move_peak (p : J → Probe) (h : ∀ j, Eligible (p j)) (b n : ℕ)
    (room : volume p*b<n) :
    ∃ i : Fin n, ∀ y, Built (Peak.source i) y →
      price (Peak.source i) y (Peak.refusal (Peak.source i))=1 ∧
      ∀ d, sound (Peak.source i) y d → respects p id id (Peak.source i) d →
        1+2*b ≤ price (Peak.source i) y d := by
  obtain ⟨i,big⟩ := Grid.uniform p h (@Peak.source n) (@Peak.addr n)
    (fun _ _ => by rw [Peak.length,Peak.length])
    (fun _ _ => by rw [Peak.width,Peak.width]) b (by rwa [Fintype.card_fin])
  refine ⟨i,fun y ok => ⟨Peak.one i ok,fun d good agree => ?_⟩⟩
  have le := lost Peak.source Peak.addr Peak.highest Peak.fit Peak.inject i ok good agree
  change 2*(Finset.univ.filter fun j => ∀ a, (p a).answer
    (pair (Peak.source i) (Peak.addr j))=(p a).answer (pair (Peak.source i) (Peak.addr i))).card ≤
    price (Peak.source i) y d+1 at le
  omega

theorem many (p : J → Probe) (h : ∀ j, Eligible (p j)) (b : ℕ) :
    ∃ x : W, ∀ y, Built x y →
      price x y (Peak.refusal x)=1 ∧
      ∀ d, sound x y d → respects p id id x d → 1+2*b ≤ price x y d := by
  obtain ⟨i,e⟩ := move_peak p h b (volume p*b+1) (Nat.lt_succ_self _)
  exact ⟨_,e⟩

theorem multiple_lengths (p : J → Probe) (h : ∀ j, Eligible (p j)) (X Y : I → W)
    (M N b : ℕ) (lx : ∀ i, (X i).length≤M) (ly : ∀ i, (Y i).length≤N)
    (room : (M+1)*(N+1)*volume p*b<Fintype.card I) :
    ∃ i, b < (matchSet p X Y i).card := by
  let ref := fun n => List.replicate n false
  choose key hit using fun n j => Grid.encode (p j) (h j) (ref n)
  let k := fun i : I => (((⟨(X i).length,Nat.lt_succ_of_le (lx i)⟩ : Fin (M+1)),
      (⟨(Y i).length,Nat.lt_succ_of_le (ly i)⟩ : Fin (N+1))),
    (fun j => key (X i).length j (Y i) : Grid.Code p))
  obtain ⟨i,m⟩ := Grid.large k b
    (by rwa [Fintype.card_prod,Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Grid.count])
  refine ⟨i,m.trans_le (Finset.card_le_card ?_)⟩
  intro j hj
  have e := (Finset.mem_filter.mp hj).2
  have left : (X j).length=(X i).length := congrArg (fun t => t.1.1.val) e
  have right : (Y j).length=(Y i).length := congrArg (fun t => t.1.2.val) e
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun a => ?_⟩
  have v : key (X j).length a (Y j)=key (X i).length a (Y i) := congrFun (congrArg Prod.snd e) a
  rw [left] at v
  exact hit _ a _ _ _ List.length_replicate right v

/-- Obstruction on an arbitrary family of genuine maxima. -/
theorem family (p : J → Probe) (h : ∀ j, Eligible (p j)) (F G : W → W)
    (X Y : I → W) (top : ∀ i, best (X i) (Y i)) (fit : ∀ i j, Y j∈ports (X i))
    (inj : Function.Injective Y)
    (M N b : ℕ) (lx : ∀ i, (F (X i)).length≤M) (ly : ∀ i, (G (Y i)).length≤N)
    (room : (M+1)*(N+1)*volume p*b<Fintype.card I) :
    ∃ i, ∀ y, Built (X i) y → ∀ d, sound (X i) y d → respects p F G (X i) d →
      1+2*b ≤ price (X i) y d := by
  obtain ⟨i,big⟩ := multiple_lengths p h (F ∘ X) (G ∘ Y) M N b lx ly room
  refine ⟨i,fun _ ok _ good agree => ?_⟩
  have le := lost X Y top fit inj i ok good agree
  omega

end
end KnotRoundTrip.Next.Cost
