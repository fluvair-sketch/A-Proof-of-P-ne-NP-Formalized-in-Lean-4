import U38

/-! A connected three-strand closure L = (σ₁³ σ₂)².
It is cut at the first strand. This is a deliberately inserted knot
and is not asserted to be the round-trip's intrinsic knot type. -/
namespace KnotRoundTrip.Next.Universal.Small
open Palette (Edge edge indexing)
abbrev Three (A : Type) := A × A × A

def c1 (x : Three Shade) := ((B x.1 x.2.1).1,(B x.1 x.2.1).2,x.2.2)
def c2 (x : Three Shade) : Three Shade := (x.1,B x.2.1 x.2.2)
def half (x : Three Shade) := c2 (c1 (c1 (c1 x)))
def full (a b c : Shade) := half (half (a,b,c))
def closed (a b c : Shade) := (full a b c).2=(b,c)

def l1 (x : Three C) := (mul x.1 x.2.1,x.1,x.2.2)
def block (x : Three C) :=
  let y := l1 (l1 (l1 x))
  (y.1,mul y.2.1 y.2.2,y.2.1)
def end' (i j k : C) := block (block (i,j,k))
def A (x : C) : Shade := .inl (edge x)
def triple (u : Three C) : Three Shade := (A u.1,A u.2.1,A u.2.2)

theorem one (x : Three C) : c1 (triple x)=triple (l1 x) :=
  Prod.ext (read _ _) rfl
theorem segment (x : Three C) : half (triple x)=triple (block x) := by
  rw [half,one,one,one]
  exact Prod.ext rfl (Prod.ext (read _ _) rfl)

theorem physical (i j k : C) : full (A i) (A j) (A k)=triple (end' i j k) := by
  exact (congrArg half (segment (i,j,k))).trans (segment (block (i,j,k)))

def choices (i : C) := ((List.finRange 15) ×ˢ (List.finRange 15)).filter fun u =>
  decide ((end' i u.1 u.2).2=u)
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 16384 in
theorem statistic : ∀ i, (choices i).length=33 := by decide +kernel

theorem preserve (x : Three Shade) :
    flux (c1 x).1 * flux (c1 x).2.1 * flux (c1 x).2.2 =
      flux x.1 * flux x.2.1 * flux x.2.2 ∧
    flux (c2 x).1 * flux (c2 x).2.1 * flux (c2 x).2.2 =
      flux x.1 * flux x.2.1 * flux x.2.2 := by
  simp only [c1,c2,B,op,tracks,conj,inv_mul_cancel_right]
  constructor <;> group

def product (x : Three Shade) := flux x.1*flux x.2.1*flux x.2.2
theorem preserved (x : Three Shade) : product (half x)=product x :=
  (preserve _).2.trans ((preserve _).1.trans ((preserve _).1.trans (preserve _).1))

theorem out {a : Edge} {b c : Shade} (e : closed (.inl a) b c) :
    (full (.inl a) b c).1=.inl a := by
  have h : product (full (.inl a) b c)=product (.inl a,b,c) :=
    (preserved _).trans (preserved _)
  unfold product at h
  rw [show (full (.inl a) b c).2=(b,c) from e] at h
  exact code (mul_right_cancel (mul_right_cancel h))

def live : Shade → Bool
  | .inl _ => true | .inr _ => false
theorem same (a b : Shade) : live (op a b)=live b := by
  cases b <;> rfl
theorem forced {a b c : Shade} (h : closed a b c) :
    live a=live b ∧ live b=live c := by
  have e := congrArg (fun u : Shade × Shade => (live u.1,live u.2)) h
  simp only [full,half,c1,c2,B,same,Prod.mk.injEq] at e
  exact e

theorem passive {p : Passive} {b c : Shade} (h : closed (.inr p) b c) :
    b=.inr p ∧ c=.inr p ∧ (full (.inr p) b c).1=.inr p := by
  obtain ⟨a,z⟩ := forced h
  rcases b with u|v
  · contradiction
  rcases c with u|w
  · contradiction
  simp only [closed,full,half,c1,c2,B,over,Prod.mk.injEq,Sum.inr.injEq] at h ⊢
  grind

open scoped Classical
noncomputable section
def solutions (a : Shade) := Finset.univ.filter (fun w : Shade × Shade => closed a w.1 w.2)
def showPair (u : C × C) : Shade × Shade := (A u.1,A u.2)
theorem thin : Function.Injective showPair := fun _ _ h =>
  Prod.ext (indexing.injective (Sum.inl.inj (congrArg Prod.fst h)))
    (indexing.injective (Sum.inl.inj (congrArg Prod.snd h)))

theorem many (i : C) : (solutions (A i)).card=33 := by
  have e : solutions (A i)=(choices i).toFinset.image showPair := by
    ext u
    rcases u with ⟨b,c⟩
    simp only [solutions,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_image,
      List.mem_toFinset,choices,List.mem_filter,decide_eq_true_iff]
    constructor
    · intro h
      obtain ⟨x,y⟩ := forced h
      rcases b with b|b
      · rcases c with c|c
        · obtain ⟨j,rfl⟩ := indexing.surjective b
          obtain ⟨k,rfl⟩ := indexing.surjective c
          refine ⟨(j,k),⟨by simp,?_⟩,rfl⟩
          change (full (A i) (A j) (A k)).2=showPair (j,k) at h
          rw [physical] at h
          exact thin h
        · contradiction
      · contradiction
    · rintro ⟨⟨j,k⟩,⟨_,v⟩,e⟩
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (A j,A k)=(b,c) from e)
      rw [closed,physical]
      exact congrArg showPair v
  have nd : (choices i).Nodup :=
    ((List.nodup_finRange 15).product (List.nodup_finRange _)).filter _
  rw [e,Finset.card_image_of_injective _ thin,List.toFinset_card_of_nodup nd,statistic]

theorem single (p : Passive) : solutions (.inr p)={(Sum.inr p,Sum.inr p)} := by
  ext ⟨b,c⟩
  rw [solutions,Finset.mem_filter,Finset.mem_singleton,Prod.mk.injEq]
  constructor
  · rintro ⟨_,v⟩;exact ⟨(passive v).1,(passive v).2.1⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨Finset.mem_univ _,by simp only [closed,full,half,c1,c2,B,over]⟩

theorem weight33 (x : Shade) :
    (solutions x).card=(if live x then 33 else 1) ∧
    ∀ a b, closed x a b → (full x a b).1=x := by
  cases x with
  | inl a =>
    obtain ⟨i,rfl⟩ := indexing.surjective a
    exact ⟨many i,fun _ _ h => out h⟩
  | inr p =>
    exact ⟨by rw [single,Finset.card_singleton];rfl,fun _ _ h => (passive h).2.2⟩

end
end KnotRoundTrip.Next.Universal.Small
