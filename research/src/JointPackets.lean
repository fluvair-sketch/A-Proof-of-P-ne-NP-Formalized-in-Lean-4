import DenseLimit
import QuadBound
import FlowRoundTrip

/-! Many separate deterministic observers. Each sees the WHOLE
printed input. A record contains the answer and the crossing states
at one particular cut. There is no restriction on communicated or
stored information other than the actual time-space charge. -/
namespace KnotRoundTrip.Next.JointObservation
open Complexity BarrierRoundTrip Finset
open Stars (W)
open scoped Classical
noncomputable section

abbrev Message := List (Fin 2)
variable {b s : ℕ}

structure Alphabet (s b : ℕ) where
  encode : Fin s → Message
  size : ∀ i, (encode i).length=b
  inj : Function.Injective encode

theorem alphabet (h : s≤2^b) : Nonempty (Alphabet s b) := by
  have e : Fintype.card (Fin s)≤Fintype.card (Fin b → Fin 2) := by
    simpa only [Fintype.card_fin,Fintype.card_fun] using h
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le e
  exact ⟨⟨fun i => List.ofFn (f i),fun _ => List.length_ofFn,
    fun _ _ t => f.injective (List.ofFn_injective t)⟩⟩

namespace Alphabet
variable (d : Alphabet s b)
def body : List (Fin s) → Message
  | [] => [0]
  | x::t => 1::(d.encode x ++ body t)
def issue (v : Bool) (w : List (Fin s)) : Message :=
  (if v then 1 else 0)::d.body w

theorem size_body (w : List (Fin s)) :
    (d.body w).length=(b+1)*w.length+1 := by
  induction w with
  | nil => simp [body]
  | cons a w ih =>
    rw [body,List.length_cons,List.length_append,d.size,ih,List.length_cons,Nat.mul_succ];omega

theorem cost (v : Bool) (w : List (Fin s)) :
    (d.issue v w).length=(b+1)*w.length+2 := by
  rw [issue,List.length_cons,size_body]

theorem cancel (u v : List (Fin s)) (e : d.body u <+: d.body v) : u=v := by
  obtain ⟨w,h⟩ := e
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => rfl
    | cons a v =>
      rw [body,body,List.cons_append] at h
      exact (show (0:Fin 2)≠1 by decide) (List.cons.inj h).1 |>.elim
  | cons a u ih =>
    cases v with
    | nil =>
      rw [body,body,List.cons_append] at h
      exact (show (1:Fin 2)≠0 by decide) (List.cons.inj h).1 |>.elim
    | cons k v =>
      rw [body,body,List.cons_append,List.append_assoc] at h
      have t := (List.cons.inj h).2
      have e : d.encode a=d.encode k := by
        have q := congrArg (List.take b) t
        have read (x : Fin s) (y : Message) : (d.encode x++y).take b=d.encode x := by
          simpa only [d.size] using
            (show (d.encode x++y).take (d.encode x).length=d.encode x from List.take_left)
        rw [read,read] at q
        exact q
      have p := d.inj e
      rw [e] at t
      exact congrArg₂ List.cons p (ih _ (List.append_cancel_left t))

theorem parse {u v : List (Fin s)} {a c : Bool}
    (e : d.issue a u <+: d.issue c v) : a=c ∧ u=v := by
  obtain ⟨w,h⟩ := e
  rw [issue,issue,List.cons_append] at h
  obtain ⟨l,t⟩ := List.cons.inj h
  have x : a=c := by cases a <;> cases c <;> first | rfl | exact False.elim (by revert l;decide)
  exact ⟨x,d.cancel _ _ ⟨w,t⟩⟩
end Alphabet

variable {A : Type} {c x y : ℕ} {R Q : A → A → Prop}
def Evidence (c : ℕ) (R : A → A → Prop) (x : ℕ) :=
  ∃ f : Fin c → A → Message,
    (∀ a, (∑ i,(f i a).length)≤x) ∧
    ∀ i a b, f i a <+: f i b → f i a=f i b ∧ R a b

theorem empty (c : ℕ) (A : Type) : Evidence c (fun _ _ : A => True) 0 :=
  ⟨fun _ _ => [],fun _ => by simp,fun _ _ _ _ => ⟨rfl,True.intro⟩⟩

theorem join (r : Evidence c R x) (q : Evidence c Q y) :
    Evidence c (fun a b => R a b ∧ Q a b) (x+y) := by
  obtain ⟨f,p,k⟩ := r
  obtain ⟨g,t,m⟩ := q
  refine ⟨fun i a => f i a++g i a,?_,?_⟩
  · intro a
    simp only [List.length_append,sum_add_distrib];exact Nat.add_le_add (p _) (t _)
  intro i a b e
  have l : f i a <+: f i b++g i b := (List.prefix_append _ _).trans e
  have u : f i a=f i b :=
    (List.prefix_or_prefix_of_prefix l (List.prefix_append _ _)).elim
      (fun v => (k i a b v).1) (fun v => (k i b a v).1.symm)
  have h := (k i a b (by rw [u])).2
  obtain ⟨w,v⟩ := e
  dsimp only at v ⊢
  rw [u,List.append_assoc] at v
  have j := m i a b ⟨w,List.append_cancel_left v⟩
  exact ⟨by rw [u,j.1],h,j.2⟩

end
end KnotRoundTrip.Next.JointObservation
