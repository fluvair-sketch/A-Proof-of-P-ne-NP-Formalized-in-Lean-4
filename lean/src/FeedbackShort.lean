import FeedbackTwist

/-! A shortest negative walk has no repeated underlying coordinate before return. Its length is at most the number of physical row bits, not the number of full challenge words. -/
namespace KnotRoundTrip.Next.Feedback
open scoped Classical
noncomputable section

variable {I : Type} {f : Network I} {x y : Atom I} {v : ℕ → Atom I} {n m i j : ℕ}
def walk (f : Network I) (v : ℕ → Atom I) (n : ℕ) :=
  ∀ i < n, edge f (v i) (v (i+1))
def circuit (f : Network I) (v : ℕ → Atom I) (n : ℕ) :=
  walk f v n ∧ v n=opp (v 0)

theorem linear (h : reaches f x y) :
    ∃ n v, v 0=x ∧ v n=y ∧ walk f v n := by
  induction h with
  | refl => exact ⟨0,fun _ => x,rfl,rfl,fun _ q => by omega⟩
  | @tail a b g e ih =>
    obtain ⟨n,u,r,s,p⟩ := ih
    let v := fun k => if k≤n then u k else b
    refine ⟨n+1,v,by simp [v,r],by simp [v],fun i k => ?_⟩
    rcases lt_or_eq_of_le (Nat.le_of_lt_succ k) with y|rfl
    · rw [show v i=u i from ite_eq_left y.le,show v (i+1)=u (i+1) from ite_eq_left y]
      exact p i y
    simpa [v,s] using e

theorem remove_loop (g : circuit f v n) (a : i<j) (b : j<n) (e : v i=v j) :
    ∃ u, circuit f u (n-(j-i)) := by
  let u := fun k => if k ≤ i then v k else v (k+(j-i))
  refine ⟨u,?_,?_⟩
  · intro k p
    by_cases w : k < i
    · rw [show u k=v k from ite_eq_left w.le,show u (k+1)=v (k+1) from ite_eq_left w]
      exact g.1 _ (by omega)
    have h : u k=v (k+(j-i)) := by
      by_cases r : k=i
      · subst k;rw [show u i=v i from ite_eq_left le_rfl,show i+(j-i)=j by omega,e]
      exact ite_eq_right (by omega)
    rw [h,show u (k+1)=v (k+1+(j-i)) from ite_eq_right (by omega),
      show k+1+(j-i)=k+(j-i)+1 by omega]
    exact g.1 _ (by omega)
  rw [show u (n-(j-i))=v (n-(j-i)+(j-i)) from ite_eq_right (by omega),
    show n-(j-i)+(j-i)=n by omega,show u 0=v 0 from ite_eq_left (Nat.zero_le _)]
  exact g.2

theorem cut_loop (g : circuit f v n) (a : i<j) (b : j<n) (e : v j=opp (v i)) :
    ∃ u, circuit f u (j-i) := by
  refine ⟨fun k => v (i+k),fun k t => ?_,?_⟩
  · change edge f (v (i+k)) (v (i+(k+1)))
    rw [←Nat.add_assoc];exact g.1 _ (by omega)
  change v (i+(j-i))=opp (v (i+0))
  rw [Nat.add_zero,show i+(j-i)=j by omega];exact e

theorem shortest (h : negative f) :
    ∃ n v, circuit f v n ∧ 0<n ∧ Function.Injective (fun i : Fin n => (v i).1) := by
  obtain ⟨x,t⟩ := h
  obtain ⟨m,u,r,w,s⟩ := linear t
  have ex : ∃ n, ∃ v, circuit f v n := ⟨m,u,s,by rw [r,w]⟩
  let n := Nat.find ex
  obtain ⟨v,h⟩ := Nat.find_spec ex
  have pos : 0<n := by
    by_contra! y
    have g : v n=opp (v 0) := h.2
    rw [Nat.eq_zero_of_le_zero y] at g
    exact (by decide : ∀ a : Bool, a≠(!a)) (v 0).2 (congrArg Prod.snd g)
  have diff (i j) (a : i<j) (b : j<n) (eq : (v i).1=(v j).1) : False := by
    by_cases c : (v i).2=(v j).2
    · exact Nat.find_min ex (by change n-(j-i)<n;omega) (remove_loop h a b (Prod.ext eq c))
    have q : v j=opp (v i) := Prod.ext eq.symm
      ((by decide : ∀ a b : Bool, a≠b → b=(!a)) _ _ c)
    exact Nat.find_min ex (by change j-i<n;omega) (cut_loop h a b q)
  refine ⟨n,v,h,pos,fun i j e => Fin.ext ?_⟩
  rcases lt_trichotomy i.val j.val with a|a|a
  · exact (diff _ _ a j.isLt e).elim
  · exact a
  exact (diff _ _ a i.isLt e.symm).elim

theorem signed_word (h : walk f v n) :
    ∃ w, Route f (v 0) (v n) w ∧ w.length=n := by
  induction n with
  | zero => exact ⟨[],.start,rfl⟩
  | succ n ih =>
    obtain ⟨w,t,l⟩ := ih (fun i b => h _ (by omega))
    exact ⟨_,.step t (h n (Nat.lt_succ_self n)),by rw [List.length_cons,l]⟩

theorem short [Fintype I] (h : ¬∃ x, f x=x) :
    ∃ n v w, circuit f v n ∧ 0<n ∧ n≤Fintype.card I ∧
    Function.Injective (fun i : Fin n => (v i).1) ∧
    Route f (v 0) (opp (v 0)) w ∧ w.length=n ∧ w.count true%2=1 := by
  obtain ⟨n,v,s,p,l⟩ := shortest (negative_of_no_fixed h)
  obtain ⟨w,g,t⟩ := signed_word s.1
  rw [s.2] at g
  have q := Fintype.card_le_of_injective _ l
  rw [Fintype.card_fin] at q
  refine ⟨n,v,w,s,p,q,l,g,t,?_⟩
  rw [mod_two,xor g]
  exact (by decide : ∀ a : Bool, (a ^^ (!a)).toNat=1) _

end
end KnotRoundTrip.Next.Feedback
