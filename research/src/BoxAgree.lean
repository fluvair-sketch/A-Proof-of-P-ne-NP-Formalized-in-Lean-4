import BoxDegree

/-! Simultaneous, not marginal, correctness. Reduce each long row
by complementing its variables, using that row's prediction on G.
The product of all the predictions costs at most rD in TOTAL
degree, even if every prediction reads all rows. -/
namespace KnotRoundTrip.Next.BoxParity
open Complexity Complexity.Smolensky Finset
open scoped Classical
noncomputable section
variable {r n H D : ℕ}

def shorten (T : Finset (Fin n)) := if T.card≤n/2 then T else Tᶜ
def needed (T : Finset (Fin n)) (q : Func r n) : Func r n :=
  if T.card≤n/2 then 1 else 1+q

theorem short (T : Finset (Fin n)) : (shorten T).card≤n/2 := by
  rw [shorten]
  split
  · assumption
  rw [card_compl,Fintype.card_fin];omega

theorem spend {q : Func r n} (s : q∈lowDegree (r*n) D) (T : Finset (Fin n)) :
    needed T q∈lowDegree (r*n) D := by
  rw [needed];split
  · exact one_mem_lowDegree _
  exact Submodule.add_mem _ (one_mem_lowDegree _) s

theorem flip {q : Func r n} {x : Point r n} {i : Fin r}
    (p : q x=bitVal (Schnorr.xorBool n (line x i))) (T : Finset (Fin n)) :
    signMonomial (shorten T) (line x i)*needed T q x=signMonomial T (line x i) := by
  rw [shorten,needed]
  split
  · exact mul_one _
  rw [Pi.add_apply,Pi.one_apply,p,←signMonomial_univ,←signMonomial_mul_compl T]
  conv_lhs => rw [mul_left_comm,←sq,signMonomial_sq,mul_one]

def predicts (G : Finset (Point r n)) (q : Fin r → Func r n) :=
  ∀ x∈G, ∀ i, q i x=bitVal (Schnorr.xorBool n (line x i))
variable {q : Fin r → Func r n} {G : Finset (Point r n)}

theorem reduce (l : ∀ i, q i∈lowDegree (r*n) D) (a : predicts G q) (S : Keys r n) :
    hit G (n/2+r*D) (signMonomial S) := by
  let F := fun i => needed (slice S i) (q i)
  let s := fun i => shorten (slice S i)
  have t : valid (n/2) (pack s) := by
    intro i
    rw [restore];exact short _
  have k : ∏ i, F i∈lowDegree (r*n) (r*D) := by
    have h := prod_mem_lowDegree univ F (a:=D) fun i _ => spend (l i) _
    simpa only [card_univ,Fintype.card_fin] using h
  refine ⟨_,extend r n (n/2) (r*D) (Submodule.mul_mem_mul (phase t) k),?_⟩
  intro x e
  rw [Pi.mul_apply,Finset.prod_apply,factors,←Finset.prod_mul_distrib]
  have u : (∏ i, signMonomial (s i) (line x i)*F i x) =
      ∏ i, signMonomial (slice S i) (line x i) :=
    Finset.prod_congr rfl fun i _ => flip (a x e i) (slice S i)
  exact u.trans ((factors (slice S) x).symm.trans (by rw [inverse]))

theorem arbitrary (l : ∀ i, q i∈lowDegree (r*n) D) (a : predicts G q) (f : Func r n) :
    hit G (n/2+r*D) f := by
  have m := lowDegree_le_signSpan _ (mem_lowDegree_self f)
  induction m using Submodule.span_induction with
  | mem g hg =>
    obtain ⟨S,_,rfl⟩ := hg
    exact reduce l a S
  | zero => exact ⟨_,Submodule.zero_mem _,fun _ _ => rfl⟩
  | add f g _ _ u v =>
    obtain ⟨p,h,e⟩ := u
    obtain ⟨j,m,t⟩ := v
    exact ⟨_,Submodule.add_mem _ h m,fun x k => by simp [e x k,t x k]⟩
  | smul c f _ u =>
    obtain ⟨p,h,e⟩ := u
    exact ⟨_,Submodule.smul_mem _ c h,fun x k => by simp [e x k]⟩

theorem joint (l : ∀ i, q i∈lowDegree (r*n) D) (a : predicts G q) :
    G.card ≤ (small n (n/2+r*D)).card^r :=
  dimension G (arbitrary l a)

end
end KnotRoundTrip.Next.BoxParity
