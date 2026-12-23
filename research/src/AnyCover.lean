import AnyFill

/-! A probe of the physical input is checked on a copy-omitted formula. This rule is total on all inputs. Its equality with the full support table is asserted only on yes inputs. -/
namespace KnotRoundTrip.Next.AnyTicket
open Complexity Complexity.SAT BarrierRoundTrip
open Stars (W)
open Shore
open scoped Classical
noncomputable section
variable {n m i j k : ℕ} {φ ψ : CNF} {a b u v : TotalAssignment} {x y z w : W}

open Fourth (nearby)
open Scope (Request satisfied)
variable {p : Key} {r : Request}
def dropKey (z : W) (p : Key) := included (fun q => q≠p) z
def page (z : W) (p : Key) := (dropKey z p).encode
def buf (z : W) (p : Key) := text z ++ page z p ++ [false,false,false]
def pins (r : Request) : Finset ℕ := {r.1.1,r.2.1.1,r.2.2.1}
def onBoard (z : W) (r : Request) := ∀ i∈pins r, i<(text z).length+1
def avoids (p : Key) (r : Request) := ∀ i∈pins r, freeAt p i
def localRun (z : W) (r : Request) (p : Key) (w : W) :=
  partialOK z p (Assignment.get w) ∧ satisfied (Assignment.get w) r
def test (z : W) (r : Request) :=
  ∃ p, avoids p r ∧ nearby (localRun z r p) 24 (Scope.save (buf z p) (blank p))
def possible (z : W) (r : Request) := ∃ a, ok z a ∧ satisfied a r

theorem compatible (h : ∀ i∈pins r, b i=a i) : satisfied b r ↔ satisfied a r := by
  rw [satisfied,satisfied,h _ (by simp [pins] : r.1.1∈pins r),
    h _ (by simp [pins] : r.2.1.1∈pins r),h _ (by simp [pins] : r.2.2.1∈pins r)]
theorem partial_iff : partialOK z p a ↔
    key a=p ∧ CNF.evalTotal a (Scope.source (page z p))=true := by
  rw [page,dropKey,Scope.decoded_input (typed z _),local_parse];rfl
theorem copied (v : partialOK z p a) : partialOK z p (Assignment.get (Scope.save (buf z p) a)) := by
  have h : (page z p).length+1≤(buf z p).length+1 := by simp [buf];omega
  have t (i) (l : i<3) := Scope.stored (buf z p) a
    (show i<(buf z p).length+1 by simp [buf];omega)
  rw [partial_iff] at v ⊢
  rw [Scope.bounded (page z p) _ a (fun _ e => Scope.stored _ _ (e.trans_le h))]
  simpa only [key,t 0 (by decide),t 1 (by decide),t 2 (by decide)] using v

theorem thin_cover (fit : onBoard z r) (v : possible z r) : test z r := by
  obtain ⟨a,h,b⟩ := v
  have n : (pins r).card≤3 := Finset.card_le_three
  obtain ⟨p,_,w⟩ := pick n h
  have m := trimmed h w
  let seed := Scope.save (buf z p) (thin z (pins r) a p)
  have t : localRun z r p seed := by
    refine ⟨copied m,(compatible (a:=a) ?_).mpr b⟩
    intro i e
    have u : i<(buf z p).length+1 := by
      have := fit _ e
      simp only [buf,List.length_append];omega
    exact (Scope.stored _ _ u).trans (preserve w e)
  refine ⟨p,fun _ e => (w _ e).2.1,Fourth.can (S:=region z (pins r)) seed t
    (by simp only [seed,Scope.save,Assignment.ofFn_length]) (small_region _ n) ?_⟩
  intro i l u
  have e : i<(buf z p).length+1 := by simpa only [Scope.save,Assignment.ofFn_length] using l
  unfold seed
  rw [Scope.stored _ _ e,Scope.stored _ _ e,outside u]

theorem unmask (s : Tandem.test z) (v : test z r) : possible z r := by
  obtain ⟨p,d,w⟩ := v
  obtain ⟨a,m,t⟩ := Fourth.exists_entry w
  obtain ⟨b,h,k⟩ := extends_from m s
  exact ⟨b,h,(compatible (fun i e => k i (d _ e))).mpr t⟩
theorem test_exact (s : Tandem.test z) (fit : onBoard z r) : test z r ↔ possible z r :=
  ⟨unmask s,thin_cover fit⟩
theorem witness (fit : onBoard z r) :
    possible z r ↔ ∃ w, ThreeSAT.Witness (text z) w ∧ satisfied (Assignment.get w) r := by
  constructor
  · rintro ⟨a,p,k⟩
    refine ⟨Scope.save (text z) a,?_,(compatible (fun _ h => Scope.stored _ _ (fit _ h))).mpr k⟩
    rw [Scope.passes,decoded,check];exact p
  rintro ⟨_,p,k⟩;exact ⟨_,verified p,k⟩

end
end KnotRoundTrip.Next.AnyTicket
