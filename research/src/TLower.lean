import TCuts

/-! Physical time versus the actual surplus on a YES instance.
All program descriptions and the threshold are fixed before the row.
No machine is required to emit a braid or have prescribed internal gates. -/
namespace KnotRoundTrip.Next.Tape
open PNP.ClockBridge
open PNP.TriangleSimulation (orbit)
open Complexity BarrierRoundTrip
open Stars (W)
open Register (Gate)
open Plain (sound)
open Fan (Row Plan count input label substantial old)
open scoped Classical
noncomputable section

variable {t d : ℕ} {P : OneHead} {g : W → W} {D : Gate}

def done (P : OneHead) (D : Gate) (x a : W) (r : ℕ) :=
  P.result (orbit P.next r (P.start (pair x a))).control=some (D x a)
def realizes (P : OneHead) (D : Gate) := ∀ x a, ∃ r, done P D x a r

abbrev Record (P : OneHead) (t d : ℕ) :=
  Fin (spanGap (count t)) × (Fin d → Option (Fin P.states))
def records (P : OneHead) (t d : ℕ) := spanGap (count t)*(P.states+1)^d

theorem number (P : OneHead) (t d : ℕ) :
    Fintype.card (Record P t d)=records P t d := by
  simp [Record,records,Fintype.card_fun]

def seq (P : OneHead) (v : Row t) (p : Plan t) (w : Row t)
    (i : Fin (spanGap (count t))) (r : ℕ) :=
  trail P (boundary (count t) i) r (P.start (pair (input v p) (label w)))

def columns (P : OneHead) (t d : ℕ) (c : Record P t d) :=
  Finset.univ.filter fun w : Row t =>
    ∃ (v : Row t) (p : Plan t) (r : ℕ),
      accepts P (P.start (pair (input v p) (label w))) r ∧
      (seq P v p w c.1 r).length≤d ∧ code P d (seq P v p w c.1 r)=c.2

theorem small_cover (h : realizes P D) (v : Row t) (p : Plan t)
    (i : Fin (spanGap (count t))) (r : ℕ)
    (a : accepts P (P.start (pair (input v p) (label v))) r)
    (l : (seq P v p v i r).length≤d) : Fan.covers (columns P t d) D v p := by
  let c : Record P t d := (i,code P d (seq P v p v i r))
  refine ⟨c,Finset.mem_filter.mpr ⟨Finset.mem_univ _,v,p,r,a,l,rfl⟩,fun w m => ?_⟩
  obtain ⟨v',p',r',a',l',e⟩ := (Finset.mem_filter.mp m).2
  have match' : seq P v p v i r=seq P v' p' w i r' := separate P l l' e.symm
  obtain ⟨s,k⟩ := splice (replace P (Fan.make v p) (Fan.make v' p') (label v) (label w) i)
    a a' match'
  obtain ⟨u,q⟩ := h (input v p) (label w)
  exact consistent q k

def expensive (P : OneHead) (v : Row t) (p : Plan t) (d : ℕ) :=
  ∀ r, accepts P (P.start (pair (input v p) (label v))) r →
    (∀ i, d<(seq P v p v i r).length) ∧
    spanGap (count t)*(d+1)≤r ∧ fullSize t*(d+1)≤110*r

theorem physical (P : OneHead) (pos : 0<t) (d : ℕ)
    (room : records P t d*(4*t)<2^t) :
    ∃ (v : Row t) (p : Plan t),
      Thread.best (input v p) (label v) ∧
      SAT.ThreeSAT.Witness (input v p) [] ∧
      (pair (input v p) (label v)).length=fullSize t ∧
      ∀ g, (∀ x, Thread.Built x (g x)) → ∀ D, realizes P D →
        (∀ x, sound x (g x) (D x)) →
        (∃ r, accepts P (P.start (pair (input v p) (label v))) r) ∧
        (substantial g D v p ∨ expensive P v p d) := by
  have l : Fintype.card (Record P t d)*(4*t)<2^t := by rw [number];exact room
  obtain ⟨v,p,h⟩ := Fan.winner pos (columns P t d) l
  refine ⟨v,p,Fan.highest (Fan.make v p),Guard.empty _,length _ _ _,fun g b D compute safe => ?_⟩
  obtain ⟨u,k⟩ := compute (input v p) (label v)
  have yes := Fan.honest b safe v p
  rw [done,yes] at k
  refine ⟨⟨_,k⟩,or_iff_not_imp_left.mpr fun low r a => ?_⟩
  have high (i) : d < (seq P v p v i r).length :=
    lt_of_not_ge fun small => low (h g b D safe (small_cover compute v p i r a small))
  have amt := at_least P (P.start (pair (input v p) (label v))) (boundary (count t))
      (distinct _) r d high
  refine ⟨high,amt,(Nat.mul_le_mul_right _ (fraction t pos).2).trans ?_⟩
  rw [mul_assoc]
  exact Nat.mul_le_mul_left _ amt

theorem exact_time (compute : realizes P Fan.scan) (pos : 0<t) (d : ℕ)
    (room : records P t d*(4*t)<2^t) :
    ∃ (v : Row t) (p : Plan t),
      (∃ r, accepts P (P.start (pair (input v p) (label v))) r) ∧ expensive P v p d := by
  obtain ⟨v,p,_,_,_,h⟩ := physical P pos d room
  obtain ⟨g,_,b⟩ := Thread.build
  obtain ⟨e,a⟩ := h g b Fan.scan compute (fun _ => Fan.scan_safe (b _))
  refine ⟨v,p,e,a.resolve_left ?_⟩
  intro u
  obtain ⟨many,_,cost,_⟩ := u
  have q : Plain.price (input v p) (g (input v p)) (Fan.scan (input v p))=1 :=
    (Fan.contrast (Fan.make v p) (b _)).1
  have gt := (Nat.two_pow_pos _).trans_le many
  omega

end
end KnotRoundTrip.Next.Tape
