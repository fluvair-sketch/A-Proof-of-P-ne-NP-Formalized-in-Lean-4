import MixedData

/-! A single changing coordinate in the relevant prefix, then three
free coordinates in that same residue class. The pivot is chosen once,
before the depth of the candidate panel. -/
namespace BarrierRoundTrip.Mixed
open LivePairs (Query yes)
open Complexity.SAT
open Weave.OddCube (Corner origin)

private theorem clause_bound (c : Clause) : 2 * c.maxVar ≤ c.encode.length := by
  induction c with
  | nil => simp
  | cons l ls ih =>
    simp only [Clause.maxVar_cons,Clause.encode_cons,List.length_append,List.length_cons,
      List.length_nil,doubleBits_length,Lit.encodeRaw_length]
    omega

theorem variable_bound (φ : CNF) : 2 * φ.maxVar ≤ φ.encode.length := by
  induction φ with
  | nil => simp
  | cons c cs ih =>
    have first := clause_bound c
    simp only [CNF.maxVar_cons,CNF.encode_cons,List.length_append,List.length_cons,List.length_nil]
    omega

/-- After the core, every suffix below the legal length cap preserves
the verdict of a prefix, even if some satisfying witnesses are shorter. -/
theorem stable (q : Query) (p t : W) (coreFits : core q ≤ p.length)
    (cap : (p ++ t).length ≤ q.1.length + 1) :
    yes (q.1,p ++ t) ↔ yes (q.1,p) := by
  constructor
  · rintro ⟨w,hw,hp⟩
    exact ⟨w,hw,(List.prefix_append _ _).trans hp⟩
  · rintro ⟨w,⟨⟨φ,hφ,_,ev⟩,syntaxOK⟩,tail,rfl⟩
    have bound := variable_bound φ
    have inside : φ.maxVar < p.length := by
      change q.1 = φ.encode at hφ
      unfold core at coreFits
      rw [hφ] at coreFits
      omega
    change CNF.eval (p ++ tail) φ = true at ev
    have old := CNF.eval_take (p ++ tail) φ p.length inside
    rw [List.take_left,ev] at old
    refine ⟨p ++ t,⟨⟨φ,hφ,cap,?_⟩,syntaxOK⟩,List.prefix_rfl⟩
    rw [← CNF.eval_take _ _ p.length inside,List.take_left,old]

private theorem take_core (q : Query) (a : W) (len : a.length = q.1.length+1) :
    yes (q.1,a.take (core q)) ↔ yes (q.1,a) := by
  have result := stable q (a.take (core q)) (a.drop (core q))
    (by rw [List.length_take,len]; unfold core; omega)
    (by rw [List.take_append_drop,len])
  rw [List.take_append_drop] at result
  exact result.symm

private theorem full_yes {q : Query} (h : yes q) :
    ∃ a : W, a.length = q.1.length+1 ∧ q.2 <+: a ∧ yes (q.1,a) := by
  obtain ⟨w,⟨⟨φ,code,le,ok⟩,syntaxOK⟩,pre⟩ := h
  let n := q.1.length+1-w.length
  let a := w ++ List.replicate n false
  have length : a.length = q.1.length+1 := by
    simp only [a,n,List.length_append,List.length_replicate]
    omega
  exact ⟨a,length,pre.trans (List.prefix_append _ _),a,
    ⟨⟨φ,code,length.le,(CNF.eval_append_replicate_false w n φ).trans ok⟩,syntaxOK⟩,
    List.prefix_rfl⟩

private theorem full_no {q : Query} {b : W} (length : b.length = q.1.length+1)
    (bad : ¬ThreeSAT.Witness q.1 b) : ¬yes (q.1,b) := by
  rintro ⟨w,hw,tail,rfl⟩
  have le := ThreeSAT.witness_length_le q.1 (b++tail) hw
  rw [List.length_append] at le
  have zero : tail = [] := List.length_eq_zero_iff.mp (by omega)
  exact bad (by simpa [zero] using hw)

/-- Walk along the subcube of all assignments extending r. The first
change of truth isolates a coordinate and still extends the same r. -/
private theorem edge (P : W → Prop) (r a b : W) (l : a.length = b.length)
    (pos : P (r ++ a)) (neg : ¬P (r ++ b)) :
    ∃ (v : ℕ) (u w : W), r <+: u ∧ r <+: w ∧
      u.length = r.length+a.length ∧ w.length = r.length+a.length ∧
      P u ∧ ¬P w ∧ ∀ j, u[j]? ≠ w[j]? → j=v := by
  induction a generalizing r b with
  | nil =>
    have e : b = [] := List.length_eq_zero_iff.mp l.symm
    exact (neg (e.symm ▸ pos)).elim
  | cons x xs ih =>
    cases b with
    | nil => simp at l
    | cons y ys =>
      by_cases mid : P (r ++ y::xs)
      · have left : P ((r ++ [y]) ++ xs) := by simpa using mid
        have right : ¬P ((r ++ [y]) ++ ys) := by simpa using neg
        obtain ⟨v,u,w,pre,pre',lu,lw,p,n,agree⟩ :=
          ih (r ++ [y]) ys (by simpa using l) left right
        refine ⟨v,u,w,(List.prefix_append r [y]).trans pre,
          (List.prefix_append r [y]).trans pre',?_,?_,p,n,agree⟩ <;>
          simp only [List.length_append,List.length_cons,List.length_nil] at * <;> omega
      · refine ⟨r.length,r ++ x::xs,r ++ y::xs,List.prefix_append _ _,
          List.prefix_append _ _,List.length_append,by simp,pos,mid,?_⟩
        intro j diff
        rcases Nat.lt_trichotomy j r.length with earlier | eq | later
        · rw [List.getElem?_append_left earlier,List.getElem?_append_left earlier] at diff
          exact (diff rfl).elim
        · exact eq
        · rw [List.getElem?_append_right later.le,List.getElem?_append_right later.le] at diff
          obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show j-r.length ≠ 0 by omega)
          rw [e] at diff
          exact (diff rfl).elim

theorem pivot {q : Query} (h : mixed q) :
    ∃ (v : ℕ) (u w : W), q.2 <+: u ∧ q.2 <+: w ∧
      u.length = core q ∧ w.length = core q ∧
      yes (q.1,u) ∧ ¬yes (q.1,w) ∧ ∀ j, u[j]? ≠ w[j]? → j=v := by
  obtain ⟨ok,b,lb,pb,no⟩ := h
  obtain ⟨a,la,pa,yesA⟩ := full_yes ok
  have pos := (take_core q a la).mpr yesA
  have neg := mt (take_core q b lb).mp (full_no lb no)
  have short : q.2.length ≤ core q := by
    by_contra! long
    have agree (z : W) (pre : q.2 <+: z) : z.take (core q) = q.2.take (core q) := by
      obtain ⟨rest,rfl⟩ := pre
      exact List.take_append_of_le_length long.le
    exact neg ((agree b pb).trans (agree a pa).symm ▸ pos)
  have xlen : (a.take (core q)).length = core q := by
    rw [List.length_take,la]; unfold core; omega
  have ylen : (b.take (core q)).length = core q := by
    rw [List.length_take,lb]; unfold core; omega
  obtain ⟨x,hx⟩ := List.prefix_take_iff.mpr ⟨pa,short⟩
  obtain ⟨y,hy⟩ := List.prefix_take_iff.mpr ⟨pb,short⟩
  rw [← hx] at pos xlen
  rw [← hy] at neg ylen
  rw [List.length_append] at xlen ylen
  obtain ⟨v,u,w,pre,pre',lu,lw,yesU,noW,diff⟩ :=
    edge (fun z => yes (q.1,z)) q.2 x y (by omega) pos neg
  exact ⟨v,u,w,pre,pre',lu.trans xlen,lw.trans xlen,yesU,noW,diff⟩

private def tagBit (off : ℕ) (i : Corner) (k : ℕ) : Bool :=
  if k=off then i.1 else if k=off+2048 then i.2.1 else if k=off+4096 then i.2.2 else false

private def tag (len off : ℕ) (i : Corner) : W :=
  List.ofFn fun j : Fin len => tagBit off i j.val

private theorem separated {len off : ℕ} (space : 6144 ≤ len) (inside : off < 2048) :
    Function.Injective (tag len off) := by
  intro i j e
  have read (k : ℕ) (small : k < len) : tagBit off i k = tagBit off j k := by
    have eq := congrArg (fun w : W => w[k]?) e
    simpa only [tag,List.getElem?_ofFn,dite_eq_left small,Option.some.injEq] using eq
  exact Prod.ext (by simpa [tagBit] using read off (by omega))
    (Prod.ext (by simpa [tagBit] using read (off+2048) (by omega))
      (by simpa [tagBit] using read (off+4096) (by omega)))

private theorem located (len off : ℕ) (i j : Corner) (k : ℕ)
    (diff : (tag len off i)[k]? ≠ (tag len off j)[k]?) :
    k=off ∨ k=off+2048 ∨ k=off+4096 := by
  by_contra! other
  apply diff
  simp only [tag,List.getElem?_ofFn,tagBit,ite_eq_right other.1,
    ite_eq_right other.2.1,ite_eq_right other.2.2]

theorem families {q : Query} (h : mixed q) :
    ∃ v : ℕ, ∀ d : ℕ, core q + 6144 ≤ d → d ≤ q.1.length + 1 →
      ∃ a : Corner → W, Family q v d a := by
  obtain ⟨v,u,w,pu,pw,lu,lw,yu,nw,changeAt⟩ := pivot h
  refine ⟨v,fun d lo hi => ?_⟩
  let len := d - core q
  let off := (v % 2048 + 2048 - core q % 2048) % 2048
  have space : 6144 ≤ len := by unfold len;omega
  have inside : off < 2048 := Nat.mod_lt _ (by decide)
  let front := fun i : Corner => if i=origin then u else w
  have flen (i : Corner) : (front i).length = core q := by
    unfold front; split <;> assumption
  let a := fun i => front i ++ tag len off i
  have length (i) : (a i).length = d := by
    simp only [a,List.length_append,flen,tag,List.length_ofFn,len]
    omega
  refine ⟨a,?_,length,?_,?_,?_⟩
  · intro i j eq
    exact separated space inside (List.append_inj_right eq ((flen i).trans (flen j).symm))
  · intro i
    have pre : q.2 <+: front i := by unfold front; split <;> assumption
    exact pre.trans (List.prefix_append _ _)
  · intro i
    rw [stable q (front i) (tag len off i) (flen i).ge ((length i).trans_le hi)]
    by_cases e : i=origin
    · simp [front,e,yu]
    · simp [front,e,nw]
  · intro i j k diff
    unfold a at diff
    by_cases small : k < core q
    · rw [List.getElem?_append_left (small.trans_eq (flen i).symm),
          List.getElem?_append_left (small.trans_eq (flen j).symm)] at diff
      have eq : k = v := by
        apply changeAt k
        intro same
        apply diff
        unfold front
        split <;> split <;> first | rfl | exact same | exact same.symm
      rw [eq]
    · rw [List.getElem?_append_right ((flen i).trans_le (Nat.le_of_not_gt small)),
          List.getElem?_append_right ((flen j).trans_le (Nat.le_of_not_gt small)),
          flen,flen] at diff
      have atTag := located _ _ _ _ _ diff
      unfold off at atTag
      omega

end BarrierRoundTrip.Mixed

#print axioms BarrierRoundTrip.Mixed.variable_bound
#print axioms BarrierRoundTrip.Mixed.stable
#print axioms BarrierRoundTrip.Mixed.pivot
#print axioms BarrierRoundTrip.Mixed.families
