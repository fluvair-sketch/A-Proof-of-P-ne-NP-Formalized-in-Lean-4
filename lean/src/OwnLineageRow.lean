import Backward

/-! Decode a supported query without identifying its two positions,
reordering them, or postulating a whole machine tape. The old row
is the original trial word. Successor heads are projected to their
actual width; at positive time a wrapped clock is impossible. -/
namespace CoastlineQ.Own.Lineage
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Quant Backward
open NativeJoin (prior Old)
open scoped Classical
noncomputable section

structure Node (P : Packet) where
  ctrl : Meta P.D.toTM.Q
  values : Ink

structure Row (P : Packet) where
  word : Bits
  ctrl : Meta P.D.toTM.Q
  old : Old

variable {P : Packet} {S : Set Bits} {n : Node P} {a : Addr} {t h : ℕ}

def Node.key (n : Node P) (t : ℕ) (a : Addr) :=
  query P.D P.w t n.ctrl a n.values

def Row.pre (r : Row P) : Node P := ⟨r.ctrl,fun i => r.old (.inl i)⟩
def Row.post (r : Row P) (a : Addr) : Node P :=
  ⟨Stop.project P.w (Staged.after P r.ctrl r.old),Staged.contents P r.ctrl a r.old⟩

structure Kept (P : Packet) (S : Set Bits) (t h : ℕ) (a : Addr) (r : Row P) : Prop where
  positive : r.word∈Stop.positive P
  dec : decodeTrialBits (k:=2) P.w P.state r.word=some (.closure t r.ctrl a r.old)
  active : Staged.active P t r.ctrl a r.old
  support : prior (view P (layer P S h)) t r.ctrl a r.old=true

structure Seed (P : Packet) (a : Addr) (n : Node P) : Prop where
  decoded : ∃ r∈Stop.positive P, decodeTrialBits (k:=2) P.w P.state r=some (.initial a)
  different : distinctB a=true
  init : n=⟨Stop.project P.w (viewMeta P.cfg),Staged.initial P a⟩

theorem descend (base : closed P (view P S)) (h : ℕ) : layer P S h⊆S := by
  induction h with
  | zero => exact Set.Subset.rfl
  | succ h ih =>
    intro z m
    apply (closure P S).mp base
    change Forced P (layer P S h) z at m
    cases m with
    | seed r a pos d e => exact .seed r a pos d e
    | step r t q a v pos d act priorH =>
      refine .step r t q a v pos d act ?_
      rw [prior,testAllKeep_iff] at priorH ⊢
      intro u e
      have p := priorH u e
      dsimp only at p ⊢
      split
      · rename_i dist
        rw [ite_eq_left dist] at p
        exact (see P S _ _ _ _).mpr (ih ((see P _ _ _ _ _).mp p))
      rfl

variable {r : Row P}

theorem Kept.pair (k : Kept P S t h a r) :
    r.pre.key t a∈layer P S h :=
  (see P _ _ _ _ _).mp (NativeJoin.prior_at k.support Sum.inl (fun _ _ e => e)
    ((distinctB_correct _).mp k.active.2.2.1))

/-- These are the actual ordered KEEP selectors of the decoded row,
not arbitrary permutations of their addresses. -/
theorem Kept.all (k : Kept P S t h a r) (u : Finset (Fin (2+2))) (e : u∈omittedPairs 2)
    (dist : distinctB (fun i => extendAddr r.ctrl a (keepSelector u e i))=true) :
    query P.D P.w t r.ctrl (fun i => extendAddr r.ctrl a (keepSelector u e i))
      (fun i => r.old (keepSelector u e i)) ∈ layer P S h := by
  have z := k.support
  rw [prior,testAllKeep_iff] at z
  have y := z u e
  dsimp only at y
  rw [ite_eq_left dist] at y
  exact (see P _ _ _ _ _).mp y

theorem read_fields (width : P.D.w<P.w) (f : NativeFits P.w t n.ctrl a)
    {u : ℕ} {q : Meta P.D.toTM.Q} {b : Addr} {v : Ink}
    (bounds : ∀ i, addressAtMost (2^P.w-1) (b i))
    (e : n.key t a=query P.D P.w u q b v) :
    t=Stop.clip P.w u ∧ n=⟨Stop.project P.w q,v⟩ ∧ a=b := by
  have low (s : ℕ) : Stop.clip P.w s<2^P.w :=
    lt_of_le_of_lt (Stop.clipBound _ _) (Nat.sub_lt (Nat.two_pow_pos _) (by decide))
  have fits : NativeFits P.w (Stop.clip P.w u) (Stop.project P.w q) b :=
    ⟨low _,low _,low _,low _,bounds⟩
  rw [←Stop.sameQuery] at e
  obtain ⟨j,m,x,y⟩ := injective width f fits e
  exact ⟨j,by rw [←m,←y],x⟩

theorem peel (width : P.D.w<P.w) (f : NativeFits P.w (t+1) n.ctrl a)
    (root : n.key (t+1) a∈layer P S (h+1)) :
    ∃ r : Row P, Kept P S t h a r ∧ r.post a=n := by
  change Forced P (layer P S h) (n.key (t+1) a) at root
  generalize eq : n.key (t+1) a=z at root
  cases root with
  | seed r b ok d dist =>
    have u := (read_fields width f (Stop.initialBound d) eq).1
    have small := Stop.clipLe P.w 0
    omega
  | step r s q b v pos d active old =>
    obtain ⟨u,m,e⟩ := read_fields width f (Stop.closureBound d) eq
    have lt := (Early.oldFits d).1.1
    have time : t=s := by
      by_cases yes : s+1<2^P.w
      · rw [Stop.clip,Nat.fromBits_toBits yes] at u
        omega
      have wrap : s+1=2^P.w := by omega
      rw [Stop.clip,Nat.fromBits_toBits_mod,wrap,Nat.mod_self] at u
      omega
    subst b s
    exact ⟨⟨r,q,v⟩,⟨pos,d,active,old⟩,m.symm⟩

theorem seed (width : P.D.w<P.w) (clock : P.d<2^P.w)
    (f : NativeFits P.w 0 n.ctrl a) (root : n.key 0 a∈layer P S (h+1)) : Seed P a n := by
  change Forced P (layer P S h) (n.key 0 a) at root
  generalize eq : n.key 0 a=z at root
  cases root with
  | seed r b ok d dist =>
    obtain ⟨_,m,e⟩ := read_fields width f (Stop.initialBound d) eq
    subst b
    exact ⟨⟨_,ok,d⟩,dist,m⟩
  | step r s q b v pos d active old =>
    have u := (read_fields width f (Stop.closureBound d) eq).1
    have lt : s+1<2^P.w := lt_of_le_of_lt active.1 clock
    rw [Stop.clip,Nat.fromBits_toBits lt] at u
    omega

end
end CoastlineQ.Own.Lineage
#print axioms CoastlineQ.Own.Lineage.peel
#print axioms CoastlineQ.Own.Lineage.seed
