import ThirdUseOther

/-! A single finite table of genuine last writers for each machine and
language. Choice of the table precedes the packet, candidate and row.
The table is external mathematical data. Its row count gives no bound on
input lengths, running times, construction cost or serialized bit length. -/
namespace CoastlineQ.QuantOrigin
open Complexity Complexity.TM Complexity.CircuitCode
open Elevator.Third NativeJoin
open KnotRoundTrip.Next.Coast.Native (BoolInv decodeTrialBits trialBitLength)
open scoped Classical
noncomputable section

abbrev Key (M : TM 1) := M.Q × Γ × Γ × Γ
abbrev Record := List Bool × ℕ × ℕ

structure Table (M : TM 1) where
  rows : Finset (Key M × Record)

def keyAt (M : TM 1) (x : List Bool) (j : ℕ) : Key M :=
  ((run M x j).state, read M x j, ((run M x j).work 0).read, (run M x j).output.read)

structure Evidence (M : TM 1) (L : Language) (k : Key M) (x : List Bool) (j r : ℕ) : Prop where
  live : k.1 ≠ M.qhalt
  negative : x ∉ L
  before : j < r
  halt : M.halted (run M x r)
  lookup : keyAt M x j = k
  touch : (run M x j).output.head = 1
  last : Origin.survives M x (j+1) r

def keys (M : TM 1) (L : Language) : Finset (Key M) :=
  Finset.univ.filter fun k => k.1 ≠ M.qhalt ∧ Origin.represents M L k.1 k.2.1 k.2.2.1 k.2.2.2

variable {M : TM 1} {L : Language} {k k' : Key M} {x : List Bool} {j r j' r' : ℕ}

theorem mem_keys :
    k ∈ keys M L ↔ k.1 ≠ M.qhalt ∧ Origin.represents M L k.1 k.2.1 k.2.2.1 k.2.2.2 := by
  rw [keys, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]

theorem realized : k ∈ keys M L ↔ ∃ x j r, Evidence M L k x j r := by
  rcases k with ⟨q,si,sw,so⟩
  rw [mem_keys]
  constructor
  · rintro ⟨go,x,j,r,no,lt,stop,a,b,c,d,touch,last⟩
    exact ⟨x,j,r,go,no,lt,stop,Prod.ext a (Prod.ext b (Prod.ext c d)),touch,last⟩
  · rintro ⟨x,j,r,go,no,lt,stop,e,touch,last⟩
    simp only [keyAt,Prod.mk.injEq] at e
    exact ⟨go,x,j,r,no,lt,stop,e.1,e.2.1,e.2.2.1,e.2.2.2,touch,last⟩

theorem capacity (M : TM 1) (L : Language) :
    (keys M L).card ≤ 64 * (Fintype.card M.Q - 1) := by
  let U := (Finset.univ.erase M.qhalt) ×ˢ (Finset.univ : Finset (Γ × Γ × Γ))
  have sub : keys M L ⊆ U := by
    intro k hk
    exact Finset.mem_product.mpr
      ⟨Finset.mem_erase.mpr ⟨(mem_keys.mp hk).1,Finset.mem_univ _⟩,Finset.mem_univ _⟩
  have letters : Fintype.card (Γ × Γ × Γ) = 64 := by
    rw [Fintype.card_prod, Fintype.card_prod, show Fintype.card Γ = 4 by decide]
  apply (Finset.card_le_card sub).trans
  unfold U
  rw [Finset.card_product,
    Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Finset.card_univ,letters,
    Nat.mul_comm]

theorem Evidence.moving (h : Evidence M L k x j r) : ¬M.halted (run M x j) := by
  have state : (run M x j).state = k.1 := congrArg Prod.fst h.lookup
  exact fun halt => h.live (state.symm.trans halt)

theorem Evidence.step (h : Evidence M L k x j r) :
    M.reachesIn j (M.initCfg x) (run M x j) ∧ M.step (run M x j)=some (run M x (j+1)) :=
  ⟨(on_time M x j h.moving).1,(on_time M x j h.moving).2.1⟩

private theorem no_later (a : Evidence M L k x j r) (b : Evidence M L k' x j' r') :
    ¬j < j' := by
  intro lt
  have early : j' < r := by
    by_contra! ge
    apply b.moving
    rw [after M x ge a.halt]
    exact a.halt
  exact a.last j' lt early b.touch

/-- The halt deadlines may differ. The real last write time and key agree. -/
theorem unique_last (a : Evidence M L k x j r) (b : Evidence M L k' x j' r') :
    j = j' ∧ k = k' := by
  have e := le_antisymm (le_of_not_gt (no_later b a)) (le_of_not_gt (no_later a b))
  subst j'
  exact ⟨rfl,a.lookup.symm.trans b.lookup⟩

def hit (T : Table M) (k : Key M) : Prop := ∃ x j r, (k,x,j,r) ∈ T.rows
def inputs (T : Table M) : Finset (List Bool) := T.rows.image fun z => z.2.1

structure Exact (M : TM 1) (L : Language) (T : Table M) : Prop where
  valid : ∀ k x j r, (k,x,j,r) ∈ T.rows → Evidence M L k x j r
  complete : ∀ k ∈ keys M L, hit T k

variable {T : Table M}

theorem hit_iff (h : Exact M L T) (k : Key M) : hit T k ↔ k ∈ keys M L := by
  refine ⟨?_,h.complete k⟩
  rintro ⟨x,j,r,row⟩
  exact realized.mpr ⟨x,j,r,h.valid k x j r row⟩

theorem represents_iff (h : Exact M L T) {q : M.Q} (live : q ≠ M.qhalt) (si sw so : Γ) :
    Origin.represents M L q si sw so ↔ hit T (q,si,sw,so) := by
  rw [hit_iff h,mem_keys,and_iff_right live]

/-- Arbitrary competing pools can choose new times and new witnesses. -/
def Covers (M : TM 1) (L : Language) (X : Finset (List Bool)) : Prop :=
  ∀ k ∈ keys M L, ∃ x ∈ X, ∃ j r, Evidence M L k x j r

theorem Exact.covers (h : Exact M L T) : Covers M L (inputs T) := by
  intro k hk
  obtain ⟨x,j,r,mem⟩ := h.complete k hk
  exact ⟨x,Finset.mem_image.mpr ⟨(k,x,j,r),mem,rfl⟩,j,r,h.valid k x j r mem⟩

theorem lower {X : Finset (List Bool)} (h : Covers M L X) : (keys M L).card ≤ X.card := by
  have existsInput (k : ↥(keys M L)) : ∃ x : ↥X, ∃ j r, Evidence M L k.val x.val j r := by
    obtain ⟨x,m,ev⟩ := h k.val k.property
    exact ⟨⟨x,m⟩,ev⟩
  choose f t u ev using existsInput
  have inj : Function.Injective f := by
    intro a b e
    have p := ev a
    rw [e] at p
    exact Subtype.ext (unique_last p (ev b)).2
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

structure Optimal (M : TM 1) (L : Language) (T : Table M) : Prop extends Exact M L T where
  once : ∀ k z z', (k,z) ∈ T.rows → (k,z') ∈ T.rows → z = z'
  size : T.rows.card = (keys M L).card
  distinct : (inputs T).card = (keys M L).card

theorem optimal (M : TM 1) (L : Language) : ∃ T : Table M, Optimal M L T := by
  have available (k : ↥(keys M L)) : ∃ x j r, Evidence M L k.val x j r :=
    realized.mp k.property
  choose word tick stop ev using available
  let row (i : ↥(keys M L)) : Key M × Record := (i.val,word i,tick i,stop i)
  let T : Table M := ⟨(keys M L).attach.image row⟩
  have ok : Exact M L T := by
    constructor
    · intro k x j r mem
      obtain ⟨i,_,e⟩ := Finset.mem_image.mp mem
      simp only [row,Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      exact ev i
    · intro k mem
      let i : ↥(keys M L) := ⟨k,mem⟩
      exact ⟨word i,tick i,stop i,Finset.mem_image.mpr ⟨i,Finset.mem_attach _ _,rfl⟩⟩
  have a : T.rows.card ≤ (keys M L).card := by
    simpa only [Finset.card_attach] using
      (Finset.card_image_le : ((keys M L).attach.image row).card ≤ (keys M L).attach.card)
  have b : (inputs T).card ≤ T.rows.card := Finset.card_image_le
  have c := lower ok.covers
  refine ⟨T,ok,?_,le_antisymm a (c.trans b),le_antisymm (b.trans a) c⟩
  intro k z z' p q
  obtain ⟨i,_,e⟩ := Finset.mem_image.mp p
  obtain ⟨i',_,e'⟩ := Finset.mem_image.mp q
  have same : i=i' := Subtype.ext ((congrArg Prod.fst e).trans (congrArg Prod.fst e').symm)
  subst i'
  exact congrArg Prod.snd (e.symm.trans e')

theorem minimum (M : TM 1) (L : Language) :
    IsLeast {n : ℕ | ∃ X, Covers M L X ∧ X.card = n} (keys M L).card := by
  obtain ⟨T,h⟩ := optimal M L
  refine ⟨⟨inputs T,h.toExact.covers,h.distinct⟩,?_⟩
  rintro n ⟨X,c,rfl⟩
  exact lower c

def supported (M : TM 1) (c : Cfg 1 M.Q) (d : ℕ) (A : BoolInv 2 M.Q)
    (on : Stage M.Q) (T : Table M) (w : ℕ) (state : ℕ → Option M.Q) :=
  ∀ r : List Bool, r.length = trialBitLength 2 w →
    ∀ t m a v, decodeTrialBits (k:=2) w state r = some (.closure t m a v) →
      Feedback.permitted M c d A on t m a v →
      ¬Feedback.carried M on t m a v ∧
        (Feedback.writesOne M c m v →
          hit T (m.state,c.input.cells m.inputHead,v (.inr false),v (.inr true)))

theorem supported_iff (h : Exact M L T) (c : Cfg 1 M.Q) (d : ℕ) (A : BoolInv 2 M.Q)
    (on : Stage M.Q) (w : ℕ) (state : ℕ → Option M.Q) :
    Feedback.supported M c d A on L w state ↔ supported M c d A on T w state := by
  constructor
  · intro pay r len t m a v dec ok
    obtain ⟨safe,real⟩ := pay r len t m a v dec ok
    exact ⟨safe,fun write => (represents_iff h ok.2.1 _ _ _).mp (real write)⟩
  · intro pay r len t m a v dec ok
    obtain ⟨safe,found⟩ := pay r len t m a v dec ok
    exact ⟨safe,fun write => (represents_iff h ok.2.1 _ _ _).mpr (found write)⟩

/-- Choose all sources before quantifying over any possible downstream use. -/
theorem uniform (M : TM 1) (L : Language) :
    ∃ T : Table M, Optimal M L T ∧ T.rows.card ≤ 64 * Fintype.card M.Q ∧
      (∀ q : M.Q, q ≠ M.qhalt → ∀ si sw so, Origin.represents M L q si sw so ↔
        hit T (q,si,sw,so)) ∧
      ∀ c d A on w state,
        Feedback.supported M c d A on L w state ↔ supported M c d A on T w state := by
  obtain ⟨T,h⟩ := optimal M L
  refine ⟨T,h,?_,fun _ go => represents_iff h.toExact go,supported_iff h.toExact⟩
  rw [h.size]
  exact (capacity M L).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _))

theorem produce {D : TMDesc} {S : Table D.toTM} (valid : Exact D.toTM L S)
    {dom body : Language} {width : Bits → ℕ} {p : Bits} {w d : ℕ}
    {start : Cfg 1 D.toTM.Q} {state : ℕ → Option D.toTM.Q}
    {C : RawCircuit} {h g : ℕ} {zone : Stage D.toTM.Q}
    (link : Bridge.Link dom body width p D w d start state)
    (layout : Layout D w C h g zone)
    (core : Core D.toTM start d (arm D w C h) zone)
    (budget : C.encode.length+81*w+6*C.length+h+g+108 ≤ p.length^3)
    (right : Origin.reliable D.toTM L)
    (pay : supported D.toTM start d (arm D w C h) zone S w state) :
    let b := (finish C w h g).encode
    b.length ≤ p.length^3 ∧ (∀ r : Bits, r.length = width p → pair (pair p b) r ∈ body) ∧
    Original dom width body p :=
  Feedback.produce link layout core budget right ((supported_iff valid _ _ _ _ _ _).mpr pay)

def neighborKey (b : Bool) (s : Γ) : Key (Neighbor.machine b) :=
  ((⟨1,by decide⟩ : Fin 5),s,.blank,.blank)

theorem neighbor_evidence (b : Bool) (u : List Bool) (no : u ∉ Neighbor.inputTask) :
    Evidence (Neighbor.machine b) Neighbor.inputTask
      (neighborKey b (match u with | [] => Γ.blank | _::_ => Γ.zero)) u 1 2 := by
  obtain ⟨c,path,halt,_⟩ := Neighbor.actual b u
  refine ⟨fun e => (by decide : (1:ℕ)≠2) (congrArg Fin.val e),no,by decide,?_,?_,?_,?_⟩
  · rw [show run (Neighbor.machine b) u 2 = c from sim _ path]
    exact halt
  · cases u with
    | nil => rfl
    | cons a u => cases a with
      | false => rfl
      | true => exact False.elim (no rfl)
  · rfl
  · intro k l h
    omega

theorem neighbor_keys (b : Bool) :
    keys (Neighbor.machine b) Neighbor.inputTask = {neighborKey b .blank,neighborKey b .zero} := by
  ext k
  rw [Finset.mem_insert,Finset.mem_singleton]
  constructor
  · intro h
    obtain ⟨u,j,r,e⟩ := realized.mp h
    have eq := (unique_last e (neighbor_evidence b u e.negative)).2
    cases u with
    | nil => exact Or.inl eq
    | cons => exact Or.inr eq
  · rintro (rfl|rfl)
    · exact realized.mpr ⟨[],1,2,neighbor_evidence b [] (fun e => Bool.false_ne_true e)⟩
    · exact realized.mpr ⟨[false],1,2,neighbor_evidence b [false] (fun e => Bool.false_ne_true e)⟩

/-- Both descriptions require two distinct negative inputs for *all* keys.
An individual candidate may ask for fewer. -/
theorem neighbor_minimum (b : Bool) :
    (keys (Neighbor.machine b) Neighbor.inputTask).card = 2 ∧
    Covers (Neighbor.machine b) Neighbor.inputTask {[],[false]} ∧
    IsLeast {n : ℕ | ∃ X, Covers (Neighbor.machine b) Neighbor.inputTask X ∧ X.card=n} 2 := by
  have ne : neighborKey b .blank ≠ neighborKey b .zero := fun e =>
    (by decide : Γ.blank ≠ Γ.zero) (congrArg (fun k : Key (Neighbor.machine b) => k.2.1) e)
  have size : (keys (Neighbor.machine b) Neighbor.inputTask).card = 2 := by
    rw [neighbor_keys,Finset.card_pair ne]
  refine ⟨size,?_,size ▸ minimum (Neighbor.machine b) Neighbor.inputTask⟩
  intro k hk
  rw [neighbor_keys,Finset.mem_insert,Finset.mem_singleton] at hk
  rcases hk with rfl|rfl
  · exact ⟨[],by simp,1,2,neighbor_evidence b [] (fun e => Bool.false_ne_true e)⟩
  · exact ⟨[false],by simp,1,2,neighbor_evidence b [false] (fun e => Bool.false_ne_true e)⟩

end
end CoastlineQ.QuantOrigin
#print axioms CoastlineQ.QuantOrigin.unique_last
#print axioms CoastlineQ.QuantOrigin.minimum
#print axioms CoastlineQ.QuantOrigin.uniform
#print axioms CoastlineQ.QuantOrigin.produce
#print axioms CoastlineQ.QuantOrigin.neighbor_minimum
