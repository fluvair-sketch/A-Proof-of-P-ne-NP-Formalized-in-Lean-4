import OwnCone
import OwnRomData
import OwnAllBack
import OwnShort

/-! Five short coordinates suffice on a padded backwards region.
The absolute input head is guarded by the same fixed filter at
every point. A carry across the width boundary is handled by a
cyclic shift of the head and address coordinates. -/
namespace CoastlineQ.Own.Box
open Complexity Complexity.TM
open KnotRoundTrip.Next.Coast.Native
open Bus (Reading)
open scoped Classical
noncomputable section

def low (w B H : ℕ) := min w (B+2*H+1).size

def inside (I B τ H : ℕ) (x : Reading D w) :=
  τ-H≤x.t ∧ x.t≤τ ∧ x.m.inputHead=I ∧
  Cone.near w B H x.m.workHead ∧ Cone.near w B H x.m.outHead ∧
  ∀ i, Cone.near w B H (index (x.a i))

variable {w B H τ I u v b : ℕ}

theorem narrow {m : ℕ} (h : u<m+v) (k : v<m+u) (eq : u%m=v%m) : u=v := by
  have f := Nat.mod_add_div u m
  have g := Nat.mod_add_div v m
  rcases lt_trichotomy (u/m) (v/m) with a|a|a
  · have x := Nat.mul_le_mul_left m (Nat.succ_le_of_lt a)
    rw [Nat.mul_succ] at x;omega
  · rw [a] at f;omega
  · have x := Nat.mul_le_mul_left m (Nat.succ_le_of_lt a)
    rw [Nat.mul_succ] at x;omega

theorem moved (h : Cone.near w B H u) : (u+H)%2^w≤B+2*H := by
  obtain ⟨a,x|y⟩ := h
  · exact (Nat.mod_le ..).trans (by omega)
  have p : u+H=(u+H-2^w)+2^w := by omega
  rw [p,Nat.add_mod_right]
  exact (Nat.mod_le ..).trans (by omega)

theorem same_low (h : u<2^w) (g : v<2^w) (k : b≤w)
    (a : (u+H)%2^w<2^b) (c : (v+H)%2^w<2^b)
    (eq : Nat.toBits b u=Nat.toBits b v) : u=v := by
  have q := congrArg Nat.fromBits eq
  rw [Nat.fromBits_toBits_mod,Nat.fromBits_toBits_mod] at q
  have m : (u+H)%2^w=(v+H)%2^w := by
    have d : 2^b ∣ (2:ℕ)^w := pow_dvd_pow _ k
    calc
      _ = ((u+H)%2^w)%2^b := (Nat.mod_eq_of_lt a).symm
      _ = ((v+H)%2^w)%2^b := by
        rw [Nat.mod_mod_of_dvd _ d,Nat.mod_mod_of_dvd _ d,
          Nat.add_mod u,Nat.add_mod v,q]
      _ = _ := Nat.mod_eq_of_lt c
  exact Nat.add_right_cancel (narrow (by omega) (by omega) m)

theorem small (h : Cone.near w B H u) : (u+H)%2^w<2^(low w B H) := by
  unfold low
  rcases le_total w (B+2*H+1).size with q|q
  · rw [min_eq_left q];exact Nat.mod_lt _ (Nat.two_pow_pos _)
  rw [min_eq_right q]
  exact (moved h).trans_lt (lt_trans (Nat.lt_succ_self _) (Nat.lt_size_self _))

theorem short (h : Cone.near w B H u) (g : Cone.near w B H v)
    (eq : Nat.toBits (low w B H) u=Nat.toBits (low w B H) v) : u=v :=
  same_low h.1 g.1 (min_le_left ..) (small h) (small g) eq

theorem location {a b : Writable} (h : Cone.near w B H (index a))
    (g : Cone.near w B H (index b))
    (e : keepAddressBits (low w B H) a=keepAddressBits (low w B H) b) : a=b := by
  cases a <;> cases b <;> simp only [keepAddressBits,List.cons.injEq] at e
  · exact congrArg Writable.work (short h g e.2)
  · cases e.1
  · cases e.1
  exact congrArg Writable.out (short h g e.2)

variable {D : TMDesc} {x y : Reading D w}

theorem recover (a : inside I B τ H x) (d : inside I B τ H y)
    (eq : Keys.key D w (low w B H) x=Keys.key D w (low w B H) y) : x=y := by
  rw [Keys.key,Keys.key] at eq
  obtain ⟨e,a1⟩ := two (by simp only [List.length_append,Nat.length_toBits,address_size,val_size]) eq
  obtain ⟨e,a0⟩ := two (by simp only [List.length_append,Nat.length_toBits,address_size]) e
  obtain ⟨e,v1⟩ := two (by simp only [List.length_append,Nat.length_toBits,address_size]) e
  obtain ⟨e,v0⟩ := two (by simp only [List.length_append,Nat.length_toBits]) e
  obtain ⟨e,o⟩ := two (by simp only [List.length_append,Nat.length_toBits]) e
  obtain ⟨e,m⟩ := two (by simp only [List.length_append,Nat.length_toBits]) e
  obtain ⟨t,q⟩ := two (by simp only [Nat.length_toBits]) e
  have alphabet (r : D.toTM.Q) : r.val<2^(D.w+1) :=
    (Nat.le_of_lt_succ r.isLt).trans_lt (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))
  have state : x.m.state=y.m.state := Fin.ext (faithful (alphabet _) (alphabet _) q)
  obtain ⟨lx,rx,ix,wx,ox,ax⟩ := a
  obtain ⟨ly,ry,iy,wy,oy,ay⟩ := d
  have time : x.t=y.t := by
    rcases le_total w (B+2*H+1).size with u|u
    · rw [low,min_eq_left u] at t
      exact faithful x.bound.1 y.bound.1 t
    rw [low,min_eq_right u] at t
    have k := congrArg Nat.fromBits t
    rw [Nat.fromBits_toBits_mod,Nat.fromBits_toBits_mod] at k
    have b := Nat.lt_size_self (B+2*H+1)
    exact narrow (by omega) (by omega) k
  have work := short wx wy m
  have out := short ox oy o
  have input := ix.trans iy.symm
  have addr : x.a=y.a := by
    funext i;fin_cases i
    · exact location (ax 0) (ay 0) v0
    exact location (ax 1) (ay 1) v1
  have val : x.v=y.v := by
    funext i;fin_cases i
    · exact symbols a0
    exact symbols a1
  have hd : x.m=y.m := by
    generalize x.m=r at state input work out ⊢
    generalize y.m=s at state input work out ⊢
    cases r;cases s;congr
  cases x;cases y
  simp only [Reading.mk.injEq]
  exact ⟨time,hd,addr,val⟩

end
end CoastlineQ.Own.Box
#print axioms CoastlineQ.Own.Box.short
#print axioms CoastlineQ.Own.Box.recover
