/- Computing the minimax load of online fractional edge coloring
   Yuanhongde Wang. Local LP, lifting invariants and quantitative certificate. -/
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Field

noncomputable section
namespace Relay
open Finset
abbrev Vec (D : ℕ) := Fin D → ℝ

def Move {D : ℕ} (t : ℕ) (x : Vec D) :=
  (∀ c, 0 ≤ x c) ∧ (∑ c, x c) = 1 ∧ ∀ c : Fin D, t ≤ c.val → x c = 0

def Legal (D s d t h : ℕ) := s ≤ t ∧ d < t ∧ t ≤ D ∧ 0 < h ∧ h ≤ t

/-- n counts remaining transitions, r remaining switches to newborns. -/
def Good {D : ℕ} (a : ℝ) : ℕ → ℕ → ℕ → ℕ → Vec D → Prop
  | 0, _, _, _, L => ∀ c, L c ≤ a
  | n+1, r, s, d, L => (∀ c, L c ≤ a) ∧ (0 < r → ∀ t h, Legal D s d t h →
      ∃ x : Vec D, Move t x ∧ Good a n r t (d+1) (fun c => L c + x c) ∧
        Good a n (r-1) t h (fun c => h * x c))

def Live {D : ℕ} (a : ℝ) (r s d : ℕ) (L : Vec D) :=
  Good a (r*(D+1)-d) r s d L

variable {D : ℕ} {a : ℝ} {n r s d t h : ℕ} {L : Vec D}

theorem cap (g : Good a n r s d L) : ∀ c, L c ≤ a := by
  cases n with
  | zero => exact g
  | succ n => exact g.1

theorem trim (g : Good a n r s d L) (k : ℕ) (hk : k ≤ n) : Good a k r s d L := by
  induction k generalizing n r s d L with
  | zero => exact cap g
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      refine ⟨g.1, fun hr t h ht => ?_⟩
      obtain ⟨x,m,u,v⟩ := g.2 hr t h ht
      exact ⟨x,m,ih u (by omega),ih v (by omega)⟩

theorem emit (g : Live a r s d L) (hr : 0 < r) (ht : Legal D s d t h) :
    ∃ x : Vec D, Move t x ∧ Live a r t (d+1) (fun c => L c + x c) ∧
      Live a (r-1) t h (fun c => h * x c) := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  have hd := ht.2.1
  have hu := ht.2.2.1
  unfold Live at *
  rw [Nat.succ_mul, show j*(D+1)+(D+1)-d = (j*(D+1)+D-d)+1 by omega] at g
  obtain ⟨x,m,u,v⟩ := g.2 hr t h ht
  refine ⟨x,m,trim u _ ?_,trim v _ ?_⟩
  · rw [Nat.succ_mul]; omega
  · change j*(D+1)-h ≤ j*(D+1)+D-d; omega

theorem mixMove {x y : Vec D} {p q : ℝ} (u : Move t x) (v : Move t y)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (w : p+q=1) :
    Move t (fun c => p*x c + q*y c) := by
  refine ⟨fun c => add_nonneg (mul_nonneg hp (u.1 c)) (mul_nonneg hq (v.1 c)),?_,?_⟩
  · rw [sum_add_distrib,← mul_sum,← mul_sum,u.2.1,v.2.1]; linarith
  · intro c hc
    simp [u.2.2 c hc,v.2.2 c hc]

theorem mix {J : Vec D} {p q : ℝ} (u : Good a n r s d L) (v : Good a n r s d J)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (w : p+q=1) :
    Good a n r s d (fun c => p*L c + q*J c) := by
  induction n generalizing r s d L J with
  | zero =>
    intro c
    linarith [mul_le_mul_of_nonneg_left (cap u c) hp,
      mul_le_mul_of_nonneg_left (cap v c) hq, congrArg (fun z => z*a) w]
  | succ n ih =>
    constructor
    · intro c
      linarith [mul_le_mul_of_nonneg_left (cap u c) hp,
        mul_le_mul_of_nonneg_left (cap v c) hq, congrArg (fun z => z*a) w]
    intro hr t h ht
    obtain ⟨x,hx,ux,vx⟩ := u.2 hr t h ht
    obtain ⟨y,hy,uy,vy⟩ := v.2 hr t h ht
    refine ⟨_,mixMove hx hy hp hq w,?_,?_⟩
    · convert ih ux uy using 1
      funext c; ring
    · convert ih vx vy using 1
      funext c; ring

theorem meanLive {ι : Type} (F : ι → Vec D) (A : Finset ι) (pos : A.Nonempty)
    (ok : ∀ i ∈ A, Live a r s d (F i)) :
    Live a r s d (fun c => (∑ i ∈ A, F i c) / A.card) := by
  classical
  induction A using Finset.induction_on with
  | empty => simp at pos
  | @insert i A hi ih =>
    have ui := ok i (mem_insert_self _ _)
    by_cases e : A.Nonempty
    · have v := ih e (fun j hj => ok j (mem_insert_of_mem hj))
      have z : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr e
      have eq : 1 / ((A.card:ℝ)+1) + A.card / ((A.card:ℝ)+1) = 1 := by
        field_simp; ring
      unfold Live
      convert mix ui v (by positivity) (by positivity) eq using 1
      funext c
      rw [sum_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one]
      field_simp
    · rw [not_nonempty_iff_eq_empty.mp e]
      simpa using ui

/-- A heterogeneous star transports the average of the continuation plans.
    b is the number of copies per LP color. -/
theorem birth {ι : Type} (A : Finset ι) (pos : A.Nonempty) (x : ι → Vec D)
    (b : ℝ) (hb : 0 < b) (slots : (A.card:ℝ) ≤ b*h)
    (ok : ∀ i ∈ A, Move t (x i) ∧ Live a r t h (fun c => h * x i c)) :
    ∃ J : Vec D, Live a r t h J ∧ ∀ c, (∑ i ∈ A, x i c) / b ≤ J c := by
  refine ⟨_,meanLive (fun i c => (h:ℝ)*x i c) A pos (fun i hi => (ok i hi).2),?_⟩
  intro c
  have z : (0:ℝ) < A.card := by exact_mod_cast card_pos.mpr pos
  have non : 0 ≤ ∑ i ∈ A, x i c := sum_nonneg fun i hi => (ok i hi).1.1 c
  rw [← mul_sum,div_le_div_iff₀ hb z]
  linarith [mul_le_mul_of_nonneg_left slots non]

/-- Averaging over one representative from each group of h parents.
    The two successors use exactly the same vector. -/
theorem forestMeans (N h : ℝ) (hn : 0 < N) (hh : 0 < h) (prior delta : ℝ) :
    (prior+delta)/N = prior/N + delta/N ∧ delta/(N/h) = h*(delta/N) := by
  constructor
  · exact add_div _ _ _
  · field_simp

/-- Combined lane condition for a vertex with k older neighbors and j later
    neighbors, including the edge now served. -/
theorem laneRoom {b k j z u : ℕ} (_hb : 0 < b)
    (birthSlots : z*b < k+b) (before : u*b < j) (room : k+j ≤ t*b) :
    z+u < t+1 := by
  by_contra! bad
  have g := Nat.mul_le_mul_right b bad
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul] at g
  omega

theorem resetSum (m : ℕ) (B O : ℕ → ℝ)
    (out : ∀ i < m, B (i+1) + O (i+1) ≤ a)
    (wrap : B 0 ≤ a) (empty : B m = 0) :
    (∑ i ∈ range m, B i) + (∑ i ∈ range m, O (i+1)) ≤ ((m:ℝ)+1)*a := by
  have u := sum_le_sum (s:=range m) (fun i hi => out i (mem_range.mp hi))
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at u
  have v := sum_range_succ' B m
  rw [sum_range_succ,empty] at v
  linarith

/-- b lanes of m depths; O is the total additional virtual load in a lane.
    Incoming B is charged on the next lower layer, except B 0. -/
theorem epoch (m b : ℕ) (hm : 0 < m) (hb : 0 < b) (B : ℕ → ℝ) (O : ℕ → ℕ → ℝ)
    (out : ∀ j < b, ∀ i < m, B (i+1) + O j (i+1) ≤ a)
    (wrap : B 0 ≤ a) (empty : B m = 0) :
    ((∑ i ∈ range m, B i) + (∑ j ∈ range b, ∑ i ∈ range m, O j (i+1)) / b) / m
      ≤ (1 + 1/(m:ℝ))*a := by
  have u := sum_le_sum (s:=range b) (fun j hj =>
    resetSum m B (O j) (out j (mem_range.mp hj)) wrap empty)
  rw [sum_add_distrib,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at u
  have bp : (0:ℝ) < b := by exact_mod_cast hb
  have mp : (0:ℝ) < m := by exact_mod_cast hm
  field_simp
  linarith

/-- Heterogeneous simultaneous star at one layer of one clock.
    For each neighbor only its selected lane is passed. -/
theorem star {ι : Type} [Fintype ι] [Nonempty ι]
    (b : ℝ) (hb : 0 < b) (slots : (Fintype.card ι:ℝ) ≤ b*h)
    (s d : ι → ℕ) (L : ι → Vec D)
    (g : ∀ i, Live a (r+1) (s i) (d i) (L i))
    (leg : ∀ i, Legal D (s i) (d i) t h) :
    ∃ (x : ι → Vec D) (J : Vec D), (∀ i, Move t (x i)) ∧
      (∀ i, Live a (r+1) t (d i + 1) (fun c => L i c + x i c)) ∧
      Live a r t h J ∧ (∀ c, (∑ i, x i c)/b ≤ J c) ∧ (∀ c, J c ≤ a) := by
  choose x hx using fun i => emit (g i) (by omega) (leg i)
  obtain ⟨J,u,v⟩ := birth (r:=r) (t:=t) (h:=h) (a:=a) univ univ_nonempty x b hb
    (by simpa using slots) (fun i _ => ⟨(hx i).1,(hx i).2.2⟩)
  exact ⟨x,J,fun i => (hx i).1,fun i => (hx i).2.1,u,v,cap u⟩

theorem pastPowers (k : ℕ) :
    (∑ i ∈ range k, (2:ℕ)^i) + 1 = 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [sum_range_succ,pow_succ]; omega

/-- Per-clock past endpoints counted only once, even when a global jump
    crosses several of them. -/
def factor (m : ℝ) := (1+1/m)*(1+2/m)^2

theorem prefixBudget {m Δ past now : ℝ} (hm : 0 < m) 
    (old : past ≤ (1+2/m)*(2*Δ)) (cur : now ≤ m*((1+2/m)*Δ)) :
    (past+now)/m ≤ (1+2/m)^2*Δ := by
  apply (div_le_iff₀ hm).mpr
  have eq : (1+2/m)^2*Δ*m = (1+2/m)*(2*Δ) + m*((1+2/m)*Δ) := by
    field_simp; ring
  rw [eq]; linarith

/-- Linear transport from small cells to colors. W i c is the amount of
    the i-th cell in bin c. Each cell has width 1/m (one clock). -/
theorem pack {ι κ : Type} [Fintype ι] [Fintype κ]
    (W : ι → κ → ℝ) (x : ι → ℝ) (w u : ℝ)
    (nn : ∀ i c, 0 ≤ W i c) (row : ∀ i, ∑ c, W i c = w)
    (col : ∀ c, ∑ i, W i c ≤ u) (ha : 0 ≤ a) (bound : ∀ i, x i ≤ a) :
    (∑ c, ∑ i, W i c * x i) = w * ∑ i, x i ∧
    ∀ c, ∑ i, W i c * x i ≤ u * a := by
  constructor
  · rw [sum_comm,mul_sum]
    exact sum_congr rfl fun i _ => by rw [← sum_mul,row]
  · intro c
    apply le_trans (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (bound i) (nn i c))
    rw [← sum_mul]; exact mul_le_mul_of_nonneg_right (col c) ha

theorem modulus {m : ℝ} (hm : 2 ≤ m) : factor m ≤ 1 + 10/m := by
  have mp : 0 < m := by linarith
  unfold factor
  field_simp
  nlinarith [sq_nonneg (m-2)]

/-- Squeeze for arbitrary forest and unrestricted values, given the finite
    lower and upper certificates for every depth. -/
theorem squeeze (F G : ℝ) (lp : ℕ → ℝ)
    (order : F ≤ G)
    (lower : ∀ m : ℕ, 2 ≤ m → lp m ≤ F)
    (limit : ∀ m : ℕ, 2 ≤ m → lp m ≤ 2)
    (upper : ∀ m : ℕ, 2 ≤ m → G ≤ factor m * lp m) :
    F = G ∧ (∀ m : ℕ, 2 ≤ m → lp m ≤ G ∧ G ≤ lp m + 20/(m:ℝ)) ∧
      IsLUB {x | ∃ m : ℕ, 2 ≤ m ∧ x = lp m} G := by
  have near (m : ℕ) (hm : 2 ≤ m) : lp m ≤ G ∧ G ≤ lp m + 20/(m:ℝ) := by
    have ht : (2:ℝ) ≤ m := by exact_mod_cast hm
    have mp : (0:ℝ) < m := by linarith
    refine ⟨(lower m hm).trans order,?_⟩
    by_cases h : 0 ≤ lp m
    · have u := (upper m hm).trans (mul_le_mul_of_nonneg_right (modulus ht) h)
      have v := mul_le_mul_of_nonneg_left (limit m hm) (show 0 ≤ 10/(m:ℝ) by positivity)
      linarith [show 10/(m:ℝ)*2 = 20/(m:ℝ) by ring]
    · have f : 1 ≤ factor m := one_le_mul_of_one_le_of_one_le
        (by simp [mp.le])
        (one_le_pow₀ (by simpa using (show (0:ℝ) ≤ 2/m by positivity)))
      linarith [upper m hm,mul_le_mul_of_nonpos_right f (le_of_not_ge h),
        (show (0:ℝ) < 20/m by positivity)]
  have least (b : ℝ) (k : ∀ m : ℕ, 2 ≤ m → lp m ≤ b) : G ≤ b := by
    by_contra! bad
    obtain ⟨m,hm⟩ := exists_nat_gt (max 2 (20/(G-b)))
    have ht := lt_of_le_of_lt (le_max_left _ _) hm
    have hn : 2 ≤ m := by exact_mod_cast ht.le
    have u := (div_lt_iff₀ (sub_pos.mpr bad)).mp (lt_of_le_of_lt (le_max_right _ _) hm)
    have v : 20/(m:ℝ) < G-b := (div_lt_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)
    linarith [(near m hn).2,k m hn]
  refine ⟨le_antisymm order (least F lower),near,?_,?_⟩
  · rintro _ ⟨m,hm,rfl⟩; exact (near m hm).1
  · intro b hb; exact least b fun m hm => hb ⟨m,hm,rfl⟩

/-- Abstract cohort experiment. A state records a law of a prefix with
    distinguished active vertices. Q counts stages still available.
    inc is expected aggregate mass, N the number of active parents. -/
structure Cohort (D : ℕ) (a : ℝ) where
  state : Type
  clock : state → ℕ
  deg : state → ℕ
  mean : state → Vec D
  size : state → ℝ
  budget : state → ℕ
  pos : ∀ z, 0 < size z
  bound : ∀ z c, mean z c ≤ a
  step : ∀ z, 0 < budget z → ∀ t h, Legal D (clock z) (deg z) t h →
    ∃ (inc : Vec D) (old new : state),
      (∀ c, 0 ≤ inc c) ∧ (∑ c, inc c) = size z ∧
      (∀ c : Fin D, t ≤ c.val → inc c = 0) ∧
      clock old = t ∧ clock new = t ∧ deg old = deg z + 1 ∧ deg new = h ∧
      budget z ≤ budget old + 1 ∧ budget z ≤ budget new + 1 ∧
      (∀ c, mean old c = (mean z c * size z + inc c) / size z) ∧
      (∀ c, mean new c = inc c / (size z / h))

theorem lowerTree (E : Cohort D a) (z : E.state) (enough : n ≤ E.budget z) :
    Good a n r (E.clock z) (E.deg z) (E.mean z) := by
  induction n generalizing z r with
  | zero => exact E.bound z
  | succ n ih =>
    refine ⟨E.bound z,fun _ t h ht => ?_⟩
    obtain ⟨v,u,w,nv,sv,pv,cu,cw,du,dw,bu,bw,mu,mw⟩ :=
      E.step z (by omega) t h ht
    have hn := E.pos z
    have hp : (0:ℝ) < h := by exact_mod_cast ht.2.2.2.1
    refine ⟨fun c => v c / E.size z,⟨fun c => div_nonneg (nv c) hn.le,?_,?_⟩,?_,?_⟩
    · rw [← sum_div,sv,div_self hn.ne']
    · intro c hc; simp only [pv c hc,zero_div]
    · have g := ih (r:=r) u (by omega)
      rw [cu,du] at g
      convert g using 1
      funext c
      rw [mu,add_div,mul_div_cancel_right₀ _ hn.ne']
    · have g := ih (r:=r-1) w (by omega)
      rw [cw,dw] at g
      convert g using 1
      funext c
      rw [mw,(forestMeans _ _ hn hp 0 _).2]

def Feasible (D m : ℕ) (a : ℝ) := Live (D:=D) a m 0 0 (fun _ => 0)

theorem cohortFeasible (E : Cohort D a) (m : ℕ) (z : E.state)
    (start : E.clock z = 0) (zero : E.deg z = 0) (blank : E.mean z = fun _ => 0)
    (enough : m*(D+1) ≤ E.budget z) : Feasible D m a := by
  have u := lowerTree (r:=m) E z enough
  rw [start,zero,blank] at u
  exact u

/-- A clock's later epochs fit inside the horizon; q is the ceiling
    of the current degree divided by lane count. -/
theorem horizon {L b m Δ q : ℕ} (hm : 2 ≤ m) (hb : 0 < b)
    (scale : L < (b+1)*m) (endpt : Δ ≤ 2^m*L)
    (ceil : q*b < Δ+b) : q+1 ≤ 4*m*2^m := by
  have p : 0 < 2^m := Nat.pow_pos (by decide)
  have g := Nat.mul_le_mul_right m (show b+1 ≤ 2*b by omega)
  have j := Nat.mul_le_mul_left (2^m) (show L ≤ 2*b*m by omega)
  have big : b ≤ m * 2^m * b := Nat.le_mul_of_pos_left b (by positivity)
  by_contra! bad
  have f := Nat.mul_le_mul_right b bad
  rw [Nat.add_mul,Nat.one_mul] at f
  nlinarith

#print axioms emit
#print axioms mix
#print axioms meanLive
#print axioms birth
#print axioms star
#print axioms laneRoom
#print axioms resetSum
#print axioms epoch
#print axioms pastPowers
#print axioms prefixBudget
#print axioms pack
#print axioms modulus
#print axioms squeeze
#print axioms forestMeans
#print axioms lowerTree
#print axioms cohortFeasible
#print axioms horizon
end Relay
end
