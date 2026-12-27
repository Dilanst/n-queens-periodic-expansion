import ReinasMetas.MallaPerfil

namespace ReinasDoble.Cubo
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700

variable {I J K : ℕ → Type}

def Par (I : ℕ → Type) (u v : (n : ℕ) → I n → ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ i : I n,
    |u n i| ≤ C ∧ |v n i| ≤ C ∧ (n:ℝ)*|u n i - v n i| ≤ C

variable {u v f g : (n : ℕ) → I n → ℝ}

theorem mismo {C : ℝ} (hc : 0 ≤ C) (h : ∀ᶠ n : ℕ in atTop, ∀ i : I n, |u n i| ≤ C) :
    Par I u u := by
  refine ⟨C,hc,?_⟩
  filter_upwards [h] with n hn i
  exact ⟨hn i,hn i,by simpa using hc⟩

theorem cte (I : ℕ → Type) (a : ℝ) : Par I (fun _ _ => a) (fun _ _ => a) :=
  mismo (abs_nonneg a) (Eventually.of_forall fun _ _ => le_rfl)

theorem Par.toma (h : Par I u v) (e : (n : ℕ) → J n → I n) :
    Par J (fun n i => u n (e n i)) (fun n i => v n (e n i)) := by
  obtain ⟨C,hc,hC⟩ := h
  exact ⟨C,hc,hC.mono fun n hn i => hn (e n i)⟩

theorem Par.igual (h : Par I u v)
    (hs : ∀ᶠ n : ℕ in atTop, ∀ i : I n, u n i = f n i ∧ v n i = g n i) : Par I f g := by
  obtain ⟨C,hc,hC⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,hs] with n hn h' i
  rw [← (h' i).1,← (h' i).2]
  exact hn i

theorem Par.mas (h : Par I u v) (q : Par I f g) :
    Par I (fun n i => u n i + f n i) (fun n i => v n i + g n i) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := q
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hA,hB] with n hn hm i
  obtain ⟨a,b,c⟩ := hn i
  obtain ⟨d,e,r⟩ := hm i
  refine ⟨(abs_add_le _ _).trans (add_le_add a d),(abs_add_le _ _).trans (add_le_add b e),?_⟩
  rw [add_sub_add_comm]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg n)).trans
  rw [mul_add]
  exact add_le_add c r

theorem Par.por (h : Par I u v) (q : Par I f g) :
    Par I (fun n i => u n i * f n i) (fun n i => v n i * g n i) := by
  obtain ⟨A,ha,hA⟩ := h
  obtain ⟨B,hb,hB⟩ := q
  refine ⟨A*B+A*B,by positivity,?_⟩
  filter_upwards [hA,hB] with n hn hm i
  obtain ⟨a,b,c⟩ := hn i
  obtain ⟨d,e,r⟩ := hm i
  rw [abs_mul,abs_mul]
  refine ⟨(mul_le_mul a d (abs_nonneg _) ha).trans (le_add_of_nonneg_right (by positivity)),
    (mul_le_mul b e (abs_nonneg _) ha).trans (le_add_of_nonneg_right (by positivity)),?_⟩
  rw [show u n i * f n i - v n i * g n i =
    (u n i - v n i)*f n i + v n i*(f n i-g n i) by ring]
  apply (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Nat.cast_nonneg n)).trans
  rw [mul_add,abs_mul,abs_mul,← mul_assoc,mul_left_comm (n:ℝ) |v n i|]
  exact add_le_add (mul_le_mul c d (abs_nonneg _) ha) (mul_le_mul b r (by positivity) ha)

theorem Par.menos (h : Par I u v) (q : Par I f g) :
    Par I (fun n i => u n i - f n i) (fun n i => v n i - g n i) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using h.mas ((cte I (-1)).por q)

theorem Par.pot (h : Par I u v) (k : ℕ) :
    Par I (fun n i => (u n i)^k) (fun n i => (v n i)^k) := by
  induction k with
  | zero => simpa only [pow_zero] using cte I 1
  | succ k ih => simpa only [pow_succ] using ih.por h

theorem Par.entre (h : Par I u v) (t : ℝ) :
    Par I (fun n i => u n i / t) (fun n i => v n i / t) := by
  simpa only [div_eq_mul_inv] using h.por (cte I t⁻¹)

theorem mediaAbs {α : Type} [Fintype α] {w x : α → ℝ} {C D : ℝ}
    (hc : 0 ≤ C) (hw : ∀ j, 0 ≤ w j) (hd : ∑ j, w j ≤ D) (hx : ∀ j, |x j| ≤ C) :
    |∑ j, w j * x j| ≤ D*C := by
  apply (abs_sum_le_sum_abs _ _).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hd hc)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul,abs_of_nonneg (hw j)]
  exact mul_le_mul_of_nonneg_left (hx j) (hw j)

/-- Se suma con masas positivas después de formar el integrando con signo. -/
theorem Par.media [∀ n, Fintype (K n)] (h : Par I u v) (J : ℕ → Type)
    (w : ∀ n, J n → K n → ℝ) (e : ∀ n, J n → K n → I n)
    {D : ℝ} (hd : 0 ≤ D)
    (hw : ∀ᶠ n : ℕ in atTop, ∀ i, (∀ j, 0 ≤ w n i j) ∧ ∑ j, w n i j ≤ D) :
    Par J (fun n i => ∑ j, w n i j * u n (e n i j))
      (fun n i => ∑ j, w n i j * v n (e n i j)) := by
  obtain ⟨C,hc,hC⟩ := h
  refine ⟨D*C,mul_nonneg hd hc,?_⟩
  filter_upwards [hC,hw] with n hn hm i
  obtain ⟨h0,h1⟩ := hm i
  refine ⟨mediaAbs hc h0 h1 (fun j => (hn (e n i j)).1),
    mediaAbs hc h0 h1 (fun j => (hn (e n i j)).2.1),?_⟩
  rw [← sum_sub_distrib]
  have q := mediaAbs (x:=fun j => (n:ℝ)*(u n (e n i j) - v n (e n i j))) hc h0 h1
    (by intro j; rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg n)];exact (hn (e n i j)).2.2)
  rw [← abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) n),← abs_mul,mul_sum]
  refine le_trans (le_of_eq (congrArg abs (sum_congr rfl fun j _ => ?_))) q
  ring

theorem Par.escalar {a b : ℕ → ℝ} (h : Par (fun _ => Unit) (fun n _ => a n) (fun n _ => b n)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |a n-b n| ≤ C/n := by
  obtain ⟨C,hc,hC⟩ := h
  refine ⟨C,hc,?_⟩
  filter_upwards [hC,eventually_ge_atTop 1] with n hn hp
  rw [le_div_iff₀ (by positivity : 0 < (n:ℝ)),mul_comm]
  exact (hn ()).2.2

end
end ReinasDoble.Cubo

