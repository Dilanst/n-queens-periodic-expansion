import ReinasInserta.ActivaCorte
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Nat.Choose.Sum

/-! Artículo 6, A4b, lema de continuación desde las caras pequeñas.
Los nodos se encuentran en la variable v. Se aplica la fórmula de
Cauchy a la diferencia entre el valor en uno y su interpolación. -/

namespace ReinasC2Articulo.Escalar

open Finset ReinasInserta
noncomputable section
set_option maxHeartbeats 1600000

variable {d i : ℕ} {η R B D : ℝ}

/-- Separación entre nodos consecutivos, en la variable v. -/
def paso (η : ℝ) (d : ℕ) : ℝ := η / (2*d)

def nodo (η : ℝ) (d i : ℕ) : ℂ := ((i * paso η d : ℝ) : ℂ)

theorem intervalo (he : 0 < η) (hd : 0 < d) (hi : i ∈ range (d+1)) :
    0 ≤ (i:ℝ) * paso η d ∧ (i:ℝ) * paso η d ≤ η/2 := by
  have h : (i:ℝ) ≤ d := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hi)
  unfold paso
  refine ⟨by positivity, (mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ η/(2*d))).trans_eq ?_⟩
  field_simp
  ring

theorem distintos (he : 0 < η) (hd : 0 < d) :
    Set.InjOn (nodo η d) (range (d+1)) := by
  have h : paso η d ≠ 0 := by unfold paso; positivity
  intro i _ j _ hij
  exact Nat.cast_injective (mul_right_cancel₀ h (Complex.ofReal_injective hij))

/-- Distancias de los índices a i a izquierda y derecha. -/
theorem factoriales (hi : i ≤ d) :
    (∏ j ∈ (range (d+1)).erase i, |(i:ℝ)-j|) = i.factorial * ((d-i).factorial:ℝ) := by
  have heq : (range (d+1)).erase i = range i ∪ Ico (i+1) (d+1) := by
    ext j
    simp only [mem_erase, mem_range, mem_union, mem_Ico]
    omega
  have hj : Disjoint (range i) (Ico (i+1) (d+1)) := by
    simp only [disjoint_left, mem_range, mem_Ico]
    omega
  rw [heq, prod_union hj, prod_Ico_eq_prod_range, Nat.add_sub_add_right]
  congr 1
  · rw [← prod_range_add_one_eq_factorial, ← prod_range_reflect (fun j => j+1) i, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro j hj
    have hj' := mem_range.mp hj
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj'.le : (j:ℝ) ≤ i)),
      show i-1-j+1 = i-j by omega, Nat.cast_sub hj'.le]
  · rw [← prod_range_add_one_eq_factorial, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro j _
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring

/-- Pesos de Lagrange para evaluar en uno. -/
def peso (s : Finset ℕ) (x : ℕ → ℂ) (i : ℕ) : ℂ :=
  Polynomial.eval 1 (Lagrange.basis s x i)

theorem peso_le (he : 0 < η) (he' : η ≤ 1) (hd : 0 < d) (hi : i ∈ range (d+1)) :
    ‖peso (range (d+1)) (nodo η d) i‖ ≤
      (d.choose i : ℝ) * (paso η d)⁻¹ ^ d / d.factorial := by
  have hh : 0 < paso η d := by unfold paso; positivity
  have hnum : (∏ j ∈ (range (d+1)).erase i, ‖1 - nodo η d j‖) ≤ 1 := by
    refine prod_le_one (fun _ _ => norm_nonneg _) ?_
    intro j hj
    obtain ⟨h0,h1⟩ := intervalo he hd (mem_erase.mp hj).2
    rw [nodo, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_of_nonneg (by linarith)]
    linarith
  have hden : (∏ j ∈ (range (d+1)).erase i, ‖nodo η d i - nodo η d j‖) =
      (i.factorial * ((d-i).factorial:ℝ)) * paso η d ^ d := by
    simp only [nodo, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
      ← sub_mul, abs_mul, abs_of_pos hh]
    rw [prod_mul_distrib, factoriales (Nat.le_of_lt_succ (mem_range.mp hi)),
      prod_const, card_erase_of_mem hi, card_range, Nat.add_sub_cancel]
  simp only [peso, Lagrange.basis, Lagrange.basisDivisor, Polynomial.eval_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    norm_prod, norm_mul, norm_inv]
  rw [prod_mul_distrib, prod_inv_distrib, hden]
  refine (mul_le_mul_of_nonneg_left hnum (by positivity)).trans_eq ?_
  rw [Nat.cast_choose ℝ (Nat.le_of_lt_succ (mem_range.mp hi)), inv_pow]
  have hf : (d.factorial : ℝ) ≠ 0 := by positivity
  field_simp

theorem suma_pesos (he : 0 < η) (he' : η ≤ 1) (hd : 0 < d) :
    (∑ i ∈ range (d+1), ‖peso (range (d+1)) (nodo η d) i‖) ≤ (4*Real.exp 1/η)^d := by
  refine (sum_le_sum fun i hi => peso_le he he' hd hi).trans ?_
  rw [← sum_div, ← sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow,
    Nat.cast_ofNat]
  have hexp := Real.pow_div_factorial_le_exp d (Nat.cast_nonneg d) d
  rw [show Real.exp (d:ℝ) = (Real.exp 1)^d by rw [← Real.exp_nat_mul, mul_one]] at hexp
  calc
    _ = (4/η)^d * ((d:ℝ)^d / d.factorial) := by
      rw [← mul_div_assoc, ← mul_pow, ← mul_pow, paso, inv_div]
      congr 2
      ring
    _ ≤ (4/η)^d * (Real.exp 1)^d := mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = _ := by rw [← mul_pow, div_mul_eq_mul_div]

variable {s : Finset ℕ} {x : ℕ → ℂ} {F : ℂ → ℂ}

/-- Identidad puntual de los núcleos de Cauchy. Multiplicar por z-1
permite usar que la suma de las bases es uno, en z y en uno. -/
theorem nucleo (hs : s.Nonempty) (hx : Set.InjOn x s)
    (h1 : ∀ i ∈ s, (1:ℂ) ≠ x i) {z : ℂ} (hz : ∀ i ∈ s, z ≠ x i) (hz1 : z ≠ 1) :
    (z-1)⁻¹ - (∑ i ∈ s, peso s x i * (z-x i)⁻¹) =
      (z-1)⁻¹ * ∏ i ∈ s, ((1-x i)/(z-x i)) := by
  let q := Lagrange.nodal s x
  have hq : Polynomial.eval z q ≠ 0 := Lagrange.eval_nodal_not_at_node hz
  have hsum (w : ℂ) :
      (∑ i ∈ s, Polynomial.eval w (Lagrange.basis s x i)) = 1 := by
    rw [← Polynomial.eval_finset_sum, Lagrange.sum_basis hx hs, Polynomial.eval_one]
  have hw (i : ℕ) (hi : i ∈ s) :
      (z-1) * (peso s x i * (z-x i)⁻¹) =
        Polynomial.eval 1 (Lagrange.basis s x i) -
        (Polynomial.eval 1 q / Polynomial.eval z q) *
          Polynomial.eval z (Lagrange.basis s x i) := by
    rw [peso, Lagrange.eval_basis_not_at_node hi (h1 i hi),
      Lagrange.eval_basis_not_at_node hi (hz i hi)]
    have ha := sub_ne_zero.mpr (h1 i hi)
    have hb := sub_ne_zero.mpr (hz i hi)
    dsimp only [q] at hq ⊢
    field_simp
    ring
  have hz' := sub_ne_zero.mpr hz1
  apply mul_left_cancel₀ hz'
  rw [mul_sub, mul_inv_cancel₀ hz', mul_sum, sum_congr rfl hw, sum_sub_distrib,
    ← mul_sum, hsum, hsum, mul_one, sub_sub_cancel, ← mul_assoc,
    mul_inv_cancel₀ hz', one_mul, prod_div_distrib]
  simp only [q, Lagrange.eval_nodal]

theorem circulo_suma {f : ℕ → ℂ → ℂ} (hf : ∀ i ∈ s, CircleIntegrable (f i) 0 R) :
    (∮ z in C((0:ℂ), R), ∑ i ∈ s, f i z) = ∑ i ∈ s, ∮ z in C((0:ℂ), R), f i z := by
  simp only [circleIntegral, Finset.smul_sum]
  exact intervalIntegral.integral_finset_sum (fun i hi => (hf i hi).out)

open Metric

/-- Fórmula exacta del resto. Se integra la diferencia de los núcleos,
con el mismo F y el mismo contorno para los d+1 nodos y para uno. -/
theorem resto (hR : 1 < R) (hs : s.Nonempty) (hx : Set.InjOn x s)
    (hne : ∀ i ∈ s, ‖x i‖ < 1) (hF : DifferentiableOn ℂ F (closedBall 0 R)) :
    F 1 - (∑ i ∈ s, peso s x i * F (x i)) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • ∮ z in C((0:ℂ), R),
        (z-1)⁻¹ * (∏ i ∈ s, ((1-x i)/(z-x i))) * F z := by
  have hR0 : 0 ≤ R := by linarith
  have hn1 : ‖(1:ℂ)‖ < R := by simpa
  have hxn (i : ℕ) (hi : i ∈ s) := (hne i hi).trans hR
  have hne1 (i : ℕ) (hi : i ∈ s) : (1:ℂ) ≠ x i := by
    intro he
    have h := hne i hi
    rw [← he, norm_one] at h
    exact lt_irrefl _ h
  have hn {w z : ℂ} (hw : ‖w‖ < R) (hz : z ∈ sphere (0:ℂ) R) : z ≠ w := by
    have he : ‖z‖ = R := by simpa only [mem_sphere,dist_zero_right] using hz
    exact fun e => hw.ne (e ▸ he)
  let f (w z : ℂ) := (z-w)⁻¹ * F z
  let g (i : ℕ) (z : ℂ) := peso s x i * f (x i) z
  have hc {w : ℂ} (hw : ‖w‖ < R) : ContinuousOn (f w) (sphere 0 R) := by
    exact ((continuousOn_id.sub continuousOn_const).inv₀
      (fun _ hz => sub_ne_zero.mpr (hn hw hz))).mul
        (hF.continuousOn.mono sphere_subset_closedBall)
  have hg (i : ℕ) (hi : i ∈ s) : ContinuousOn (g i) (sphere 0 R) :=
    continuousOn_const.mul (hc (hxn i hi))
  have hf {w : ℂ} (hw : ‖w‖ < R) :
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C((0:ℂ), R), f w z) = F w := by
    have hm : w ∈ ball (0:ℂ) R := by simpa only [mem_ball,dist_zero_right]
    exact (hF.mono closure_ball_subset_closedBall).diffContOnCl.two_pi_i_inv_smul_circleIntegral_sub_inv_smul hm
  have he (i : ℕ) (hi : i ∈ s) : peso s x i * F (x i) =
      (2 * Real.pi * Complex.I : ℂ)⁻¹ • (∮ z in C((0:ℂ), R), g i z) := by
    unfold g
    rw [circleIntegral.integral_const_mul, ← mul_smul_comm, hf (hxn i hi)]
  rw [← hf hn1, sum_congr rfl he, ← Finset.smul_sum,
    ← circulo_suma (f := g) (fun i hi => (hg i hi).circleIntegrable hR0),
    ← smul_sub, ← circleIntegral.integral_sub ((hc hn1).circleIntegrable hR0)
      ((continuousOn_finset_sum _ hg).circleIntegrable hR0)]
  congr 1
  apply circleIntegral.integral_congr hR0
  intro z hz
  dsimp only
  rw [← nucleo hs hx hne1 (fun i hi => hn (hxn i hi) hz) (hn hn1 hz), sub_mul, sum_mul]
  simp only [g, f, mul_assoc]

/-- La longitud del círculo cancela una de las d+1 potencias de R⁻¹. -/
theorem cota_resto (hR : 1 < R)
    (hx : Set.InjOn x (range (d+1)))
    (hr : ∀ i ∈ range (d+1), ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧ x i = y)
    (hF : DifferentiableOn ℂ F (closedBall 0 R))
    (hmax : ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ B) :
    ‖F 1 - (∑ i ∈ range (d+1), peso (range (d+1)) x i * F (x i))‖ ≤
      B/(R-1)/R^d := by
  have h0 : 0 < R := by linarith
  have h1 : 0 < R - 1 := by linarith
  have hn (i : ℕ) (hi : i ∈ range (d+1)) : ‖x i‖ < 1 := by
    obtain ⟨y,hy,hy',he⟩ := hr i hi
    rwa [he, Complex.norm_of_nonneg hy]
  rw [resto hR (nonempty_range_iff.mpr (by omega)) hx hn hF]
  refine le_trans (b := R * ((R-1)⁻¹ * (1/R)^(d+1) * B)) ?_ ?_
  · apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const h0.le
    intro z hz
    have he : ‖z‖ = R := by simpa only [mem_sphere, dist_zero_right] using hz
    have hker : R - 1 ≤ ‖z-1‖ := by
      simpa only [he,norm_one] using norm_sub_norm_le z (1:ℂ)
    have hprod :
        (∏ i ∈ range (d+1), ‖(1-x i)/(z-x i)‖) ≤ (1/R)^(d+1) := by
      refine (prod_le_prod (g := fun _ => (1:ℝ)/R) (fun _ _ => norm_nonneg _) ?_).trans_eq
        (by rw [prod_const, card_range])
      intro i hi
      obtain ⟨y,hy,hy',hyx⟩ := hr i hi
      have hz' : R - y ≤ ‖z-(y:ℂ)‖ := by
        simpa only [he,Complex.norm_of_nonneg hy] using norm_sub_norm_le z (y:ℂ)
      rw [hyx,norm_div,← Complex.ofReal_one, ← Complex.ofReal_sub,
        Complex.norm_of_nonneg (sub_nonneg.mpr hy'.le),
        div_le_div_iff₀ (by linarith : 0 < ‖z-(y:ℂ)‖) h0]
      nlinarith
    rw [norm_mul, norm_mul, norm_inv, norm_prod]
    exact mul_le_mul (mul_le_mul (inv_anti₀ h1 hker) hprod (by positivity) (by positivity))
      (hmax z he.le) (norm_nonneg _) (by positivity)
  · rw [pow_succ, div_pow, one_pow]
    exact le_of_eq (by field_simp; ring)

/-- Interpolación en v con el factor exacto del artículo. -/
theorem interpolacion (he : 0 < η) (he' : η ≤ 1) (hR : 1 < R)
    (hD : 0 ≤ D)
    (hF : DifferentiableOn ℂ F (closedBall 0 R))
    (hreal : ∀ y : ℝ, 0 ≤ y → y ≤ η/2 → ‖F y‖ ≤ D)
    (hmax : ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ B) (hd : 0 < d) :
    ‖F 1‖ ≤ (4*Real.exp 1/η)^d * D + (B/(R-1))/R^d := by
  let x := nodo η d
  let s := range (d+1)
  let P := ∑ i ∈ s, peso s x i * F (x i)
  have hr (i : ℕ) (hi : i ∈ range (d+1)) :
      ∃ y : ℝ, 0 ≤ y ∧ y < 1 ∧ x i = y := by
    obtain ⟨h0,h1⟩ := intervalo he hd hi
    exact ⟨_,h0,by linarith,rfl⟩
  have hres := cota_resto hR (distintos he hd) hr hF hmax
  have hpol : ‖P‖ ≤ (4*Real.exp 1/η)^d * D := by
    refine (norm_sum_le s (fun i => peso s x i * F (x i))).trans ?_
    refine le_trans (b := (∑ i ∈ s, ‖peso s x i‖) * D) ?_
      (mul_le_mul_of_nonneg_right (suma_pesos he he' hd) hD)
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [norm_mul]
    obtain ⟨h0,h1⟩ := intervalo he hd hi
    exact mul_le_mul_of_nonneg_left (hreal _ h0 h1) (norm_nonneg _)
  calc
    _ = ‖P + (F 1 - P)‖ := by rw [add_comm, sub_add_cancel]
    _ ≤ ‖P‖ + ‖F 1 - P‖ := norm_add_le _ _
    _ ≤ _ := add_le_add hpol hres

/-- Artículo 6, ecuación (scalar). B es el mayorante común del error y de su
promedio en el disco. La constante del contorno se mantiene explícita. -/
theorem escalar {ι : Type} {S : Finset ι} {E : Finset ι → ℝ}
    (hη : 0 < η) (hη1 : η ≤ 1) (hR : 1 < R) (hR2 : R < 2)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hglobal : ∀ Y ⊆ S, |E Y| ≤ B)
    (hcaras : ∀ Y ⊆ S, (Y.card : ℝ) ≤ η * S.card → |E Y| ≤ D)
    (hrad : ∀ v : ℂ, ‖v‖ ≤ R → ‖mediaActiva S E (v/(2-v))‖ ≤ B)
    {d : ℕ} (hd : 0 < d) :
    |E S| ≤ (4*Real.exp 1/η)^d * (D + B * Real.exp (-((Real.log 2 - 1/2)*η)*S.card))
      + (B/(R-1))/R^d := by
  let H := fun v : ℂ => mediaActiva S E (v/(2-v))
  have hf : DifferentiableOn ℂ H (closedBall 0 R) := by
    intro v hv
    have hb : ‖v‖ ≤ R := by simpa only [mem_closedBall,dist_zero_right] using hv
    have hn : 2 - v ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he,Complex.norm_two] at hb
      exact (not_le.mpr hR2) hb
    have hi : DifferentiableAt ℂ (fun w : ℂ => w/(2-w)) v :=
      differentiableAt_id.div ((differentiableAt_const _).sub differentiableAt_id) hn
    exact ((activaDif S E _).comp v hi).differentiableWithinAt
  have hreal (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ η/2) :
      ‖H x‖ ≤ D + B * Real.exp (-((Real.log 2 - 1/2)*η)*S.card) := by
    have hz : 1 ≤ 2-x := by linarith
    have he := activaReal hη1 hB hD hglobal hcaras (div_nonneg hx (by linarith : 0 ≤ 2-x))
      ((div_le_self hx hz).trans hx')
    simpa only [H,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat] using he
  have he := interpolacion (D := D + B * Real.exp (-((Real.log 2 - 1/2)*η)*S.card))
    hη hη1 hR (by positivity) hf hreal hrad hd
  dsimp only [H] at he
  rwa [show (2:ℂ) - 1 = 1 by norm_num,div_one,activaUno,Complex.norm_real,Real.norm_eq_abs] at he

end
end ReinasC2Articulo.Escalar
