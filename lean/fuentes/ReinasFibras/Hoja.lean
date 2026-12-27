import ReinasFirmada.Cuadratica

namespace ReinasFibras.Hoja
open Finset MeasureTheory Filter ReinasFirmada.Fases ReinasDoble.Borde
open ReinasDiscos.Ancla (Clase)
open ReinasComponentes.Llegada (parcialesZ)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

local instance periodoHoja : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {C ρ Y X : ℝ}

/-- La cota radial, antes de introducir el cociente gamma. Se integra
    la suma firmada de todos los emparejamientos parciales. -/
theorem bordeRadial (hd : Clase D C ρ) (hy : 0 ≤ Y) (hg : Y*ρ < 1)
    (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (z : ℂ) (hz : ‖z‖ ≤ Y) :
    ‖parcialesZ D z‖ ≤ Real.exp (coste C ρ Y * Real.sqrt s) := by
  letI := probabilidad s
  obtain ⟨g⟩ := campos hf hc
  let v := z ^ (((2:ℕ):ℂ)⁻¹)
  have hv : v^2 = z := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hw := g.wick v
  rw [hv] at hw
  rw [hw]
  obtain ⟨hi,hl⟩ := laplace hd hy hg
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun x => ?_)).trans hl
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radialNN x)]
  apply mul_le_mul_of_nonneg_left _ (radialNN x)
  have hs : 0 < (s:ℝ) := by exact_mod_cast hd.tam
  have hx := energiaNN D x
  refine (faseLe g hd.tam v x).trans ?_
  rw [hv]
  calc
    _ ≤ (Real.exp (‖z‖*energia D x/(s:ℝ)))^s :=
      pow_le_pow_left₀ (by positivity) (by rw [add_comm]; exact Real.add_one_le_exp _) s
    _ ≤ _ := by
      rw [← Real.exp_nat_mul,mul_div_cancel₀ _ hs.ne']
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hz hx)

theorem energiaGrados (hd : Clase D C ρ) (hy : 0 ≤ Y) (hg : Y*ρ < 1)
    (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1) :
    (∑ j ∈ range (s+1), ‖coeficiente D Y j‖^2) ≤
      (Real.exp (coste C ρ Y * Real.sqrt s))^2 := by
  letI := volumenUno
  rw [← sumaCuadrados,cuadratica]
  let A := (Real.exp (coste C ρ Y * Real.sqrt s))^2
  have he : (∫ _t : Angulo, A) = A := by simp
  refine (le_trans (le_abs_self _ ) ?_)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (integrable_const A)
    (Eventually.of_forall fun t => ?_)).trans he.le
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) (bordeRadial hd hy hg hf hc _ ?_) 2
  have hp : ‖fourier 1 t‖ = 1 := Circle.norm_coe _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hy,hp,mul_one]

/-- La dilatación es exacta después de reunir los pesos de cada grado. -/
theorem cambiaRadio (D : Fin s → Fin s → ℝ) (Y u : ℝ) (j : ℕ) :
    ‖coeficiente D (Real.exp (-u)*Y) j‖ =
      Real.exp ((j:ℝ)*(-u)) * ‖coeficiente D Y j‖ := by
  have he : coeficiente D (Real.exp (-u)*Y) j =
      ((Real.exp (-u):ℂ)^j) * coeficiente D Y j := by
    unfold coeficiente
    rw [mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases hu : U.card = j
    · rw [if_pos hu,if_pos hu,hu,Complex.ofReal_mul,mul_pow,mul_assoc]
    · rw [if_neg hu,if_neg hu,mul_zero]
  rw [he,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _),Real.exp_nat_mul]

/-- Para X < Y basta controlar j ≤ (coste + 1) √s / log(Y/X). -/
def bajo (s : ℕ) (C ρ Y X : ℝ) (j : ℕ) : Prop :=
  (j:ℝ) * Real.log (Y/X) ≤ (coste C ρ Y + 1) * Real.sqrt s

def prefijo (D : Fin s → Fin s → ℝ) (C ρ Y X : ℝ) : ℝ :=
  ∑ j ∈ (range (s+1)).filter (bajo s C ρ Y X), ‖coeficiente D X j‖^2

theorem radioInterior (hx : 0 < X) (hy : X < Y) :
    0 < Real.log (Y/X) ∧ Real.exp (-Real.log (Y/X)) * Y = X := by
  have hp := hx.trans hy
  refine ⟨Real.log_pos ((one_lt_div hx).mpr hy),?_⟩
  rw [Real.exp_neg,Real.exp_log (div_pos hp hx),inv_div,div_mul_cancel₀ _ hp.ne']

/-- La cola entera tiene un presupuesto exponencial. La comparación
    con el segundo círculo no paga ni el cardinal de los grados ni
    la suma de los módulos de los pesos de un grado. -/
theorem cola (hd : Clase D C ρ) (hx : 0 < X) (hy : X < Y) (hg : Y*ρ < 1)
    (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1) :
    (∑ j ∈ (range (s+1)).filter (fun j => ¬ bajo s C ρ Y X j), ‖coeficiente D X j‖^2)
      ≤ Real.exp (-2 * Real.sqrt s) := by
  let A := (coste C ρ Y + 1)*Real.sqrt s
  let S := (range (s+1)).filter (fun j => ¬ bajo s C ρ Y X j)
  have he := energiaGrados hd (hx.trans hy).le hg hf hc
  have hj (j : ℕ) (h : j ∈ S) :
      ‖coeficiente D X j‖ ≤ Real.exp (-A) * ‖coeficiente D Y j‖ := by
    have ha : A < (j:ℝ) * Real.log (Y/X) := lt_of_not_ge (mem_filter.mp h).2
    have hdil := cambiaRadio D Y (Real.log (Y/X)) j
    rw [(radioInterior hx hy).2,mul_neg] at hdil
    rw [hdil]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (neg_le_neg ha.le)) (norm_nonneg _)
  calc
    _ ≤ ∑ j ∈ S, Real.exp (-A)^2 * ‖coeficiente D Y j‖^2 := by
      refine sum_le_sum fun j h => ?_
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hj j h) 2
    _ ≤ Real.exp (-A)^2 * (Real.exp (coste C ρ Y * Real.sqrt s))^2 := by
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)).trans he
    _ = _ := by
      rw [← mul_pow,← Real.exp_add,sq,← Real.exp_add]
      congr 1
      unfold A
      ring

theorem reduceGrados (hd : Clase D C ρ) (hx : 0 < X) (hy : X < Y) (hg : Y*ρ < 1)
    (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1) :
    cuadratica D X ≤ prefijo D C ρ Y X + Real.exp (-2 * Real.sqrt s) := by
  rw [sumaCuadrados,← sum_filter_add_sum_filter_not (range (s+1)) (bajo s C ρ Y X)]
  exact add_le_add le_rfl (cola hd hx hy hg hf hc)

end
end ReinasFibras.Hoja
