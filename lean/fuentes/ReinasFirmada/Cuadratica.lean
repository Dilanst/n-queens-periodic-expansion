import ReinasFirmada.Radiales
import Mathlib.Algebra.GeomSum

namespace ReinasFirmada.Fases
open Finset MeasureTheory Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasDoble.Borde (coste)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000

local instance periodoCuadratica : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {s J : ℕ} {D : Fin s → Fin s → ℝ} {R X M : ℝ}

/-- Coeficiente de grado j en el radio X. La suma se efectúa antes de
    tomar el cuadrado, conservando las cancelaciones de los pesos. -/
def coeficiente (D : Fin s → Fin s → ℝ) (X : ℝ) (j : ℕ) : ℂ :=
  ∑ U ∈ parciales s, if U.card = j then
    (X:ℂ)^U.card * ((∏ p ∈ U, centrada D p : ℝ):ℂ) else 0

def cuadratica (D : Fin s → Fin s → ℝ) (X : ℝ) :=
  ∫ t : Angulo, ‖parcialesZ D ((X:ℂ) * fourier 1 t)‖^2

theorem expansion (D : Fin s → Fin s → ℝ) (X : ℝ) (z : ℂ) :
    parcialesZ D ((X:ℂ)*z) = ∑ j ∈ range (s+1), coeficiente D X j * z^j := by
  unfold parcialesZ coeficiente
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun U hu => ?_
  rw [sum_eq_single_of_mem U.card (mem_range.mpr (Nat.lt_succ_of_le (cabeParcial hu)))]
  · rw [if_pos rfl,mul_pow]
    ring
  · intro j _ hj
    rw [if_neg (Ne.symm hj),zero_mul]

/-- Parseval finito en el círculo de medida uno. -/
theorem parseval (S : Finset ℕ) (a : ℕ → ℂ) :
    (∫ t : Angulo, ‖∑ j ∈ S, a j * (fourier 1 t)^j‖^2) =
      ∑ j ∈ S, ‖a j‖^2 := by
  let g (i j : ℕ) (t : Angulo) :=
    (a i * conj (a j)) * ((fourier 1 t)^i * (conj (fourier 1 t))^j)
  have hi (i j : ℕ) : Integrable (g i j) := by
    have ha := angularIntegrable 1 1 i j
    unfold angular at ha
    simp only [Real.sqrt_one,Complex.ofReal_one,one_mul] at ha
    exact ha.const_mul (a i * conj (a j))
  have he (i j : ℕ) : (∫ t, g i j t) =
      (a i * conj (a j)) * (if i = j then 1 else 0) := by
    unfold g
    rw [integral_const_mul,ortogonal (e:=1) one_ne_zero]
  have hn (z : ℂ) : ((‖z‖^2:ℝ):ℂ) = z * conj z := by
    rw [Complex.sq_norm,Complex.mul_conj]
  have hs (t : Angulo) :
      ((‖∑ j ∈ S, a j * (fourier 1 t)^j‖^2:ℝ):ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, g i j t := by
    rw [hn,map_sum,sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_mul,map_pow]
    unfold g
    ring
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal,Complex.ofReal_sum]
  simp_rw [hs]
  rw [integral_finset_sum S (f:=fun i t => ∑ j ∈ S, g i j t)
    (fun i _ => integrable_finset_sum S (f:=g i) (fun j _ => hi i j))]
  refine sum_congr rfl fun i hiS => ?_
  rw [integral_finset_sum S (f:=g i) (fun j _ => hi i j),sum_eq_single_of_mem i hiS]
  · rw [he,if_pos rfl,mul_one,hn]
  · intro j _ hj
    rw [he,if_neg (Ne.symm hj),mul_zero]

theorem sumaCuadrados (D : Fin s → Fin s → ℝ) (X : ℝ) :
    cuadratica D X = ∑ j ∈ range (s+1), ‖coeficiente D X j‖^2 := by
  unfold cuadratica
  simp_rw [expansion]
  exact parseval _ _

theorem geometrica {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1)
    {z : ℂ} (hz : ‖z‖ ≤ q) (N : ℕ) :
    ∑ j ∈ range N, (‖z‖^j)^2 ≤ (1-q^2)⁻¹ := by
  have h : 0 < 1 - q^2 := by
    nlinarith only [mul_pos (sub_pos.mpr hq1) (show 0 < 1+q by positivity)]
  calc
    _ ≤ ∑ j ∈ range N, (q^2)^j := by
      refine sum_le_sum fun j _ => ?_
      rw [← pow_mul,Nat.mul_comm j 2,pow_mul]
      exact pow_le_pow_left₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hz 2) _
    _ ≤ _ := by
      rw [← one_div,le_div_iff₀ h,geom_sum_mul_neg]
      exact sub_le_self _ (by positivity)

/-- Al pasar a un disco estrictamente interior, Cauchy–Schwarz sólo
    cuesta el factor geométrico 1 / sqrt (1 - (R/X)^2). -/
theorem desdeCuadratica (hr : 0 ≤ R) (hx : R < X) (hm : 0 ≤ M)
    (hc : cuadratica D X ≤ M^2 * (1-(R/X)^2))
    (y : ℂ) (hy : ‖y‖ ≤ R) : ‖parcialesZ D y‖ ≤ M := by
  have hX := hr.trans_lt hx
  let z := y / (X:ℂ)
  have hz : ‖z‖ ≤ R/X := by
    rw [show z = y / (X:ℂ) from rfl,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hX]
    exact div_le_div_of_nonneg_right hy hX.le
  have h0 : 0 ≤ R/X := div_nonneg hr hX.le
  have h1 : R/X < 1 := (div_lt_one hX).mpr hx
  have hd : 0 < 1-(R/X)^2 := by
    nlinarith only [mul_pos (sub_pos.mpr h1) (show 0 < 1+R/X by positivity)]
  have he : parcialesZ D y = ∑ j ∈ range (s+1), coeficiente D X j * z^j := by
    rw [← expansion,show (X:ℂ)*z = y from mul_div_cancel₀ y (Complex.ofReal_ne_zero.mpr hX.ne')]
  rw [sumaCuadrados] at hc
  have hnorm := norm_sum_le (range (s+1)) (fun j => coeficiente D X j * z^j)
  simp only [norm_mul,norm_pow] at hnorm
  rw [he]
  refine le_of_sq_le_sq ?_ hm
  calc
    _ ≤ (∑ j ∈ range (s+1), ‖coeficiente D X j‖ * ‖z‖^j)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ ≤ (∑ j ∈ range (s+1), ‖coeficiente D X j‖^2) *
        ∑ j ∈ range (s+1), (‖z‖^j)^2 :=
      sum_mul_sq_le_sq_mul_sq _ (fun j => ‖coeficiente D X j‖) (fun j => ‖z‖^j)
    _ ≤ (M^2 * (1-(R/X)^2)) * (1-(R/X)^2)⁻¹ :=
      mul_le_mul hc (geometrica h0 h1 hz _) (sum_nonneg fun _ _ => sq_nonneg _)
        (mul_nonneg (sq_nonneg _) hd.le)
    _ = M^2 := by rw [mul_assoc,mul_inv_cancel₀ hd.ne',mul_one]

/-- La última entrada sobre parciales es una sola desigualdad real sobre
    un radio mayor. El control ya no recibe campos ni cota de cola gamma. -/
theorem controlCuadratico {r Rext W B lam b K C ρ : ℝ}
    (hr : 0 < r) (hr0 : r ≤ 1/288) (hR : 2*r ≤ R) (hext : R < Rext)
    (hx : Rext < X) (hg : Rext*ρ < 1) (hl : 0 < lam) (hl1 : lam ≤ 1)
    (he : Real.log R = lam*(Real.log R - Real.log r)) (hb : 0 < b) (hk : 1 ≤ K)
    (hB : constanteRecorte b (baseCoste (baseDiagramas*K^18)) J ≤ B)
    (hM : 0 ≤ M) (hW : (M+1)*Real.exp W ≤ B) :
    ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} {U : Finset (Finset ℕ)} {L : Finset ℕ}
      {w : Finset ℕ → ℝ} (H : PlanoTorres s U L w) (D : Fin s → Fin s → ℝ)
      (a c : Fin s → ℝ) (q V : ℝ) (P : ℂ → ℂ) (m : Motor s K),
      b*(n:ℝ) ≤ (s:ℝ) → Clase D C ρ →
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      (∀ i j, H.entrada i j = a i * c j * D i j) →
      (∏ v ∈ H.V, w {v}) * ((∏ i, a i) * ∏ j, c j) = Real.exp q →
      DifferentiableOn ℂ P (closedBall 0 R) → P 0 = logPlano s → P 1 = ((V-q:ℝ):ℂ) →
      PruebaLocal m (bruta (auxiliar H) L (curva H D)
        (fun _ => accion (auxiliar H) (curva H D) 0) (cuentaFila (filasDe H)) r)
        (ordenInsercion J n) (gradoAux (ordenInsercion J n) J) →
      CampoConexo m P (fun _ => accion (auxiliar H) (curva H D) 0) r J
        (ordenInsercion J n) →
      (∀ z ∈ closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W) →
      cuadratica D X ≤ M^2 * (1-(Rext/X)^2) →
      ControlHoja U w L V (caja (2*B)*pesoOrden n J lam) := by
  have hR0 : 0 ≤ Rext := by linarith
  filter_upwards [controlConCrecimiento (coste C ρ Rext) hr hr0 hR hext hl hl1 he hb hk
    hB hM hW] with n hn
  intro s U L w H D a c q V P m hs hd hf hc heq hq hp hp0 hp1 huv hcampo hw h2
  exact hn H D a c q V P m hs (fun i j => (hd.entrada i j).1) hf heq hq hp hp0 hp1
    huv hcampo hw (desdeCuadratica hR0 hx hM h2) (crecimiento hd hR0 hg hf hc)

end
end ReinasFirmada.Fases
