import ReinasDoble.CompresionFisica
import ReinasDoble.Plano

namespace ReinasDoble.Equilibrio
open Finset Filter Topology ReinasMetas.Exterior ReinasCorrespondencia ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasDiscos
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 1650

variable {U Y : Atomos} {L P Q T d : Finset ℕ} {s n j : ℕ}
  {q : Finset ℕ → ℝ} {B : ℝ}

/-- Al variar la posición del corte complejo, las dos medidas de los
extremos tienen masa uno sobre la misma fila. -/
theorem desplazamiento (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hm : ∀ z, Margen U L (recorrido Y P Q s q) z)
    {i : ℕ} (hi : i ∈ L) (z t : ℂ) :
    let x := recorrido Y P Q s q
    ∑ a ∈ ramaFila U L i, ‖x a z - x a t‖ ≤ 2*‖z-t‖ := by
  intro x
  let p := precioOrigen P Q s
  let f := fun a => if a ∈ Y then q a else 0
  have hp (a) : 0 ≤ p a := by
    unfold p precioOrigen
    split_ifs <;> positivity
  have hf (a) : 0 ≤ f a := by
    by_cases hy : a ∈ Y
    · simpa [f,hy] using hq a hy
    · simp [f,hy]
  have e₀ : ∑ a ∈ ramaFila U L i, p a = 1 := by
    simpa [Complex.re_sum,p,recorrido] using congrArg Complex.re (hm 0 i hi)
  have e₁ : ∑ a ∈ ramaFila U L i, f a = 1 := by
    simpa [Complex.re_sum,f,recorrido,apply_ite Complex.re] using congrArg Complex.re (hm 1 i hi)
  have ev (a) : ‖x a z - x a t‖ ≤ ‖z-t‖ * (f a + p a) := by
    have eq : x a z - x a t = (z-t)*((f a : ℂ) - (p a : ℂ)) := by
      by_cases hy : a ∈ Y <;> simp [x,f,p,recorrido,hy] <;> ring
    rw [eq,norm_mul]
    refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans_eq ?_) (norm_nonneg _)
    rw [Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (hf a),abs_of_nonneg (hp a)]
  refine (sum_le_sum fun a _ => ev a).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,e₀,e₁]
  ring

theorem gramVaria (hc : U ⊆ catalogo n T) (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hm : ∀ z, Margen U L (recorrido Y P Q s q) z) (z t : ℂ) :
    let G := gramAxial U L P Q s (recorrido Y P Q s q)
    filasC (G z - G t) (8*‖z-t‖) := by
  intro G i
  let I := ramaFila U L i
  let x := recorrido Y P Q s q
  let f := fun a => x a z - x a t
  have hi : I ⊆ U := fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).1
  have e (k : L) : (G z - G t) i k = bruto I f k := by
    change (entrada U L P Q s x z i k - entrada U L P Q s x t i k) = _
    unfold entrada bruto
    rw [add_sub_add_right_eq_sub,← sum_sub_distrib]
    apply sum_congr rfl
    intro a _
    by_cases hv : (k:ℕ) ∈ a <;> simp [hv,f]
  simp only [e]
  rw [← sumaL L (fun k => ‖bruto I f k‖)]
  refine (masaBruta hc hi L f).trans ?_
  exact (mul_le_mul_of_nonneg_left (desplazamiento hq hm i.property z t)
    (show (0:ℝ) ≤ 4 by norm_num)).trans_eq (by ring)

/-- El mismo radio local vale alrededor de cualquier ancla invertible. -/
theorem mueve {K : ℝ} (hk : 0 < K) (hc : U ⊆ catalogo n T)
    (hq : ∀ a ∈ Y, 0 ≤ q a) (hm : ∀ z, Margen U L (recorrido Y P Q s q) z)
    (z t : ℂ) (hz : ‖z-t‖ ≤ 1/(16*K)) :
    let G := gramAxial U L P Q s (recorrido Y P Q s q)
    (G t).det ≠ 0 → filasC (G t)⁻¹ K →
    (G z).det ≠ 0 ∧ filasC (G z)⁻¹ (2*K) := by
  intro G hd ht
  refine inversaPorResiduo (N:=(G t)⁻¹) (by positivity : 0 ≤ 2*K) ?_ ?_
  · intro i
    exact (ht i).trans_eq (by ring)
  · have e : 1-(G t)⁻¹*G z = (G t)⁻¹*(G t-G z) := by
      rw [mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
    rw [e]
    have he := filasProducto ht (gramVaria hc hq hm t z) (by positivity)
    intro i
    refine (he i).trans ?_
    rw [norm_sub_rev t z]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ) ≤ 8))
      hk.le).trans_eq (by field_simp <;> ring)

/-- Datos de la hija con radio independiente de la dimensión. Se usa el origen
de torres y la cota de la perturbación. No hay hipótesis matricial externa. -/
theorem radioHijas
    (H : FondoAxial U L P Q s) (hc : U ⊆ catalogo n T)
    (hy : Y ⊆ fibrasFila U L) (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hm : ∀ i ∈ L, ∑ a ∈ Y with i ∈ a, q a = 1)
    (hb : 1 ≤ B) (hf : ∀ a ∈ Y, 1 < a.card → q a ≤ B/s)
    (hj : j ∈ P) (hd : d ∈ ramaFila U L j) (hs : 1 < s)
    (ht : 4915200*B ≤ s) :
    let x := recorrido Y P Q s q
    let M := L \ d
    ∃ (v : ℕ → ℂ → ℂ) (y : Finset ℕ → ℂ → ℂ),
      OrigenPlano U M (P ∩ M) (Q ∩ M) (s-1) y ∧
      (∀ i ∈ M, AnalyticAt ℂ (v i) 0) ∧ Calibre U M x y v ∧
      (∀ᶠ z in 𝓝 (0:ℂ), Margen U M y z) ∧ Borde U M y (s-1) (1/64) (20*B) ∧
      (∀ z ∈ Metric.ball (0:ℂ) (1/32), Margen U M y z ∧ ∀ i, ‖v i z‖ ≤ 640*B/s) := by
  let x := recorrido Y P Q s q
  let G := gramAxial U L P Q s x
  let D := Metric.ball (0:ℂ) (1/32)
  have h₀ := arranque H (by omega) (origenRecorrido Y U L P Q s q)
  have mm : ∀ z, Margen U L x z := (equilibrioPadre H hy hq hm hb hf).2.2.1
  have e (z : ℂ) (hz : z ∈ D) : (G z).det ≠ 0 ∧ filasC (G z)⁻¹ 4 := by
    have ht' : ‖z-0‖ ≤ 1/(16*(2:ℝ)) := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).le.trans (by norm_num)
    simpa only [show 2*(2:ℝ)=4 by norm_num] using
      mueve (by norm_num : (0:ℝ)<2) hc hq mm z 0 ht' h₀.1 h₀.2
  have he : Metric.closedBall (0:ℂ) (1/64) ⊆ D :=
    Metric.closedBall_subset_ball (by norm_num)
  have hz : ∀ z ∈ D, ‖z‖ ≤ 2 := by
    intro z h
    have hv := Metric.mem_ball.mp h
    rw [dist_zero_right] at hv
    exact hv.le.trans (by norm_num)
  have hh := desdePadre H hc hy hq hm hb hf hj hd hs (show IsOpen D from Metric.isOpen_ball)
    hz (by norm_num : (1:ℝ) ≤ 4) (by linarith only [ht]) (by norm_num) he
    (fun z h => (e z h).1) (fun z h => (e z h).2)
  simpa only [show (80:ℝ)*(2*4)=640 by norm_num] using hh

/-- Los datos de partida y todas las ramas comparten radio y cota de borde. -/
theorem bordesComunes
    (H : FondoAxial U L P Q s) (hc : U ⊆ catalogo n T)
    (hy : Y ⊆ fibrasFila U L) (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hm : ∀ i ∈ L, ∑ a ∈ Y with i ∈ a, q a = 1)
    (hb : 1 ≤ B) (hf : ∀ a ∈ Y, 1 < a.card → q a ≤ B/s)
    (hs : 1 < s) (ht : 4915200*B ≤ s) :
    let x := recorrido Y P Q s q
    Borde U L x s (1/64) (20*B) ∧
    ∀ j ∈ P, ∀ d ∈ ramaFila U L j,
      let M := L \ d
      ∃ (v : ℕ → ℂ → ℂ) (y : Finset ℕ → ℂ → ℂ),
        OrigenPlano U M (P ∩ M) (Q ∩ M) (s-1) y ∧
        (∀ i ∈ M, AnalyticAt ℂ (v i) 0) ∧ Calibre U M x y v ∧
        (∀ᶠ z in 𝓝 (0:ℂ), Margen U M y z) ∧ Borde U M y (s-1) (1/64) (20*B) := by
  intro x
  have ho : Borde U L x s 1 B := (equilibrioPadre H hy hq hm hb hf).2.2.2
  have mov (a : Finset ℕ) (z : ℂ) (hz : ‖z‖ = 1/64) :
      ‖x a z - x a 0‖ ≤ ‖x a 1 - x a 0‖ := by
    have h : x a z - x a 0 = z*(x a 1 - x a 0) := by unfold x recorrido; ring
    rw [h,norm_mul,hz]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  constructor
  · refine ⟨by norm_num,by linarith,?_,?_,?_⟩
    · intro a ha
      exact (ho.regular a ha).mono (Metric.closedBall_subset_closedBall (by norm_num))
    · intro i hi z hz
      exact (mov _ z hz).trans ((ho.vacante i hi 1 norm_one).trans (by linarith))
    · intro a ha hcard z hz
      exact (mov _ z hz).trans ((ho.varios a ha hcard 1 norm_one).trans
        (div_le_div_of_nonneg_right (by linarith) (by positivity)))
  · intro j hj d hd
    obtain ⟨v,y,h₀,h₁,h₂,h₃,h₄,_⟩ := radioHijas H hc hy hq hm hb hf hj hd hs ht
    exact ⟨v,y,h₀,h₁,h₂,h₃,h₄⟩

end
end ReinasDoble.Equilibrio
