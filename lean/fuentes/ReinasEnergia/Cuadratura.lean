import ReinasEnergia.CuadraturaProducto

namespace ReinasEnergia
open ReinasOperador ReinasGanancia ReinasTaylor ReinasL2 MeasureTheory Set
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000


/-- Error de la suma exterior cuando se reemplaza cada integral interior
por un valor aproximado con error uniforme E. -/
theorem errorInterior {n : ℕ} {hn : 0 < n} {f : Linea → ℝ} {E B : ℝ}
    {u v : Etiqueta n hn → ℝ} (hE : 0 ≤ E) (hB : 0 ≤ B)
    (h : ∀ i, |u i - v i| ≤ E) (hb : ∀ x, |f x| ≤ B) :
    |1/(n:ℝ) * (∑ i, u i * f (lineaFis i)) -
      1/(n:ℝ) * (∑ i, v i * f (lineaFis i))| ≤ 6*B*E := by
  have hh : 0 ≤ 1/(n:ℝ) := by positivity
  rw [← mul_sub, ← Finset.sum_sub_distrib, abs_mul, abs_of_nonneg hh]
  have hh' : (∑ i, |u i * f (lineaFis i) - v i * f (lineaFis i)|) ≤
      ∑ _i : Etiqueta n hn, E*B := by
    refine Finset.sum_le_sum ?_
    intro i _
    rw [← sub_mul, abs_mul]
    exact mul_le_mul (h i) (hb _) (abs_nonneg _) hE
  apply (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hh') hh).trans
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right (tamFisico n hn) (mul_nonneg hE hB)]

theorem cuadratura : LeyCuadratura := by
  intro P hp M hm f hf ε he
  let v := clase f
  have hv : Representa f v := representaClase hf.1
  let B := 1 + M + 780*M^2 + 780*M^2*‖v‖^2
  have hm0 := hm.1
  have hz := sq_nonneg M
  have hz' := mul_nonneg hz (sq_nonneg ‖v‖)
  have hb : 1 ≤ B := by unfold B; linarith only [hm0,hz,hz']
  have hb' := zero_le_one.trans hb
  have hM : M ≤ B := by unfold B; linarith only [hz,hz']
  have fs : OscilaHoja f B (fun _ => ∅) (modHoja B) := by
    apply oscilacionRaiz hb hf.1
    · intro x
      exact (hf.2.1 x).trans (by unfold B; linarith only [hm0,hz,hz'])
    · intro j s t ds dt
      exact (hf.2.2 j s t ds dt).trans (mul_le_mul_of_nonneg_right
        (by unfold B; linarith only [hm0,hz']) (abs_nonneg _))
  have gs : OscilaHoja (imagen P v) B (fun _ => ∅) (modHoja B) := by
    apply oscilacionRaiz hb (accionL2 hp v).1
    · intro x
      exact (cotaPuntual hp hm v x).trans (by unfold B; linarith only [hm0,hz,hz'])
    · intro j s t ds dt
      apply (variacionImagen hp hm v j s t ds dt).trans
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (by unfold B; linarith only [hm0,hz]) (abs_nonneg _)
  obtain ⟨N,hN⟩ := errorPequeno B ε he
  refine ⟨N,?_⟩
  intro n hnn hn
  let h := 1/(n:ℝ)
  let E := errHoja B h
  have hE : 0 ≤ E := errHojaPos hb' (by unfold h; positivity)
  have hgoal : (2 + 6*B)*E ≤ ε := hN n hnn
  have hmasa : |masaM hn f - (∫ x, f x * f x ∂tab)| ≤ E := by
    unfold masaM
    simp only [pow_two]
    exact oscilacionProducto fs fs (integralClase hv hv).1 n hn
  refine ⟨hmasa.trans (by linarith only [hgoal,hE,mul_nonneg hb' hE]),?_⟩
  let m (i : Etiqueta n hn) := h * (∑ j : Etiqueta n hn,
    Hfis P (lineaFis j) (lineaFis i) * f (lineaFis j))
  let t (i : Etiqueta n hn) := imagen P v (lineaFis i)
  have dato (x : Linea) : imagen P v x = ∫ y, Hfis P y x * f y ∂tab :=
    (parL2 hp x f v hv).2
  have hmalla (i : Etiqueta n hn) : |m i - t i| ≤ E := by
    unfold t
    rw [dato]
    exact oscilacionProducto (oscilacionNucleo hp hm hM (lineaFis i))
      fs (parL2 hp _ f v hv).1 n hn
  let Y := h * (∑ i : Etiqueta n hn, t i * f (lineaFis i))
  have hi : |dobleM hn P f - Y| ≤ 6*B*E := errorInterior hE hb' hmalla fs.2.1
  have ho : |Y - (∫ x, imagen P v x * f x ∂tab)| ≤ E :=
    oscilacionProducto gs fs (integralClase (accionL2 hp v) hv).1 n hn
  unfold forma
  have hEq : (∫ x, (∫ y, Hfis P y x * f y ∂tab) * f x ∂tab) =
      ∫ x, imagen P v x * f x ∂tab := by simp_rw [← dato]
  rw [hEq, abs_le]
  rw [abs_le] at hmasa hi ho
  constructor <;> linarith only [hmasa.1,hmasa.2,hi.1,hi.2,ho.1,ho.2,hgoal]

end
end ReinasEnergia
