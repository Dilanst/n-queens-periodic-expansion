import ReinasRefina.Regular
import ReinasDoble
namespace ReinasRefina.Centros
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700

open MeasureTheory
variable {n : ℕ} {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}

theorem dominioMuestra (hn : 0<n) (j : Etiqueta n hn) :
    Dom (lineaFis j).1 (lineaFis j).2 :=
  domCelda j ((geometriaFisica n hn).nodo j)

theorem reglaHoja (hn : 0<n) {F : Linea → ℝ} {L B : ℝ} (x : Linea)
    (hL : 0 ≤ L) (hB : 0 ≤ B) (hi : Integrable F tab)
    (hp : PorDominio (bordesH x) (fun j t => F (j,t)) L)
    (hb : ∀ y, |F y| ≤ B) :
    |(1/(n:ℝ)) * (∑ j : Etiqueta n hn, F (lineaFis j)) - ∫ z, F z ∂tab| ≤
      (12*L+100*B)/n := by
  obtain ⟨hi',eq⟩ := integralTab F hi
  have hh : IntegracionHojas n (fun j t => F (j,t)) (∫ z, F z ∂tab) := by
    apply integracionReal n hn
    · intro j
      simpa only [finHoja] using hi' j
    · simpa only [finHoja] using eq
  have cc := celdasDominio n hn
    (fun j => (bordes x j).1.trans (show 2≤4 by decide)) hp (fun j t => hb (j,t)) hL hh
  exact (cuadraturaInv (by positivity) (tamFisico n hn) hL hB cc).trans_eq (by ring)

/-- Las dos partes del propagador se restan en la misma integral. La parte
con saltos se controla por su variación en masa, aun en las dos copias oblicuas. -/
theorem variacionRespuesta (hN : nucleoFisicoJ P N) {A : Linea → ℝ} {B : ℝ}
    (hb : 0 ≤ B) (ha : ∀ y, |A y| ≤ B) (hz : ∀ y, ¬Dom y.1 y.2 → A y = 0)
    (hi : ∀ x : Linea, Dom x.1 x.2 → Integrable (fun y => N.J x y * A y) tab) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ i s t, Dom i s → Dom i t →
      |(∫ y, N.J (i,t) y * A y ∂tab) - ∫ y, N.J (i,s) y * A y ∂tab| ≤ D*|t-s| := by
  obtain ⟨C,hc,hC⟩ := moduloRegular hN
  obtain ⟨hp,hH,hc',hq,hK⟩ := hN
  obtain ⟨M,hM⟩ := controlH hp
  have hm := hM.1
  letI : IsFiniteMeasure tab := ⟨by rw [masaTab.1]; norm_num⟩
  obtain ⟨_,_,_,fis⟩ := datosFisicos hp
  have salto := saltoIntegralCon saltoH tab fis.integrable hM masaTab.2
  refine ⟨(6*C+390*M)*B,by positivity,?_⟩
  intro i s t hs ht
  let V (y : Linea) := |N.H y (i,t) - N.H y (i,s)|
  have vi : Integrable V tab := by
    unfold V
    rw [hH]
    exact ((fis.integrable (i,t)).sub (fis.integrable (i,s))).abs
  have vs : (∫ y, V y ∂tab) ≤ 390*M*|t-s| := by
    unfold V
    rw [hH]
    exact salto i s t hs ht
  have ui : Integrable (fun y => C*|t-s| + V y) tab := (integrable_const _).add vi
  rw [← integral_sub (hi (i,t) ht) (hi (i,s) hs)]
  refine abs_integral_le_integral_abs.trans ((integral_mono_of_nonneg
    (Eventually.of_forall fun _ => abs_nonneg _) (ui.mul_const B) ?_).trans ?_)
  · refine Eventually.of_forall fun y => ?_
    change |N.J (i,t) y * A y - N.J (i,s) y * A y| ≤ (C*|t-s| + V y)*B
    rw [← sub_mul,abs_mul]
    have vp : 0 ≤ V y := abs_nonneg _
    by_cases hy : Dom y.1 y.2
    · refine mul_le_mul ?_ (ha y) (abs_nonneg _) (by positivity)
      have hj : |ReinasOperador.correccion N (i,t) y -
          ReinasOperador.correccion N (i,s) y| ≤ C*|t-s| := by
        simpa using hC i y.1 s t y.2 y.2 hs ht hy hy
      unfold ReinasOperador.correccion at hj
      have e := abs_sub (N.J (i,t) y + N.H (i,t) y - (N.J (i,s) y + N.H (i,s) y))
        (N.H (i,t) y - N.H (i,s) y)
      rw [show N.J (i,t) y + N.H (i,t) y - (N.J (i,s) y + N.H (i,s) y) -
          (N.H (i,t) y - N.H (i,s) y) = N.J (i,t) y - N.J (i,s) y by ring] at e
      apply e.trans
      apply add_le_add hj
      rw [N.simH (i,t) y,N.simH (i,s) y]
    · rw [hz y hy,abs_zero,mul_zero]
      positivity
  · rw [integral_mul_const,integral_add (integrable_const _) vi,integral_const,
        measureReal_def,masaTab.1]
    simp only [ENNReal.toReal_ofNat, smul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (add_le_add le_rfl vs) hb).trans_eq (by ring)

end
end ReinasRefina.Centros

