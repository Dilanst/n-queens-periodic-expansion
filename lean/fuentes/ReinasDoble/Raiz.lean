import ReinasDoble.Reduccion
import ReinasDoble.InversaMalla
import ReinasDoble.Acotada

namespace ReinasDoble.Reduccion
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasDoble.Inversa
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700


theorem cuboAcotado {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, |cuboSegundoV (muestraJ N.J n)| ≤ C := by
  obtain ⟨A,ha,h⟩ := precioMuestra hN
  have hh := Cubo.amplifica (X:=muestraJ N.J) (Y:=muestraJ N.J) ha (le_refl (0:ℝ))
    (by
      filter_upwards [h] with n hx
      refine ⟨hx,fun i j => ?_⟩
      simp)
  obtain ⟨C,hc,hC⟩ := (Cubo.mediaCelda hh).mas (Cubo.corriente hh)
  refine ⟨C,hc,?_⟩
  filter_upwards [hC] with n hn
  exact (hn ()).1

theorem segundaDiv :
    Tendsto (fun n : ℕ => segundaBase n / n) atTop (𝓝 0) := by
  obtain ⟨C,_,h⟩ := cuboAcotado simplifica.choose_spec.choose_spec.1
  have h0 : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine squeeze_zero_norm' ?_ h0
  filter_upwards [h] with n hn
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  exact div_le_div_of_nonneg_right hn (Nat.cast_nonneg _)

def media (n : ℕ) := mediaBase perfilIntegradoC nucleoIntegradoC.J n

/-- El límite débil sólo se pide de la cuadratura exterior del núcleo sin la corrección
de la inversa. El término lineal sigue presente a la escala del segundo coeficiente. -/
theorem suprime :
    Tendsto (fun n : ℕ => limpia n / n - media n) atTop (𝓝 0) := by
  have h := (variacionDiv fisicoIntegradoC).add segundaDiv
  rw [add_zero] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hp : (n:ℝ) ≠ 0 := by positivity
  unfold limpia media
  field_simp <;> ring

theorem empareja (a b : ℝ) :
    Tendsto (fun n : ℕ => limpia n - n*a) atTop (𝓝 b) ↔
      Tendsto media atTop (𝓝 a) ∧ Tendsto doble atTop (𝓝 b) := by
  have h : Tendsto (fun n : ℕ => limpia n / n) atTop (𝓝 a) ↔
      Tendsto media atTop (𝓝 a) := mismaMeta suprime
  have d : doble = (fun n : ℕ => 2*limpia n - limpia (2*n)) := funext identidad
  rw [d]
  constructor
  · intro t
    have q := t.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
    have v : Tendsto (fun n : ℕ => limpia n / n) atTop (𝓝 a) := by
      have t₁ := q.add_const a
      rw [zero_add] at t₁
      apply t₁.congr'
      filter_upwards [eventually_ge_atTop 1] with n hn
      have hp : (n:ℝ) ≠ 0 := by positivity
      field_simp <;> ring
    exact ⟨h.mp v, (Doble.duplicacionIff b v).mp t⟩
  · rintro ⟨ht,hd⟩
    exact (Doble.duplicacionIff b (h.mpr ht)).mpr hd

/-- Caracterización para coeficientes determinados. No se pide el primer orden
de log Q como hipótesis adicional. -/
theorem coeficientes (hf : FilaCuarta 3) (hl : LlegaTres 2) (a b : ℝ) :
    ConcluyeDos predictorFis (a+corrUno) (b+corrDos) ↔
      Tendsto media atTop (𝓝 a) ∧ Tendsto doble atTop (𝓝 b) := by
  rw [← empareja]
  have eq := (enlaceReal hf hl).add resto
  rw [add_zero] at eq
  constructor
  · intro y
    have t := y.2.sub eq
    rw [add_sub_cancel_right] at t
    apply t.congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (n:ℝ) ≠ 0 := by positivity
    unfold fis
    field_simp <;> ring
  · intro y
    refine ⟨(traslado hf hl).1,?_⟩
    apply (y.add eq).congr'
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hp : (n:ℝ) ≠ 0 := by positivity
    unfold fis
    field_simp <;> ring

/-- Las dos metas de malla no llevan enteros de soluciones ni la expansión del
artículo 5 en sus entradas. Se conservan los dos pasos de transporte físico. -/
theorem criterio (hf : FilaCuarta 3) (hl : LlegaTres 2) :
    ObjetivoFinal ↔ (∃ a : ℝ, Tendsto media atTop (𝓝 a)) ∧
      (∃ b : ℝ, Tendsto doble atTop (𝓝 b)) := by
  rw [sinCanonico hf hl]
  constructor
  · rintro ⟨b,h⟩
    obtain ⟨a,t⟩ := (Empalme.defectoIff limpia b).mp h
    obtain ⟨s,d⟩ := (empareja a b).mp t
    exact ⟨⟨a,s⟩,⟨b,d⟩⟩
  · rintro ⟨⟨a,s⟩,⟨b,d⟩⟩
    exact ⟨b,(Empalme.defectoIff limpia b).mpr ⟨a,(empareja a b).mpr ⟨s,d⟩⟩⟩

end
end ReinasDoble.Reduccion
