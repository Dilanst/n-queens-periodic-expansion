import ReinasC2Articulo.Centrada
import ReinasC2Articulo.Datos
import ReinasC2Articulo.Fondo
import ReinasTasas.MallaFilas

namespace ReinasC2Articulo
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasInserta
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000


/-- Las filas del apéndice de la comparación, sobre la malla física en el origen. -/
def Comparacion (d₀ d₁ : ℝ) : Prop :=
  Plano estaticaUno d₀ ∧ Tendsto estaticaDos atTop (𝓝 d₁)

/-- Las identidades de la malla preservan los dos coeficientes individualmente. -/
theorem coeficientes {d₀ d₁ : ℝ} (h : Comparacion d₀ d₁) : Segundo.C1 d₀ d₁ := by
  have e₁ : estacionarios Efis Lfis bfis 1 =ᶠ[atTop] estaticaUno := by
    filter_upwards [dosFilas,filasFijas] with n ha hb using ha.1.trans hb.1
  have e₂ : estacionarios Efis Lfis bfis 2 =ᶠ[atTop] estaticaDos := by
    filter_upwards [dosFilas,filasFijas] with n ha hb using ha.2.trans hb.2
  exact ⟨cambiaPlano e₁.symm h.1,h.2.congr' e₂.symm⟩

/-- (T) y el lema del fondo implican la descomposición de enlace.tex
con los dos sumandos originales y el predictor canónico. -/
theorem enlace (ht : Corte.T) (hu : Fondo.SinMarca) :
    TransferidaDos predictorCanonico (juntaFis Λlazos) := by
  obtain ⟨hf₁,hf₂⟩ := Segundo.fondoIff.mp (Fondo.equivalencia.mpr hu)
  obtain ⟨hQ,C,N,hC,he⟩ := Segundo.descomposicion ht
  obtain ⟨M,hM⟩ := eventually_atTop.mp ReinasMetas.identidadCanonica
  refine ⟨hQ,C,max M N,hC,?_⟩
  intro n hn hp
  have hr := he n (le_of_max_le_right hn) hp
  have eq : parcial filaN 2 n = parcial (juntaFis Λlazos) 2 n := by
    refine Finset.sum_congr rfl ?_
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [(normalizacion (i+1) n (by omega) hp).2]
    have hf : torresB (i+1) 1 = coefStirling (i+1) := by
      interval_cases i
      · exact hf₁
      · exact hf₂
    rw [ReinasPuente.salto, hf, sub_self, add_zero]
  simpa only [residuoLog, eq, hM n (le_of_max_le_left hn)] using hr

/-- (E) para todos los enteros grandes. Preserva d₀ y d₁ de la comparación.
La convergencia B de las dos sumas físicas no es un parámetro. -/
theorem segundoCoeficiente {d₀ d₁ : ℝ}
    (h : Corte.Entradas) (hu : Fondo.SinMarca) (hc : Comparacion d₀ d₁) :
    ∃ τ₂ τ₃ : ℝ, Segundo.B τ₂ τ₃ ∧
      ConcluyeDos predictorCanonico (d₀+τ₂) (d₁+τ₃) := by
  obtain ⟨a,b,hab⟩ := Segundo.mallaFisica
  obtain ⟨hp,hl⟩ := Segundo.expansion (Corte.transferencia h) (Fondo.equivalencia.mpr hu)
    (coeficientes hc) hab
  refine ⟨a,b,hab,hp,hl.congr' ?_⟩
  filter_upwards [ReinasMetas.identidadCanonica] with n hn
  simp only [residuoLog, hn]

/-- (E′) identifica el primer término usando el enunciado del artículo 5. -/
theorem corolario {d₀ d₁ c : ℝ}
    (h : Corte.Entradas) (hu : Fondo.SinMarca) (hc : Comparacion d₀ d₁)
    (h5 : Tendsto (fun n : ℕ => (n:ℝ)*residuoLog Q predictorCanonico n) atTop (𝓝 c)) :
    ∃ τ₂ τ₃ : ℝ, Segundo.B τ₂ τ₃ ∧ d₀+τ₂ = c ∧
      ConcluyeDos predictorCanonico c (d₁+τ₃) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2 *
        (Q n / Real.exp (predictorCanonico n) - 1 - c/n)) atTop (𝓝 ((d₁+τ₃) + c^2/2)) := by
  obtain ⟨a,b,hab,hx⟩ := segundoCoeficiente h hu hc
  obtain ⟨e,_,r⟩ := Segundo.identificacion (Corte.transferencia h) (Fondo.equivalencia.mpr hu)
    (coeficientes hc) hab h5
  exact ⟨a,b,hab,e,e ▸ hx,r⟩

/-- Conexión de la biblioteca de filas con la meta histórica de segundo orden. -/
theorem porFilas (hi : Insercion.condicion) (ha : ReinasC2Radios.Caras.Pendiente)
    (hu : Fondo.SinMarca) (hc : MallaFija) : ObjetivoFinal :=
  Segundo.existencia (Datos.alCorte hi ha) (Fondo.equivalencia.mpr hu) (mallaFijaIff.mpr hc)

end
end ReinasC2Articulo
