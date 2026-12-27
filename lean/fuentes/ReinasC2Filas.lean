import ReinasC2Filas.Momentos
import ReinasC2Filas.Vacio
import ReinasC2Filas.Redes
import ReinasC2Filas.Hojas
import ReinasC2Filas.Perfil

namespace ReinasC2Filas
open ReinasC2Articulo
open Finset ReinasMarca ReinasComponentes ReinasC2Respuesta
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 3200

/-- El vacío se lee en el logaritmo, no en la exponencial. -/
theorem sinMarca : ReinasC2Articulo.Fondo.SinMarca := by
  constructor
  · rw [Vacio.vacioUno,Momentos.sumaUno]
  · rw [Vacio.vacioDos,Momentos.sumaDos,Momentos.sumaUno]
    norm_num

theorem fondo : ReinasPuente.FondoDos :=
  ReinasC2Articulo.Fondo.equivalencia.mpr sinMarca

section Ramas

open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior ReinasFibras.Insercion
open ReinasC2Catalogo ReinasC2Conjunto
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasRecorte ReinasCorrespondencia ReinasInserta ReinasExtraccion ReinasOperador
open ReinasFibras.Tubo

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

/-- La primera inserción sólo requiere dos productos por perfil.
El recorte de las demás se conserva con sus dos signos. -/
def rama : Prop :=
    (1 < ordenInsercion J n → Redes.primera Y (gradoAux (ordenInsercion J n) J)) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → Triangulo.resto Y (Pares.ordinaria Y) Fuente.normal
         (Red.podadoU Y a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, 2 ≤ a → ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → Triangulo.resto Y (Pares.marcada Y) Compresion.marcaNormal
         (Red.podadoV Y a g) a g = 0)

def condicion : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, ReinasFirmada.TieneTubo Z A →
      rama Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, rama (Z.hija d hd)

theorem condicionIff : condicion ↔ ReinasC2Articulo.Insercion.condicion := by
  simp only [condicion, ReinasC2Articulo.Insercion.condicion, rama,
    ReinasC2Articulo.Insercion.rama, Redes.primeraIff]

end Ramas

open ReinasTasas
open Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasInserta

/-- Enlace con la normalización de Stirling ya descargada. -/
theorem enlace (ht : Corte.T) :
    TransferidaDos predictorCanonico (juntaFis Λlazos) :=
  ReinasC2Articulo.enlace ht sinMarca

/-- C1 a las tasas requeridas equivale a las dos afirmaciones sobre
el determinante. En particular no queda una hipótesis local implícita. -/
theorem comparacionIff :
    (∃ d₀ d₁ : ℝ, ReinasC2Articulo.Comparacion d₀ d₁) ↔
    ∃ s t : ℝ, Plano (fun n => (normalUno n).trace/2) s ∧
      Tendsto Perfil.trazaDos atTop (𝓝 t) := by
  obtain ⟨a,b,h₁,h₂,h⟩ := Perfil.desdeTrazas
  constructor
  · rintro ⟨u,v,hu,hv⟩
    refine ⟨u-a,v-b,(ReinasCoste.fc_plano_iff _ _).mpr ?_,?_⟩
    · have ht := ((ReinasCoste.fc_plano_iff _ _).mp hu).sub
        ((ReinasCoste.fc_plano_iff _ _).mp h₁)
      rw [sub_zero] at ht
      apply ht.congr'
      filter_upwards [Perfil.separaUno] with n hn
      rw [hn]
      ring
    · apply (hv.sub h₂).congr'
      filter_upwards [detFisPos] with n hd
      have he : estaticaDos n = Perfil.localDos n + Perfil.trazaDos n := (filasNormales hd).2
      rw [he,add_sub_cancel_left]
  · rintro ⟨s,t,hs,ht⟩
    exact ⟨a+s,b+t,h hs ht⟩

/-- Las dos constantes locales se eligen antes de la transferencia
y de las trazas. Las tasas son las del artículo 6. -/
theorem existencia :
    ∃ a b : ℝ, Plano Perfil.localUno a ∧ Tendsto Perfil.localDos atTop (𝓝 b) ∧
    ∀ {s t : ℝ}, Corte.Entradas →
      Plano (fun n => (normalUno n).trace/2) s → Tendsto Perfil.trazaDos atTop (𝓝 t) →
      ∃ τ₂ τ₃ : ℝ, Segundo.B τ₂ τ₃ ∧
        ConcluyeDos predictorCanonico ((a+s)+τ₂) ((b+t)+τ₃) := by
  obtain ⟨a,b,ha,hb,h⟩ := Perfil.desdeTrazas
  exact ⟨a,b,ha,hb,fun he hs ht =>
    ReinasC2Articulo.segundoCoeficiente he sinMarca (h hs ht)⟩

/-- Filas pendientes de E′ en la biblioteca de máscaras. -/
theorem cociente (hi : condicion) (ha : ReinasC2Radios.Caras.Pendiente)
    {s t c : ℝ} (hs : Plano (fun n => (normalUno n).trace/2) s)
    (ht : Tendsto Perfil.trazaDos atTop (𝓝 t))
    (h5 : Tendsto (fun n : ℕ => (n:ℝ)*residuoLog Q predictorCanonico n) atTop (𝓝 c)) :
    ∃ a b τ₂ τ₃ : ℝ, Plano Perfil.localUno a ∧ Tendsto Perfil.localDos atTop (𝓝 b) ∧
      Segundo.B τ₂ τ₃ ∧ (a+s)+τ₂ = c ∧
      ConcluyeDos predictorCanonico c ((b+t)+τ₃) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2 *
        (Q n / Real.exp (predictorCanonico n) - 1 - c/n)) atTop (𝓝 (((b+t)+τ₃) + c^2/2)) := by
  obtain ⟨a,b,ha',hb,h⟩ := Perfil.desdeTrazas
  have he := Datos.restringe (Datos.exterior (condicionIff.mp hi)) (Datos.sitios ha)
  obtain ⟨u,v,huv⟩ := ReinasC2Articulo.corolario he sinMarca (h hs ht) h5
  exact ⟨a,b,u,v,ha',hb,huv⟩

end
end ReinasC2Filas
