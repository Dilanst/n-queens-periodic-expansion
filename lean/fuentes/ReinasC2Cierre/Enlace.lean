import ReinasC2Cierre.Mascaras
import ReinasC2Cierre.Inserciones
import ReinasC2Cierre.Primera

namespace ReinasC2Cierre.Mascaras
open Finset Metric ReinasFisica ReinasNexos ReinasEmpareja
open ReinasEstabilidad (OrdenFila Posicion)
open ReinasTrayecto (numerados Corto tramoD vivas atomos celda cuatroIgual)
open ReinasEnergia (idD idA)
open ReinasMascara (cuatro cardCuatro)
open ReinasC2Filas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

open ReinasInserta ReinasExtraccion
/-- Potencial del artículo 6, evaluado sólo en los ceros del margen físico. -/
def Potencial {n : ℕ} {lam : ℝ} (C σ α : ℝ) (a : ReinasFibras.Hoja.Escala lam)
    (d J p : ℕ) (η : ℝ) (π : OrdenFila n) (t : ℕ) (q : Posicion n) (V : ℝ) : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ 4 + 24*W ≤ caja (ReinasFibras.Hoja.comun a J) ∧
    ∀ (R G : Fin (n-t) → Fin n), numerados π t q R G →
      ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v →
      let c := ReinasEmpareja.Llegada.origen u v M
      let F := fisico R G (Precios.mascara π t q R G) M
      let r := 32*K C σ*(α*C)
      ∃ Q : (Fin (n-t) → ℂ) × Estado n (n-t) → ℂ,
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ < r → F (y,x) = 0 →
        AnalyticAt ℂ Q (y,x)) ∧
      (∀ (Y : Finset (Fin (n-t))) (b : ℂ), ‖b‖ = 4 → ∀ x, ‖x‖ < r →
        F (rayo Y b,x) = 0 → ‖Q (rayo Y b,x)‖ ≤ W*((n-t:ℕ):ℝ)^2) ∧
      (∀ x, ‖x‖ < r → F (bandera univ,x) = 0 → V = c + (Q (bandera univ,x)).re) ∧
      (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
        ∀ x, ‖x‖ < r → F (bandera Y,x) = 0 →
        ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
        masaActiva U w L = ReinasEmpareja.Campo.masa (Precios.mascara π t q R G)
          (Precios.original R G) Y ∧
        T L = c + (Q (bandera Y,x)).re ∧
        ReinasRamas.Llegada.Ramas a d n J p U w T L Y.card)

end
end ReinasC2Cierre.Mascaras

namespace ReinasC2Cierre
open ReinasC2Radios.Cubo
open ReinasUnion
open ReinasSaldo ReinasContraccion ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Activacion Ramas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000



/-- El mismo orden de los cuantificadores de Caras, con el radio del disco
de transferencia. Al restringir la carga no se modifica el corte elegido. -/
def Llegada : Prop :=

  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧ R^2 ≤ 4/3 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Mascaras.Potencial C σ α a d J p η π (parada b n) z (P J m b ρ π (parada b n) z)

theorem caras (h : Llegada) : ReinasC2Radios.Caras.Pendiente := by
  intro C σ hC hσ
  obtain ⟨α₀,h₀,hα₀⟩ := h C σ hC hσ
  refine ⟨min α₀ (Mascaras.umbral C σ),lt_min h₀ (Mascaras.escala hC hσ).2,?_⟩
  intro α hα ht b hb hbb
  obtain ⟨p,lam,η,R,hl,hη,he,hr,hr',hs,hj⟩ :=
    hα₀ α hα (le_min_iff.mp ht).1 b hb hbb
  refine ⟨p,lam,η,R,hl,hη,he,hr,hr',?_⟩
  intro J hJ
  obtain ⟨r,hrr,hρ⟩ := hj J hJ
  refine ⟨r,hrr,?_⟩
  intro ρ hp hpr ha
  obtain ⟨m₀,hm⟩ := hρ ρ hp hpr ha
  refine ⟨m₀,?_⟩
  intro m hmn
  obtain ⟨a,d,hac,had,hf⟩ := hm m hmn
  refine ⟨a,d,hac,had,?_⟩
  filter_upwards [hf] with n hn
  intro hpos π z hz hd hc
  obtain ⟨W,hW,hw,heq⟩ := hn hpos π z hz hd hc
  exact Mascaras.datos a π z hpos hC hσ hα (le_min_iff.mp ht).2 hc hs hW hw heq

open Topology ReinasC2Articulo ReinasPuente ReinasPaso ReinasAnaliticas ReinasMomentos

theorem alCorte (hi : Inserciones.condicion) (ha : Llegada) : Corte.Entradas := by
  exact ReinasC2Articulo.Datos.restringe (ReinasC2Articulo.Datos.exterior
    (ReinasC2Filas.condicionIff.mp (Inserciones.condicionIff.mpr hi)))
    (ReinasC2Articulo.Datos.sitios (caras ha))

theorem existencia (hi : Inserciones.condicion) (ha : Llegada)
    (hc : Tendsto ReinasFibras.Malla.contacto atTop (𝓝 0)) :
    ∃ τ₂ τ₃ : ℝ, Segundo.B τ₂ τ₃ ∧
      ConcluyeDos predictorCanonico (Primera.valorUno+τ₂) (Trazas.valorDos+τ₃) :=
  segundoCoeficiente (alCorte hi ha) ReinasC2Filas.sinMarca (Primera.criterio.mpr hc)

theorem cociente (hi : Inserciones.condicion) (ha : Llegada)
    (hc : Tendsto ReinasFibras.Malla.contacto atTop (𝓝 0))
    {c : ℝ} (h5 : Tendsto (fun n : ℕ => (n:ℝ)*residuoLog Q predictorCanonico n) atTop (𝓝 c)) :
    ∃ τ₂ τ₃ : ℝ, Segundo.B τ₂ τ₃ ∧ Primera.valorUno+τ₂ = c ∧
      ConcluyeDos predictorCanonico c (Trazas.valorDos+τ₃) ∧
      Tendsto (fun n : ℕ => (n:ℝ)^2 *
        (Q n / Real.exp (predictorCanonico n) - 1 - c/n)) atTop
          (𝓝 ((Trazas.valorDos+τ₃) + c^2/2)) :=
  ReinasC2Articulo.corolario (alCorte hi ha) ReinasC2Filas.sinMarca (Primera.criterio.mpr hc) h5

end
end ReinasC2Cierre
