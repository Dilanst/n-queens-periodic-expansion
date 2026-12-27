import ReinasContraccion.Uno
import ReinasContraccion.Dos
import ReinasContraccion.Junta

import ReinasContraccion.Corte

namespace ReinasContraccion.Fisicas
open ReinasFisica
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

variable {lam : ℝ} {n t d p J s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {η ρ V B C K α : ℝ}


open ReinasEmpareja.Local (Sitio Cotas)

def Caras (C σ ζ : ℝ) (a : ReinasFibras.Hoja.Escala lam) (d J p : ℕ) (η ρ : ℝ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let c := ReinasEmpareja.Llegada.origen u v M
    ∃ q : Finset (Fin (n-t)) → ℝ,
    Corte.simple q (η*((n-t:ℕ):ℝ)) ∧
    V = c + Filas.cuenta q univ ∧ ρ^2 ≤ 4/3 ∧
    ζ*((n-t:ℕ):ℝ)/4+1 + 24*Filas.precio q ≤ caja (comun a J)*(n:ℝ)^2 ∧
    (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Campo.masa A D Y ∧ T L = c + Filas.cuenta q Y ∧
      Ramas a d n J p U w T L Y.card)

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∀ t : ℝ, 0 < t → ∃ ζ α₀ : ℝ,
    0 < ζ ∧ ζ ≤ t ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Caras C σ ζ a d J p η R π (parada b n) z (P J m b ρ π (parada b n) z)


theorem caras {ζ : ℝ} {a : ReinasFibras.Hoja.Escala lam} :
    ReinasTransferencias.Llegada.Caras C σ ζ a d J p η ρ π t z V ↔
    Caras C σ ζ a d J p η ρ π t z V := by
  constructor
  · intro H R G hRG M u v he
    obtain ⟨W,hV,hr,hc,hY⟩ := H R G hRG M u v he
    let A := Precios.mascara π t z R G
    let g := Filas.colapsa A W
    have hp : Filas.cuenta g = ReinasTransferencias.Llegada.pago A W := Filas.pagos W
    obtain ⟨q,hq,hqY,ht,hm⟩ := Corte.minimo g (η*((n-t:ℕ):ℝ))
    have hqW : Filas.precio q ≤ ReinasTransferencias.Activa.precio A W :=
      (hm g (fun _ _ => rfl) rfl).trans (Filas.cota W)
    refine ⟨q,hq,?_,hr,?_,?_⟩
    · rw [ht,hp]; exact hV
    · exact le_trans (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left hqW (by norm_num : (0:ℝ) ≤ 24))) hc
    · intro Y hy
      rw [hqY Y hy,hp]
      exact hY Y hy
  · intro H R G hRG M u v he
    obtain ⟨q,_,hV,hr,hc,hY⟩ := H R G hRG M u v he
    obtain ⟨e,he',hp⟩ := Filas.punto he
    refine ⟨Filas.levanta e q,?_,hr,?_,?_⟩
    · rw [Filas.pagolev q he' hp]; exact hV
    · rw [Filas.preciolev q he' hp]; exact hc
    · rw [Filas.pagolev q he' hp]; exact hY

theorem resta : ReinasTransferencias.Llegada.Pendiente ↔ Pendiente := by
  simp only [ReinasTransferencias.Llegada.Pendiente,Pendiente,caras]

end
end ReinasContraccion.Fisicas

/-! Segundo coeficiente. Los contactos de dos átomos y la identidad de las
contracciones de la llegada quedan separados de las hipótesis físicas. -/
namespace ReinasContraccion.Fila
open ReinasEmpareja ReinasNexos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
open ReinasRamas
open Balance (motor pares)
open ReinasFirmada.Cierre ReinasMetas
open ReinasRetorno.Cierre (precio ordinario)
open ReinasFisica ReinasFisica.Cierre
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 2500
variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

theorem precioNulo : Marcada.importe 1 + Marcada.importe 2 = 0 := by
  rw [Uno.importe,Dos.importe,neg_add_cancel]

theorem marcada : ReinasTransferencias.Fila.marcada Y :=
  Marcada.concluye Y precioNulo

theorem contacto (hn : 2 ≤ ordenInsercion J n) : contactosDos Y :=
  (ReinasTransferencias.Fila.criterio Y hn).mpr (marcada Y)

def queda :=
  let M := motor Y
  let β := pares Y
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → LocalU M (fondoW β) a g) ∧
  (1 ≤ G → ∀ a < N, 2 ≤ a →
    LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 = blancoMarca (transformada β) (a+1)) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW β) (marcaWick β) a g)



theorem ramaExacta : correspondencia Y ↔ queda Y := by
  dsimp only [correspondencia,queda]
  constructor
  · rintro ⟨h₁,_,h₃,h₄⟩
    exact ⟨h₁,h₃,h₄⟩
  · rintro ⟨h₁,h₃,h₄⟩
    exact ⟨h₁,fun _ hn => contacto Y hn,h₃,h₄⟩

def Resto : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      queda Z.padre ∧ ∀ d, ∀ hd : d ∈ opciones n L j, queda (Z.hija d hd)


theorem transferencia : ReinasFisica.Cierre.B5 ↔ Resto := by
  simp only [ReinasFisica.Cierre.B5,Resto,ramaExacta]

end
end ReinasContraccion.Fila


namespace ReinasContraccion
open ReinasNexos ReinasRamas ReinasMetas ReinasFirmada.Cierre
open ReinasFila.Fisico ReinasPaso ReinasTasas

theorem llegada (ha : Fisicas.Pendiente) : ReinasFisica.Hoja.B6 :=
  ReinasTransferencias.Llegada.transferencia Junta.algebraica (Fisicas.resta.mpr ha)

theorem tasas (h5 : Fila.Resto) (ha : Fisicas.Pendiente) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasFisica.Cierre.transferencia (Fila.transferencia.mpr h5) (llegada ha)

theorem objetivo (h5 : Fila.Resto) (ha : Fisicas.Pendiente) :
    ObjetivoFinal ↔ ReinasFibras.Cierre.Interior :=
  ReinasFisica.Cierre.objetivo (Fila.transferencia.mpr h5) (llegada ha)

end ReinasContraccion

