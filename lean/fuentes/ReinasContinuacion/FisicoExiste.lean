import ReinasContinuacion.B3Meta
import ReinasContinuacion.FisicoPuntos
import ReinasTrayecto.Ejes
import ReinasMascara.Final
import ReinasDiscrepancia.Cierre

/-!
# Existencia de los puntos desde B3 y punto elegido

* P2.1. `betheExiste : LeyBetheExiste`. Sin punto de Bethe, el elegido es el relleno nulo, las masas de
  Bethe son nulas y la ecuación `eq` en la fila activa (`activa`) daría 0 = 1.
* P2.2. `poissonDesdePerfil : LeyPoissonDesdePerfil`. `padreReal` pasa de `Perfil` a `Padre` y
  `epsilonUniforme`, con r = |L| ≤ 6n (`seis`), da una acción equilibrada. Sus pesos exponenciales son
  el punto de escala 0, con `rango` y `estacion` triviales.
* P2.3. `puntosDesdeReconstruccion : LeyPuntosDesdeReconstruccion`. Mismo orden de cuantificadores que
  B3. N es el máximo de los umbrales de B3, de P2.2 (con las constantes M, ι y γ de B3) y de `corte`,
  que da además t < n y b·n ≤ n − t.
* E2. `elegidoConstruido : LeyElegidoConstruido`, por U2 (`puntoElegido`) y U1 (`puntoUnico`).

Las cuatro son incondicionales: no usan leyes de otras partes.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section

/-! ## E2. El punto elegido es el construido -/

/-- E2. Por U2 el elegido es un punto de Bethe, y por U1 coincide con q. -/
theorem elegidoConstruido : LeyElegidoConstruido := by
  intro n L q hq
  unfold masaBethe
  rw [puntoUnico (puntoElegido ⟨q, hq⟩) hq]

/-! ## P2.1. Existencia del punto de Bethe -/

/-- Sin punto de Bethe, el elegido es el relleno nulo y las masas de Bethe son nulas. -/
theorem fx_masaNula {n : ℕ} {L : Finset ℕ} (h : ¬ ∃ q, EsPunto n L 1 q) (S : Finset ℕ) :
    masaBethe n L S = 0 := by
  unfold masaBethe pesoAtomos puntoEscala
  rw [dif_neg h]
  split_ifs <;> rfl

/-- P2.1. Con t < n la fila activa está viva, y su ecuación de equilibrio pide masa total 1: las
masas no pueden ser todas nulas, luego hay punto de Bethe. -/
theorem betheExiste : LeyBetheExiste := by
  intro n t m π z M ι γ ht _ h
  by_contra hno
  have h1 := h.eq _ (ReinasTrayecto.activa π ht z)
  rw [sum_congr rfl (fun S _ => fx_masaNula hno S), sum_const_zero] at h1
  exact zero_ne_one h1

/-! ## P2.2. Punto de Poisson desde un perfil de Bethe -/

/-- Pesos exponenciales equilibrados: son un punto de escala 0 (`rango` y `estacion` son triviales). -/
theorem fx_puntoCero {n : ℕ} {L : Finset ℕ} {w : Fin L.card → ℝ}
    (h : equilibrioEn (inc n L) univ (fun a => Real.exp (ReinasMascara.lectura (inc n L) w a)) univ) :
    EsPunto n L 0 (fun a => Real.exp (ReinasMascara.lectura (inc n L) w a)) := by
  refine ⟨fun a => Real.exp_pos _, h, fun a _ => by simp, ⟨w, fun a => ?_⟩⟩
  simp

/-- P2.2 (`eq:bethe-poisson-local`). `padreReal` da el padre de la máscara y `epsilonUniforme`, con el
umbral N de (C, b, c, γ), una acción equilibrada; su testigo da el punto de Poisson. -/
theorem poissonDesdePerfil : LeyPoissonDesdePerfil := by
  intro C b c γ hC hb hc hγ hγ1
  obtain ⟨ε, N, _, hN⟩ := ReinasMascara.epsilonUniforme hC hb hc hγ hγ1
  refine ⟨N, ?_⟩
  intro n hn hn0 t π z q ht hz hbn hP
  obtain ⟨_, _, hctrl⟩ := hN n hn hn0
  obtain ⟨_, ⟨w, hw, _⟩, _⟩ :=
    hctrl (ReinasTrayecto.seis π t z) (ReinasTrayecto.padreReal ht hz hbn hP)
  exact ⟨_, fx_puntoCero hw⟩

/-! ## P2.3. P2 desde B3 -/

/-- P2.3. B3 da `ReconstruyeTC`: de ahí el punto de Bethe (P2.1) y, por `reconstruyeTC`, `Perfil`, que
con b·n ≤ n − t (`corte`) da el punto de Poisson (P2.2). -/
theorem puntosDesdeReconstruccion : LeyPuntosDesdeReconstruccion := by
  intro hB b hb hb1
  obtain ⟨M, ι, γ, hM, hι, hγ, hγ1, h⟩ := hB
  obtain ⟨ρ₀, hρ₀, hρ⟩ := h b hb hb1
  refine ⟨ρ₀, hρ₀, fun ρ hρ0 hρρ => ?_⟩
  obtain ⟨m₀, hm₀⟩ := hρ ρ hρ0 hρρ
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨N₁, hN₁⟩ := hm₀ m hm
  obtain ⟨N₂, hN₂⟩ := poissonDesdePerfil hM hb hι hγ hγ1
  obtain ⟨N₃, hN₃⟩ := ReinasTrayecto.corte hb hb1
  refine ⟨max N₁ (max N₂ N₃), fun n hn hn0 π t ht z hz hd => ?_⟩
  have hR := hN₁ n (le_of_max_le_left hn) hn0 π t ht z hz hd
  obtain ⟨_, hlt, hbn⟩ := hN₃ n (le_trans (le_max_right _ _) (le_of_max_le_right hn)) hn0
  have htn : t < n := lt_of_le_of_lt ht hlt
  exact ⟨betheExiste htn hz hR,
    hN₂ n (le_trans (le_max_left _ _) (le_of_max_le_right hn)) hn0 htn.le hz (hbn t ht)
      (ReinasDiscrepancia.reconstruyeTC hR)⟩

end
end ReinasFila.Fisico
