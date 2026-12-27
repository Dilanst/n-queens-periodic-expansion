import ReinasRealiza.Cuentas
import ReinasRealiza.Sitios

namespace ReinasRealiza

open ReinasTasas

/-- Ensamble por grados de filas, con el mismo exponente de transferencia. -/
theorem porGrados (h : ReinasEnlace.Fila.Resto) (k : Empalme.Requisito) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasFisica.Cierre.transferencia (Cuentas.reduccion.mpr h) (Empalme.transferencia k)

/-- Ensamble por casillas. El término adicional sólo afecta a una franja
logarítmica de la activación. -/
theorem tasas (h : ReinasEnlace.Fila.Resto) (k : Puente.Condicion) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  porGrados h (Puente.suficiente k)

theorem porCaras (h : ReinasEnlace.Fila.Resto) (k : ReinasEnlace.Corte.DosCotas) :
    FilaCuarta 3 ∧ LlegaTres 2 :=
  ReinasEnlace.tasas Cuentas.pruebas h k

end ReinasRealiza


namespace ReinasRealiza.Sitios
open Finset ReinasInserta
noncomputable section
variable {s : ℕ} {κ : Type} (r : κ → Fin s) (d : ℕ)

/-- Peso de la misma álgebra de uniones que la activación del artículo 6. -/
def mixto (U : Finset κ) : ℝ := 2^U.card + extras r d U

theorem domina (U : Finset κ) : (2:ℝ)^U.card ≤ mixto r d U :=
  le_add_of_nonneg_right (extrasPos r d U)

theorem normada (A : Finset κ) (g : Finset κ → ℝ) :
    baseDos A g + suplemento A r g d =
    ∑ U ∈ A.powerset, mixto r d U * |diferenciaActiva g U| := by
  rw [baseDos,suplemento,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => (add_mul _ _ _).symm

theorem formula (U : Finset κ) :
    mixto r d U = if (U.image r).card ≤ d ∧ U.card < 2*(U.image r).card
      then (4:ℝ)^(U.image r).card else 2^U.card := by
  unfold mixto extras
  split <;> ring

theorem vacio : mixto r d ∅ = 1 := by simp [formula]

theorem mayorante (U : Finset κ) : mixto r d U ≤ (4:ℝ)^U.card := by
  rw [formula]
  split
  · exact pow_le_pow_right₀ (by norm_num) card_image_le
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) _

/-- La norma seguida en el empalme es submultiplicativa incluso
si la unión abandona la franja corta. -/
theorem submul [DecidableEq κ] (U V : Finset κ) :
    mixto r d (U ∪ V) ≤ mixto r d U * mixto r d V := by
  rw [formula]
  split
  · rename_i h
    rw [image_union] at h
    have hu : (U.image r).card ≤ d := (card_le_card
      (show U.image r ⊆ U.image r ∪ V.image r from subset_union_left)).trans h.1
    have hv : (V.image r).card ≤ d := (card_le_card
      (show V.image r ⊆ U.image r ∪ V.image r from subset_union_right)).trans h.1
    rw [image_union]
    refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 4) (card_union_le _ _)) ?_
    rw [pow_add]
    exact mul_le_mul (bajo r d U hu) (bajo r d V hv) (by positivity)
      ((by positivity : (0:ℝ) ≤ 2^U.card).trans (domina r d U))
  refine le_trans (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (card_union_le _ _)) ?_
  rw [pow_add]
  exact mul_le_mul (domina r d U) (domina r d V) (by positivity)
    ((by positivity : (0:ℝ) ≤ 2^U.card).trans (domina r d U))

end
end ReinasRealiza.Sitios
