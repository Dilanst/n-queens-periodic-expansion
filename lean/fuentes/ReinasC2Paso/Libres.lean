import ReinasCierreDos

/-! El precio local del resto se exige únicamente cuando la unión admite
una prescripción axial. Las demás familias pesan exactamente cero. -/
namespace ReinasC2Paso.Libres
open Finset ReinasCierreDos ReinasUnion ReinasExtraccion ReinasNexos ReinasRecorte
open ReinasUnion.Norma (precio)
open ReinasUnion.Actividad (choque)
open ReinasEmpareja.Bosque (piezas)
open ReinasEmpareja.Local (Sitio)
open ReinasNexos.Factores (unionDe)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000
set_option maxRecDepth 3400
variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
  (M : Fin s → Fin s → ℝ) (E : Finset (Sitio s) → Finset (Sitio s) → ℝ)
  (H : Finset (Finset (Sitio s)))

theorem nula (hh : H ∈ Centrado.familias (choque D) (piezas D A))
    (he : ¬ejesLibres (unionDe H)) (Y : Finset (Sitio s)) :
    (∏ U ∈ H, Fisica.actividad D M E U Y) = 0 := by
  have hv : ReinasEmpareja.Oblicuas.vale (choque D) H := by
    simp only [Centrado.familias,mem_filter] at hh
    exact hh.2
  have hm := mt (UnionFisica.ejes hv).mpr he
  push_neg at hm
  obtain ⟨U,hU,hu⟩ := hm
  apply prod_eq_zero hU
  simp [Fisica.actividad,UnionFisica.peso,hu]

abbrev Evaluacion (s : ℕ) := Finset (Finset (Sitio s)) → Finset (Sitio s) → ℝ

def prolonga (F P : Evaluacion s) : Evaluacion s := fun H =>
  if ejesLibres (unionDe H) then F H else P H

theorem invariancia (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (F P : Evaluacion s) :
    Media.promedio (choque D) (Fisica.actividad D M E) (piezas D A) (prolonga F P) =
      Media.promedio (choque D) (Fisica.actividad D M E) (piezas D A) F := by
  funext Y
  unfold Media.promedio
  congr 1
  refine sum_congr rfl fun J hj => ?_
  by_cases hu : ejesLibres (unionDe J)
  · rw [prolonga,if_pos hu]
  rw [nula M E J hj hu Y,zero_mul,zero_mul]

theorem precioResto (F P : Evaluacion s) (A : Finset (Sitio s)) (d : ℕ) (c : ℝ)
    (h : ejesLibres (unionDe H) → precio A Prod.fst d (fun Y => F H Y - P H Y) ≤ Real.exp c) :
    precio A Prod.fst d (fun Y => prolonga F P H Y - P H Y) ≤ Real.exp c := by
  by_cases he : ejesLibres (unionDe H)
  · simpa only [prolonga,if_pos he] using h he
  simp [prolonga,he,precio,ReinasInserta.diferenciaActiva, (Real.exp_pos c).le]

end
end ReinasC2Paso.Libres
