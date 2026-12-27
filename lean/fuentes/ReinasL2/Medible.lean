import ReinasL2.EnunciadosMedible
import ReinasGanancia.Suaviza

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia Set

/-- Se requieren valores medibles sólo en el intervalo de cada campo. -/
theorem extensionMedible : LeyExtensionMedible := by
  intro a b f hab hf
  obtain ⟨B,hB⟩ := hf
  obtain ⟨g,hg,he⟩ := ReinasGanancia.extension hab hB
  have hl : LipschitzWith ⟨B,hg.1⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq, Real.dist_eq]
    exact hg.2.2 y x
  exact ⟨g,hl.continuous.measurable,he⟩

theorem puntosMedibles : LeyPuntosMedibles := by
  have hojas : Measurable (fun q : Linea × Linea => (q.1.1,q.2.1)) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have coef (c : Fin 6 × Fin 6 → ℝ) :
      Measurable (fun q : Linea × Linea => c (q.1.1,q.2.1)) :=
    (measurable_of_finite c).comp hojas
  have m₁ : Measurable (fun q : Linea × Linea => q.1.2) := measurable_fst.snd
  have m₂ : Measurable (fun q : Linea × Linea => q.2.2) := measurable_snd.snd
  have md := coef (fun ij => detL ij.1 ij.2)
  constructor
  · exact ((coef (fun ij => -ay ij.1 / detL ij.1 ij.2)).mul m₂).add
      (((coef (fun ij => ay ij.2)).mul m₁).div md)
  · exact ((coef (fun ij => ax ij.1 / detL ij.1 ij.2)).mul m₂).add
      (((coef (fun ij => -ax ij.2)).mul m₁).div md)

theorem activoMedible : LeyActivoMedible := by
  have hojas : Measurable (fun q : Linea × Linea => (q.1.1,q.2.1)) :=
    measurable_fst.fst.prodMk measurable_snd.fst
  have he : MeasurableSet {ij : Fin 6 × Fin 6 | enlace ij.1 ij.2} :=
    (Set.to_countable _).measurableSet
  have hx := (measurableSet_Icc (a := (0:ℝ)) (b := 1)).preimage puntosMedibles.1
  have hy := (measurableSet_Icc (a := (0:ℝ)) (b := 1)).preimage puntosMedibles.2
  exact (he.preimage hojas).inter (hx.inter hy)

/-- La expresión con campos extendidos coincide punto por punto con Hfis.
La condición de actividad usa el cuadrado cerrado, incluidos sus bordes. -/
theorem medibleH : LeyMedibleH := by
  classical
  intro P hP
  obtain ⟨R,hR,eR⟩ := extensionMedible zero_le_one hP.r
  obtain ⟨C,hC,eC⟩ := extensionMedible zero_le_one hP.c
  obtain ⟨D,hD,eD⟩ := extensionMedible (by norm_num : (-1:ℝ) ≤ 1) hP.d
  obtain ⟨S,hS,eS⟩ := extensionMedible (by norm_num : (0:ℝ) ≤ 2) hP.s
  let X := fun q : Linea × Linea => puntoX (recta q.1 q.2.1) q.2.2
  let Y := fun q : Linea × Linea => puntoY (recta q.1 q.2.1) q.2.2
  let A := fun q : Linea × Linea => q.2.2 ∈ activo q.1 q.2.1
  let F := fun q : Linea × Linea =>
    (R (X q) * C (Y q)) * (D (X q-Y q) * S (X q+Y q))
  have hx : Measurable X := puntosMedibles.1
  have hy : Measurable Y := puntosMedibles.2
  have hf : Measurable F :=
    ((hR.comp hx).mul (hC.comp hy)).mul
      ((hD.comp (hx.sub hy)).mul (hS.comp (hx.add hy)))
  have hp : Measurable (fun q : Linea × Linea => proy q.1.1 q.2.1) :=
    (measurable_of_finite (fun ij : Fin 6 × Fin 6 => proy ij.1 ij.2)).comp
      (measurable_fst.fst.prodMk measurable_snd.fst)
  have he : (fun q : Linea × Linea => Hfis P q.1 q.2) =
      (fun q => (if A q then F q else 0) + proy q.1.1 q.2.1) := by
    funext q
    unfold Hfis
    by_cases ha : A q
    · have hx' : X q ∈ Icc (0:ℝ) 1 := ha.2.1
      have hy' : Y q ∈ Icc (0:ℝ) 1 := ha.2.2
      have hd : X q - Y q ∈ Icc (-1:ℝ) 1 := by
        constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2]
      have hs : X q + Y q ∈ Icc (0:ℝ) 2 := by
        constructor <;> linarith only [hx'.1,hx'.2,hy'.1,hy'.2]
      rw [if_pos ha, if_pos ha]
      unfold F
      rw [eR _ hx', eC _ hy', eD _ hd, eS _ hs]
      rfl
    · rw [if_neg ha, if_neg ha]
  rw [he]
  exact (Measurable.ite (p := A) activoMedible hf measurable_const).add hp

end ReinasL2
