import ReinasPF.Enunciados
import ReinasFiguras.PruebasParidad

/-!
# Punto 6 del plan · E3, la suma sobre las 36 figuras · prueba

Fichero generado por un programa. Cada figura entra con su ficha de anchuras de la
paridad directa (`fichaNN`); Lean calcula la suma de los contrastes.
-/

namespace ReinasPF
open ReinasFiguras

theorem e3 : E3 := by
  intro gp gt h
  have m : ∀ F, F ∈ [F00, F01, F02, F03, F04, F05, F06, F07, F08, F09, F10, F11, F12, F13, F14, F15, F16, F17,
      F18, F19, F20, F21, F22, F23, F24, F25, F26, F27, F28, F29, F30, F31, F32, F33, F34, F35] →
      F ∈ figuras := by
    rw [lista]
    exact fun F hF => hF
  have v00 := h F00 (m _ (by simp)) _ _ ((ficha00 _ _).mpr ⟨rfl, rfl⟩)
  have v01 := h F01 (m _ (by simp)) _ _ ((ficha01 _ _).mpr ⟨rfl, rfl⟩)
  have v02 := h F02 (m _ (by simp)) _ _ ((ficha02 _ _).mpr ⟨rfl, rfl⟩)
  have v03 := h F03 (m _ (by simp)) _ _ ((ficha03 _ _).mpr ⟨rfl, rfl⟩)
  have v04 := h F04 (m _ (by simp)) _ _ ((ficha04 _ _).mpr ⟨rfl, rfl⟩)
  have v05 := h F05 (m _ (by simp)) _ _ ((ficha05 _ _).mpr ⟨rfl, rfl⟩)
  have v06 := h F06 (m _ (by simp)) _ _ ((ficha06 _ _).mpr ⟨rfl, rfl⟩)
  have v07 := h F07 (m _ (by simp)) _ _ ((ficha07 _ _).mpr ⟨rfl, rfl⟩)
  have v08 := h F08 (m _ (by simp)) _ _ ((ficha08 _ _).mpr ⟨rfl, rfl⟩)
  have v09 := h F09 (m _ (by simp)) _ _ ((ficha09 _ _).mpr ⟨rfl, rfl⟩)
  have v10 := h F10 (m _ (by simp)) _ _ ((ficha10 _ _).mpr ⟨rfl, rfl⟩)
  have v11 := h F11 (m _ (by simp)) _ _ ((ficha11 _ _).mpr ⟨rfl, rfl⟩)
  have v12 := h F12 (m _ (by simp)) _ _ ((ficha12 _ _).mpr ⟨rfl, rfl⟩)
  have v13 := h F13 (m _ (by simp)) _ _ ((ficha13 _ _).mpr ⟨rfl, rfl⟩)
  have v14 := h F14 (m _ (by simp)) _ _ ((ficha14 _ _).mpr ⟨rfl, rfl⟩)
  have v15 := h F15 (m _ (by simp)) _ _ ((ficha15 _ _).mpr ⟨rfl, rfl⟩)
  have v16 := h F16 (m _ (by simp)) _ _ ((ficha16 _ _).mpr ⟨rfl, rfl⟩)
  have v17 := h F17 (m _ (by simp)) _ _ ((ficha17 _ _).mpr ⟨rfl, rfl⟩)
  have v18 := h F18 (m _ (by simp)) _ _ ((ficha18 _ _).mpr ⟨rfl, rfl⟩)
  have v19 := h F19 (m _ (by simp)) _ _ ((ficha19 _ _).mpr ⟨rfl, rfl⟩)
  have v20 := h F20 (m _ (by simp)) _ _ ((ficha20 _ _).mpr ⟨rfl, rfl⟩)
  have v21 := h F21 (m _ (by simp)) _ _ ((ficha21 _ _).mpr ⟨rfl, rfl⟩)
  have v22 := h F22 (m _ (by simp)) _ _ ((ficha22 _ _).mpr ⟨rfl, rfl⟩)
  have v23 := h F23 (m _ (by simp)) _ _ ((ficha23 _ _).mpr ⟨rfl, rfl⟩)
  have v24 := h F24 (m _ (by simp)) _ _ ((ficha24 _ _).mpr ⟨rfl, rfl⟩)
  have v25 := h F25 (m _ (by simp)) _ _ ((ficha25 _ _).mpr ⟨rfl, rfl⟩)
  have v26 := h F26 (m _ (by simp)) _ _ ((ficha26 _ _).mpr ⟨rfl, rfl⟩)
  have v27 := h F27 (m _ (by simp)) _ _ ((ficha27 _ _).mpr ⟨rfl, rfl⟩)
  have v28 := h F28 (m _ (by simp)) _ _ ((ficha28 _ _).mpr ⟨rfl, rfl⟩)
  have v29 := h F29 (m _ (by simp)) _ _ ((ficha29 _ _).mpr ⟨rfl, rfl⟩)
  have v30 := h F30 (m _ (by simp)) _ _ ((ficha30 _ _).mpr ⟨rfl, rfl⟩)
  have v31 := h F31 (m _ (by simp)) _ _ ((ficha31 _ _).mpr ⟨rfl, rfl⟩)
  have v32 := h F32 (m _ (by simp)) _ _ ((ficha32 _ _).mpr ⟨rfl, rfl⟩)
  have v33 := h F33 (m _ (by simp)) _ _ ((ficha33 _ _).mpr ⟨rfl, rfl⟩)
  have v34 := h F34 (m _ (by simp)) _ _ ((ficha34 _ _).mpr ⟨rfl, rfl⟩)
  have v35 := h F35 (m _ (by simp)) _ _ ((ficha35 _ _).mpr ⟨rfl, rfl⟩)
  rw [lista]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, v00.1, v01.1, v02.1, v03.1, v04.1, v05.1,
    v06.1, v07.1, v08.1, v09.1, v10.1, v11.1, v12.1, v13.1, v14.1, v15.1, v16.1, v17.1, v18.1, v19.1, v20.1,
    v21.1, v22.1, v23.1, v24.1, v25.1, v26.1, v27.1, v28.1, v29.1, v30.1, v31.1, v32.1, v33.1, v34.1, v35.1,
    v00.2, v01.2, v02.2, v03.2, v04.2, v05.2, v06.2, v07.2, v08.2, v09.2, v10.2, v11.2, v12.2, v13.2, v14.2,
    v15.2, v16.2, v17.2, v18.2, v19.2, v20.2, v21.2, v22.2, v23.2, v24.2, v25.2, v26.2, v27.2, v28.2, v29.2,
    v30.2, v31.2, v32.2, v33.2, v34.2, v35.2]
  decide

end ReinasPF
