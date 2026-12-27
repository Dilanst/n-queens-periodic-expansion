import ReinasGanancia.EnunciadosFronteras

/-!
# Fronteras de los márgenes

Resolvemos cada nivel entero en la coordenada transversal. La orientación
se invierte para x-y y x-2y. Los coeficientes de los rayos se expresan
en unidades de 1/(2m) para conservar también las pendientes semienteras.
-/

namespace ReinasGanancia

theorem rayoUnidad : LeyRayoUnidad := by
  intro m i c hi hi'
  refine ⟨2*i, 2*(m:ℤ)*c, by omega, by omega, ?_⟩
  intro x
  push_cast
  ring

theorem rayoConst : LeyRayoConst := by
  intro m c
  simpa only [Int.cast_zero, zero_mul, zero_add] using
    rayoUnidad (m := m) 0 c (by norm_num) (by norm_num)

theorem fronteraY : LeyFronteraY := by
  intro m hm z
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have nivel := mul_div_cancel₀ (z:ℝ) hm'.ne'
  refine ⟨fun _ => (z:ℝ)/m, ⟨0, 2*z, by norm_num, by norm_num, ?_⟩, Or.inl ?_⟩
  · intro x
    push_cast
    linarith only [nivel]
  · constructor <;> intro x y hy <;> dsimp only at hy ⊢ <;>
      linarith only [nivel, mul_le_mul_of_nonneg_left hy hm'.le]

theorem fronteraMenos : LeyFronteraMenos := by
  intro m hm z
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have nivel := mul_div_cancel₀ (z:ℝ) hm'.ne'
  refine ⟨fun x => x - (z:ℝ)/m, ⟨2, -2*z, by norm_num, by norm_num, ?_⟩, Or.inr ?_⟩
  · intro x
    push_cast
    linarith only [nivel]
  · constructor <;> intro x y hy <;> dsimp only at hy ⊢ <;>
      linarith only [nivel, mul_le_mul_of_nonneg_left hy hm'.le]

theorem fronteraResta : LeyFronteraResta := by
  intro m hm z
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have nivel := mul_div_cancel₀ (z:ℝ) hm'.ne'
  refine ⟨fun x => x + (z:ℝ)/m, ⟨2, 2*z, by norm_num, by norm_num, ?_⟩, Or.inl ?_⟩
  · intro x
    push_cast
    linarith only [nivel]
  · constructor <;> intro x y hy <;> dsimp only at hy ⊢ <;>
      linarith only [nivel, mul_le_mul_of_nonneg_left hy hm'.le]

theorem fronteraMas : LeyFronteraMas := by
  intro m hm z
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have nivel := mul_div_cancel₀ (z:ℝ) hm'.ne'
  refine ⟨fun x => (z:ℝ)/m - x, ⟨-2, 2*z, by norm_num, by norm_num, ?_⟩, Or.inl ?_⟩
  · intro x
    push_cast
    linarith only [nivel]
  · constructor <;> intro x y hy <;> dsimp only at hy ⊢ <;>
      linarith only [nivel, mul_le_mul_of_nonneg_left hy hm'.le]

theorem fronteraDoble : LeyFronteraDoble := by
  intro m hm z
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have nivel := mul_div_cancel₀ (z:ℝ) hm'.ne'
  refine ⟨fun x => ((z:ℝ)/m - x)/2, ⟨-1, z, by norm_num, by norm_num, ?_⟩, Or.inl ?_⟩
  · intro x
    push_cast
    linarith only [nivel]
  · constructor <;> intro x y hy <;> dsimp only at hy ⊢ <;>
      linarith only [nivel, mul_le_mul_of_nonneg_left hy hm'.le]

theorem fronteraInversa : LeyFronteraInversa := by
  intro m hm z
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have nivel := mul_div_cancel₀ (z:ℝ) hm'.ne'
  refine ⟨fun x => (x - (z:ℝ)/m)/2, ⟨1, -z, by norm_num, by norm_num, ?_⟩, Or.inr ?_⟩
  · intro x
    push_cast
    linarith only [nivel]
  · constructor <;> intro x y hy <;> dsimp only at hy ⊢ <;>
      linarith only [nivel, mul_le_mul_of_nonneg_left hy hm'.le]

end ReinasGanancia
