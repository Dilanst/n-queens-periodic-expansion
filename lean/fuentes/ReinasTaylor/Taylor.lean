import ReinasTaylor.Algebra
import ReinasTaylor.Producto
import ReinasTaylor.Comparar
import ReinasTaylor.Puente

namespace ReinasTaylor
open Set Finset

theorem barreras : LeyBarreras := barrerasCon comparar
theorem monDeriva : LeyMon := monCon producto
theorem poliDeriva : LeyPoli := poliCon producto

theorem poliInicio (F : Campos) (j r : ℕ) (x : ℝ) : poli F j r x x = F j x := by
  unfold poli
  rw [sum_range_succ']
  simp

/-- Se compara con dos barreras en [x,y]. El caso de orden cero usa
solo la constante de Lipschitz del último campo. -/
theorem taylor : LeyTaylor := by
  intro p a b M F reg j r
  induction r generalizing j with
  | zero =>
    intro hj x y hax hxy hyb
    have hl := reg.l x ⟨hax,hxy.trans hyb⟩ y ⟨hax.trans hxy,hyb⟩
    rw [show j=p+1 by omega]
    simpa [poli, mon, abs_of_nonneg (sub_nonneg.mpr hxy)] using hl
  | succ r ih =>
    intro hj x y hax hxy hyb
    have hf := (reg.d j (by omega)).recorte hax hyb
    have hg := poliDeriva x y F j r x
    have hu := (monDeriva x y (r+1) x).por producto M
    refine barreras hxy (hf.resta hg) hu ?_ ?_ ?_
    · intro z hz
      exact ih (j+1) (by omega) x z hax hz.1 (hz.2.trans hyb)
    · simp only [poliInicio, sub_self]
    · simp [mon]

theorem taylorLocal : LeyLocal := puenteLocal taylor

end ReinasTaylor
