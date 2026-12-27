import ReinasGanancia.Enunciados
import ReinasTaylor.Integrar
import ReinasTaylor.Primitiva
namespace ReinasGanancia
open ReinasTaylor Set

theorem segmento {l r u v : ℝ} (hu : u ∈ Icc l r) (hv : v ∈ Icc l r)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : (v-u)*t+u ∈ Icc l r := by
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr ht.2),
        mul_nonneg (sub_nonneg.mpr hv.1) ht.1]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr hu.2) (sub_nonneg.mpr ht.2),
        mul_nonneg (sub_nonneg.mpr hv.2) ht.1]

theorem primitivaArea : LeyPrimitivaArea := by
  intro l r u v F f h hu hv
  refine ⟨fun t => F ((v-u)*t+u),?_,by simp⟩
  intro t ht
  have hmap := segmento hu hv
  change Pend 0 1 (fun z => F ((v-u)*z+u)) t ((v-u)*f (u+(v-u)*t))
  rw [add_comm u]
  exact afin hmap (h _ (hmap t ht))

theorem unicaArea : LeyUnicaArea := by
  intro u v f x y hx hy
  exact le_antisymm (intOrden hx hy (fun _ _ => le_rfl)) (intOrden hy hx (fun _ _ => le_rfl))

end ReinasGanancia
