import ReinasEstabilidad.ComunesMeta
import ReinasEstabilidad.Nexo
import ReinasEstabilidad.Mixta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

open ReinasOperador ReinasL2

theorem subeEnlace {q : ℕ} {B C C' u v : ℝ} (h : C ≤ C')
    (g : Nonempty (Enlace n q B C u v)) : Nonempty (Enlace n q B C' u v) := by
  obtain ⟨a⟩ := g
  exact ⟨{ a with cota := a.cota.trans h }⟩

theorem factoresFisicos : LeyFactoresFisicos := by
  intro F hf hn
  obtain ⟨N,hH,hc,hq,hK,inv⟩ := nexo hf hn
  obtain ⟨N₁,_,h₁⟩ := ordenCorto hf hn
  refine ⟨N,hH,hc,hq,hK,?_⟩
  intro k q hq' B hB
  obtain ⟨D,R,M,hD,hR,hM,h⟩ := inv k q hq' B hB
  obtain ⟨A,hA,ha⟩ := h₁ k
  have hU := altoPos
  refine ⟨alto+A,D,max A R,max M N₁,by positivity,hD,hR.trans (le_max_right _ _),
    hM.trans (le_max_left _ _),?_⟩
  intro n hp kn Y hY x hx hg paso W G J
  obtain ⟨X,hl,hr,he⟩ := h n (le_of_max_le_left hp) kn Y hY x hx hg
  refine ⟨X,hl,hr,?_,fun E hE i j => Or.inr (subeEnlace (le_max_right _ _) (he E hE i j))⟩
  intro i j
  have ht : |p x i j| ≤ alto := by
    rw [abs_of_pos (show 0 < p x i j from Real.exp_pos _)]
    exact ((bandaExacta hx).celda i j).2
  have hd := ha n (le_of_max_le_right hp) Y hY x hx hg q hq' i j
  rw [div_pow,one_pow,← mul_div_assoc,mul_one] at hd
  have hreal : (1:ℝ) ≤ n := by exact_mod_cast kn
  have h' := hd.trans (div_le_self hA.le (one_le_pow₀ hreal))
  left
  refine ⟨ht.trans (le_add_of_nonneg_right hA.le),?_,
    hd.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  calc
    |aprox Y k i j| = |p x i j - (p x i j - aprox Y k i j)| := by rw [sub_sub_cancel]
    _ ≤ _ := abs_sub _ _
    _ ≤ _ := add_le_add ht h'

end
end ReinasEstabilidad
