import ReinasTasas.Firma
import ReinasTasas.PasoMatriz
import ReinasTasas.Variacion


namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000


/-- Misma constante para toda hija legal, sin filtrar en la frontera de salida. -/
theorem localUniforme : VariacionLocal := by
  intro b hb hb'
  obtain ⟨C,r₁,hC,hr₁,h₁⟩ := variacionFija hb hb'
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ',h⟩ := reconstruccionFisica
  obtain ⟨r,hr,h⟩ := h b hb hb'
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb'
  obtain ⟨K,hK,N₁,hN₁⟩ := regularPaso hM hb hι hγ hγ'
  refine ⟨(K*(16*C+20)+3*C)/2,min r r₁,by positivity,lt_min hr hr₁,?_⟩
  intro ρ hρ hu
  obtain ⟨m₁,hm₁⟩ := h₁ ρ hρ (hu.trans (min_le_right _ _))
  obtain ⟨m₂,hm₂⟩ := h ρ hρ (hu.trans (min_le_left _ _))
  obtain ⟨N₂,hN₂⟩ := saltoPequeno hρ
  refine ⟨max m₁ m₂,?_⟩
  intro m hm
  obtain ⟨N₃,hN₃⟩ := hm₁ m (le_of_max_le_left hm)
  obtain ⟨N₄,hN₄⟩ := hm₂ m (le_of_max_le_right hm)
  refine ⟨N₀+N₁+N₂+N₃+N₄,?_⟩
  intro n hn hp π t ht htb z hz hd k hk
  obtain ⟨_,hst,hbn⟩ := hN₀ n (by omega) hp
  have hreg := hN₁ n (by omega) hp π
  have hR := hN₄ n (by omega) hp π
  have p₀ := hreg t ht (hbn t htb.le) z hz _
    (reconstruyeTC (hR t htb.le z hz (by linarith only [hρ,hd])))
  obtain ⟨hy,dy⟩ := hija ht hz hd (hN₂ n (by omega) hp) hk
  have ht' : t+1 < n := lt_of_le_of_lt htb hst
  have p₁ := hreg (t+1) ht' (hbn (t+1) htb) _ hy _
    (reconstruyeTC (hR (t+1) htb _ hy dy))
  obtain ⟨hT,hSq⟩ := hN₃ n (by omega) hp π t ht htb z hz hd k hk
  have hD := detMascaraPaso hp ht ht' hz hk hK p₀ p₁ hT
  unfold dPaso localPaso
  rw [show (K*(16*C+20)+3*C)/2/(n:ℝ) =
      (K*(16*C+20)/(n:ℝ))/2 + 3/2*(C/(n:ℝ)) by ring]
  rw [abs_le] at hD hSq ⊢
  constructor <;> linarith only [hD.1,hD.2,hSq.1,hSq.2]

/-- El único resto en la fila de orden dos es una media cúbica firmada. -/
theorem fisicaIff : LeyTasasFisicas ↔ FilaFirmada 3 ∧ MargenTres := by
  rw [tasasIff,firmaIff localUniforme,margenIff]

end
end ReinasTasas
