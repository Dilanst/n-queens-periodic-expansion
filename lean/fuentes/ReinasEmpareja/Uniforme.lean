import ReinasEmpareja.Mascara

namespace ReinasEmpareja.Uniforme
open Finset Filter ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasEstabilidad (OrdenFila Posicion ParcialLegal)
open ReinasTrayecto (numerados Corto)
open ReinasDiscos.Ancla (Clase)
open Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000

/-- El corte proporcional de la cola y el ancho local se fijan antes de la carga.
    El umbral y K no dependen del estado, la fila ni la matriz. -/
theorem fisica (C ρ H ζ : ℝ) (hC : 1 ≤ C) (hρ : ρ < 1) (hζ : 0 < ζ) :
    ∃ K : ℝ, 0 < K ∧ ∃ α₀ : ℝ, 0 < α₀ ∧ ∃ s₀ : ℕ,
    ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {α : ℝ},
      t ≤ n → s₀ ≤ n-t → ParcialLegal π t z → 0 ≤ α → α ≤ α₀ → Corto π t z α →
      ∃ R G, numerados π t z R G ∧
        let A := Precios.mascara π t z R G
        let D := Precios.original R G
        ∀ M : Fin (n-t) → Fin (n-t) → ℝ, Clase M C ρ →
          (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
          let Z := activaMenor M (Oblicuas.legal D)
          (∃ P, Cotas A D M P C K α) ∧
          normaSitios A (fun T => Z T - Larga.prefijo ζ (n-t) Z T) ≤
            Real.exp (-(3*ζ/4)*((n-t:ℕ):ℝ)) ∧
          (∀ B ⊆ A, (B.card:ℝ) ≤ H*((n-t:ℕ):ℝ) →
            (∀ S ⊆ B, 0 < Z S) ∧
            normaSitios B (fun S => Real.log (Z S)) ≤ 2*(Real.exp (H*Mascara.tasa α (2*K))-1)) ∧
          (2 ≤ ζ*((n-t:ℕ):ℝ) →
            (∀ T ⊆ A, 0 < Larga.prefijo ζ (n-t) Z T) →
            normaSitios A (fun T => Real.log (Larga.prefijo ζ (n-t) Z T)) ≤ ζ*((n-t:ℕ):ℝ)/4 →
            Carga A Z (n-t) (ζ*((n-t:ℕ):ℝ)/4+1)) := by
  obtain ⟨K,hK,N,hN⟩ := Local.fisica C hC hρ
  obtain ⟨α₀,h₀,hu⟩ := Mascara.umbral K H hζ
  refine ⟨K,hK,α₀,h₀,N,?_⟩
  intro n t π z α ht hs hz hα hu' hc
  obtain ⟨R,G,he,hd,_,_,hh⟩ := hN ht hs hz hα hc
  obtain ⟨h₁,h₂⟩ := hu α hα hu'
  refine ⟨R,G,he,?_⟩
  intro A D M hm hf hg Z
  obtain ⟨P,h⟩ := hh M hm hf hg
  exact ⟨⟨P,h⟩,Mascara.decae h hd hα hm.tam hK.le h₂,
    fun _ hB hb => Mascara.localLog h hd hα hm.tam hK.le hB hb h₁,
    fun hn hp hl => Mascara.completa h hd hα hm.tam hK.le h₂ hζ hn hp hl⟩

end
end ReinasEmpareja.Uniforme
