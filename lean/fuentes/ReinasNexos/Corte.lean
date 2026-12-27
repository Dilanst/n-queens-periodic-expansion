import ReinasNexos.Cuatro
import ReinasNexos.Poisson
import ReinasNexos.Intercambia
import ReinasNexos.Libre
import ReinasNexos.Mezcla
import ReinasNexos.Doble

namespace ReinasNexos.Corte
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Local (Sitio Cotas)
open Mezcla
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {s : ℕ} {A U : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
    {M : Fin s → Fin s → ℝ} {P v : Finset (Sitio s) → ℝ}
    {K C α ζ t L Y : ℝ} {H : Finset (Finset (Sitio s))}

def DosPares (P : Finset (Sitio s) → ℝ) (Y : ℝ) :=
  ∀ {V W : Finset (Sitio s)}, V.card = 2 → W.card = 2 → Disjoint V W →
    ejesLibres (V ∪ W) → |P (V ∪ W) - P V * P W| ≤ Y/(s:ℝ)^5

/-- Con tres componentes separadas no quedan configuraciones residuales
de cuatro ni de cinco sitios. -/
theorem seis (hh : H ⊆ Bosque.piezas D A) (hn : 3 ≤ H.card)
    (he : H.biUnion id = U) (hs : Familias.Separadas D H) : 6 ≤ U.card := by
  have hd : H.toSet.PairwiseDisjoint id := by
    intro V hV W hW hvw
    exact Finset.disjoint_left.mpr fun i hi hj => (hs V hV W hW hvw i hi i hj).1 rfl
  have hsum : (∑ V ∈ H, V.card) = U.card := by
    rw [← he];exact (card_biUnion hd).symm
  have hx : (∑ _V ∈ H, 2) ≤ U.card := (sum_le_sum fun V hV =>
    (mem_filter.mp (hh hV)).2.1).trans_eq hsum
  simp only [sum_const,smul_eq_mul] at hx
  omega

end
end ReinasNexos.Corte

namespace ReinasNexos.CuatroFisico
open Finset Filter ReinasExtraccion ReinasEmpareja
open Local (Sitio Cotas)
open ReinasDiscos.Ancla (Clase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

/-- La constante se escoge antes del tamaño y de la máscara. Sólo se
usa la brecha de la clase y las cotas individuales ya construidas. -/
theorem uniforme {C ρ K : ℝ} (hc : 1 ≤ C) (hr : ρ < 1) (hk : 0 < K) :
    ∃ Y : ℝ, 0 ≤ Y ∧ ∀ᶠ s : ℕ in atTop,
      ∀ {M : Fin s → Fin s → ℝ} {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
        {P : Finset (Sitio s) → ℝ} {α : ℝ}, Clase M C ρ →
        (∀ i, ∑ j, M i j = 1) → (∀ j, ∑ i, M i j = 1) →
        Cotas A D M P C K α → Corte.DosPares P Y := by
  obtain ⟨B,hb,hh⟩ := Poisson.uniforme C hr
  have hc' := zero_lt_one.trans_le hc
  let R := Realimenta.constante B C 3
  have ha : 0 < R := by unfold R Realimenta.constante Realimenta.coste; positivity
  have hL : 0 < 4*R := by positivity
  refine ⟨2*(4*R)*C*K^2*(K+C),by positivity,?_⟩
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (max (2*((3:ℕ):ℝ)*C) (2*R))]
    with s hs
  intro M A D P α h hf hg hcot
  obtain ⟨G,he,hz,hb'⟩ := hh h hf hg
  have hm := Intercambia.cota he hz hb'
  obtain ⟨hs₁,hs₂⟩ := max_le_iff.mp hs
  have ht : ∀ i j, |M i j| ≤ C/s := fun i j => by
    rw [abs_of_nonneg (h.entrada i j).1]; exact Prescribe.entrada h _ _
  intro U V hu hv hd hejes
  refine Cuatro.covarianza hcot hk hL (Prescribe.tam h) ht ?_ hu hv hd hejes
  intro T i j hT hi hj
  rw [hcot.ley]
  exact Realimenta.pasoFisico h hf hT hi hj hs₁ hs₂ hc' hb he hb' hm

end
end ReinasNexos.CuatroFisico
