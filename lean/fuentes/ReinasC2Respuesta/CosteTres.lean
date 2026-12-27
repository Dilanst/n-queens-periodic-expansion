import ReinasC2Respuesta.CosteDos

/-! Transferencia bilateral del saldo físico con precisión uniforme.
Las dos implicaciones conservan la escala, la carta y la numeración. -/
namespace ReinasC2Respuesta.Coste
open ReinasC2Soportes
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja ReinasTasas ReinasC2Gamma ReinasC2Conjunto
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 3600

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n}
  {C σ ζ χ δ α B : ℝ}

def mascara (C σ ζ χ δ B : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) : Prop :=
  ∃ R G : Fin (n-t) → Fin n, numerados π t z R G ∧
    ∃ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v ∧
      ∃ p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ,
        |saldo π t z R G u v p| ≤ B/(n:ℝ)^3

theorem ida (hn : 0 < n)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2)
    (h : Entrada.prueba C σ ζ χ δ B π t z) : mascara C σ ζ χ δ (B+12) π t z := by
  obtain ⟨R,G,hRG,M,u,v,he,p,hb⟩ := h
  refine ⟨R,G,hRG,M,u,v,he,p,?_⟩
  have ht := truncada hn hRG he hp hc hα hs
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hr : (12:ℝ)/(n:ℝ)^4 ≤ 12/(n:ℝ)^3 := div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_right₀ h₁ (by norm_num : 3 ≤ 4))
  have ha := abs_le.mp (ht.trans hr)
  have hb' := abs_le.mp hb
  rw [saldo,add_div,abs_le]
  constructor <;> linarith only [ha.1,ha.2,hb'.1,hb'.2]

theorem vuelta (hn : 0 < n)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2)
    (h : mascara C σ ζ χ δ B π t z) : Entrada.prueba C σ ζ χ δ (B+12) π t z := by
  obtain ⟨R,G,hRG,M,u,v,he,p,hb⟩ := h
  exact suficiente hn hRG he hp hc hα hs p hb

def condicion : Prop :=
  ∃ C σ ζ χ δ : ℝ, 1 ≤ C ∧ σ < 1 ∧ 0 < ζ ∧ 0 < χ ∧ 0 < δ ∧
    ∀ K : ℝ, 0 < K → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
      ∀ b : ℝ, 0 < b → b < 1 → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
        0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m 2 n).desvio π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m 2 n).masas π (parada b n) z) (K*α) →
        mascara C σ ζ χ δ B π (parada b n) z

theorem transferencia : LlegaTres 2 ↔ condicion := by
  rw [Entrada.transferencia]
  constructor
  all_goals
    rintro ⟨C,σ,ζ,χ,δ,hC,hσ,hζ,hχ,hδ,h⟩
    refine ⟨C,σ,ζ,χ,δ,hC,hσ,hζ,hχ,hδ,?_⟩
    intro K hK
    have hC' : 0 < C := lt_of_lt_of_le zero_lt_one hC
    obtain ⟨a,ha,h₁⟩ := h K hK
    refine ⟨min a ((1/2)/C),lt_min ha (by positivity),?_⟩
    intro α hα ha' b hb hb'
    have hαC := (le_div_iff₀ hC').mp (le_min_iff.mp ha').2
    obtain ⟨r,hr,h₂⟩ := h₁ α hα (le_min_iff.mp ha').1 b hb hb'
    obtain ⟨r',hr',h₃⟩ := Accion.punto hb hb'
    refine ⟨min r r',lt_min hr hr',?_⟩
    intro ρ hp hp' hs
    obtain ⟨m₀,hm₀⟩ := h₂ ρ hp (le_min_iff.mp hp').1 hs
    obtain ⟨m₁,hm₁⟩ := h₃ ρ hp (le_min_iff.mp hp').2
    refine ⟨max m₀ m₁,?_⟩
    intro m hm
    obtain ⟨B,hB,hm'⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
    have hh := hm₁ m (le_trans (le_max_right _ _) hm)
    refine ⟨B+12,by positivity,?_⟩
    filter_upwards [hm',hh] with n hn hN'
    intro hpos π z hlegal hdev hco hba
    have hpt := hN' hpos π z hlegal hdev
    have ht := hn hpos π z hlegal hdev hco hba
  · exact ida hpos hpt hco hα.le hαC ht
  · exact vuelta hpos hpt hco hα.le hαC ht

end
end ReinasC2Respuesta.Coste
