import ReinasPaso.AjusteMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ}

def accionPadre (p : Fin s → ℝ) (w : Fin r → ℝ) :=
  (∑ i, p i) - (r:ℝ) - ∑ j, w j

def accionHijo (a : Fin s → Finset (Fin r)) (e : Fin s) (v : Fin r → ℝ)
    (p : Fin s → ℝ) (w : Fin r → ℝ) :=
  (∑ i ∈ (retirados a e)ᶜ, p i * Real.exp (salto a e v i)) -
    (((a e)ᶜ).card:ℝ) - ∑ j ∈ (a e)ᶜ, (w j + v j)

/-- Las cargas iniciales pueden incluir pesos de átomos. Se pide peso inicial uno
sólo para el átomo ocupado, como en la transferencia de reinas. -/
def LeyCambioAccion : Prop :=
  ∀ {r s : ℕ} (a : Fin s → Finset (Fin r)) (e : Fin s) (v : Fin r → ℝ)
    (p : Fin s → ℝ) (w : Fin r → ℝ), (a e).card = 4 → p e = Real.exp (∑ j ∈ a e, w j) →
    accionHijo a e v p w - accionPadre p w =
      Real.log (p e) + (4 - ∑ i ∈ retirados a e, p i) + costeAjuste a e v p

def LeyAccionDeCampos : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {e : Fin s} {v : Fin r → ℝ}
    {p : Fin s → ℝ} {w : Fin r → ℝ} {ε q : ℝ}, Equilibra a e v p ε →
    p e = Real.exp (∑ j ∈ a e, w j) → 0 < q → p e ≤ ε → |p e / q - 1| ≤ ε →
    PorAtomos ε q (accionHijo a e v p w - accionPadre p w)

end
end ReinasPaso
