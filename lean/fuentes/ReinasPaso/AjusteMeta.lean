import ReinasPaso.Base
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ}
def retirados (a : Fin s → Finset (Fin r)) (e : Fin s) :=
  univ.filter fun i => ¬ Disjoint (a i) (a e)

def salto (a : Fin s → Finset (Fin r)) (e : Fin s) (v : Fin r → ℝ) (i : Fin s) :=
  ∑ j ∈ a i \ a e, v j

def equilibrioEn (a : Fin s → Finset (Fin r)) (I : Finset (Fin s))
    (p : Fin s → ℝ) (J : Finset (Fin r)) : Prop :=
  ∀ j ∈ J, (∑ i ∈ I.filter (fun i => j ∈ a i), p i) = 1

def costeAjuste (a : Fin s → Finset (Fin r)) (e : Fin s) (v : Fin r → ℝ) (p : Fin s → ℝ) :=
  (∑ i ∈ (retirados a e)ᶜ, p i * (Real.exp (salto a e v i) - 1)) -
    ∑ j ∈ (a e)ᶜ, v j

def Equilibra (a : Fin s → Finset (Fin r)) (e : Fin s)
    (v : Fin r → ℝ) (p : Fin s → ℝ) (ε : ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∀ i, (a i).card ≤ 4) ∧ (a e).card = 4 ∧
  (∀ i, i ≠ e → ((a i) ∩ (a e)).card ≤ 1) ∧
  equilibrioEn a univ p univ ∧
  equilibrioEn a (retirados a e)ᶜ (fun i => p i * Real.exp (salto a e v i)) (a e)ᶜ ∧
  ∀ j ∈ (a e)ᶜ, |v j| ≤ ε

def LeyAjuste : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {e : Fin s} {v : Fin r → ℝ}
    {p : Fin s → ℝ} {ε : ℝ}, 0 ≤ ε → Equilibra a e v p ε →
    -(12*ε) ≤ costeAjuste a e v p ∧ costeAjuste a e v p ≤ 0

/-- Δ es la variación de la acción de los átomos, no del potencial completo.
El último renglón es la identidad sin reducir la masa de la unión. -/
def PorAtomos (ε q Δ : ℝ) : Prop :=
  ∃ (r s : ℕ) (a : Fin s → Finset (Fin r)) (e : Fin s) (v : Fin r → ℝ) (p : Fin s → ℝ),
    Equilibra a e v p ε ∧ 0 < q ∧ 0 < p e ∧ p e ≤ ε ∧ |p e / q - 1| ≤ ε ∧
    Δ = Real.log (p e) + (4 - ∑ i ∈ retirados a e, p i) + costeAjuste a e v p

def LeyPasoAtomo : Prop :=
  ∀ {ε q Δ : ℝ}, 0 ≤ ε → ε ≤ 1/2 → PorAtomos ε q Δ →
    0 < q ∧ |Δ - Real.log q| ≤ 14*ε

end
end ReinasPaso
