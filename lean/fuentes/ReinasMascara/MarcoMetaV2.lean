import ReinasMascara.TransitoMeta
import ReinasMascara.GapMeta
import ReinasMascara.UnicaMeta
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
  {x : Fin s → ℝ} {v g : Fin r → ℝ} {δ γ : ℝ}

def semilla (a : Fin s → Finset (Fin r)) (q : Fin s → ℝ) (i : Fin s) :=
  if (a i).card = 4 then q i * (1 - q i)^3 else q i

/-- Datos del padre Bethe. Los hijos no aparecen entre las hipótesis. -/
structure Regular (a : Fin s → Finset (Fin r)) (q : Fin s → ℝ)
    (z : Fin r → ℝ) (O : Finset (Fin r)) (δ c g₀ : ℝ) : Prop where
  grado : ∀ i, (a i).card = 1 ∨ (a i).card = 4
  unica : ∀ i k, i ≠ k → ((a i) ∩ (a k)).card ≤ 1
  nula : ∀ i, lectura a z i = 0
  sim : (∑ j, z j) = 0
  pos : ∀ i, 0 < q i
  eq : equilibrioEn a univ q univ
  dif : ∀ i, (a i).card = 4 → q i ≤ δ
  vac : ∀ j ∈ O, ∃ i, a i = {j} ∧ c ≤ q i
  axial : ∀ v, calibre univ z v →
    g₀ * (∑ j, (parte Oᶜ v j)^2) ≤ energia a univ q (parte Oᶜ v)
  estacionaria : ∃ w : Fin r → ℝ, ∀ i, semilla a q i = Real.exp (lectura a w i)

def Control (a : Fin s → Finset (Fin r)) (q : Fin s → ℝ)
    (z : Fin r → ℝ) (ε : ℝ) : Prop :=
  ∃ (p : Fin s → ℝ) (w : Fin r → ℝ),
    (∀ i, p i = Real.exp (lectura a w i)) ∧ equilibrioEn a univ p univ ∧
    (∀ i, |p i / q i - 1| ≤ ε) ∧
    ∀ e, (a e).card = 4 → p e ≤ ε ∧
      ∃ v : Fin r → ℝ, calibre (a e)ᶜ z v ∧ Equilibra a e v p ε

def LeyUniforme : Prop :=
  ∀ {C c g₀ : ℝ}, 0 < C → 0 < c → 0 < g₀ →
    ∃ (K : ℝ) (N : ℕ), 0 < K ∧ ∀ n : ℕ, N ≤ n → 0 < n →
      ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ}
        {z : Fin r → ℝ} {O : Finset (Fin r)}, r ≤ 6*n →
        Regular a q z O (C/(n:ℝ)) c g₀ → Control a q z (K/(n:ℝ))

def LeyIncremento : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ}
    {z : Fin r → ℝ} {ε : ℝ} {e : Fin s}, Control a q z ε → 0 < q e →
    (a e).card = 4 →
    ∃ A B : ℝ, esAccion a univ univ A ∧ esAccion a (retirados a e)ᶜ (a e)ᶜ B ∧
      PorAtomos ε (q e) (B-A) ∧
      ∀ A' B', esAccion a univ univ A' → esAccion a (retirados a e)ᶜ (a e)ᶜ B' →
        PorAtomos ε (q e) (B'-A')

end
end ReinasMascara
