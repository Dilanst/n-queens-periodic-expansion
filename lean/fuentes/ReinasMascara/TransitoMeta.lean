import ReinasMascara.CajaMeta
import ReinasMascara.BetheMeta
import ReinasMascara.HijaMeta
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
  {x : Fin s → ℝ} {v g : Fin r → ℝ} {δ γ : ℝ}

def precio (C γ : ℝ) := 3*C + 4*Real.exp 1 * constante (3*C) (γ/2)
def tope (C γ : ℝ) := max (max (2*C) (precio C γ)) (constante (8*C) (γ/4))

def dominio (C γ : ℝ) (n : ℕ) : Prop :=
  0 < n ∧ C/(n:ℝ) ≤ 1/6 ∧ 32*(C/(n:ℝ)) ≤ γ/4 ∧
  6144*(3*C)^2 < (n:ℝ)*(γ/2)^2 ∧ 6144*(8*C)^2 < (n:ℝ)*(γ/4)^2 ∧
  4 * (constante (3*C) (γ/2) / (n:ℝ)) ≤ 1 ∧ precio C γ / (n:ℝ) ≤ 1/2

def proporcional (x q : Fin s → ℝ) (δ : ℝ) : Prop :=
  ∀ i, (1-3*δ)*q i ≤ x i ∧ x i ≤ q i

def LeyPesos : Prop :=
  ∀ {r s n : ℕ} {a : Fin s → Finset (Fin r)} {x q : Fin s → ℝ}
    {g : Fin r → ℝ} {C γ : ℝ}, r ≤ 6*n → 0 < C → 0 < γ → dominio C γ n →
    Banda a univ univ q g (C/(n:ℝ)) γ → equilibrioEn a univ q univ →
    proporcional x q (C/(n:ℝ)) →
    ∃ u : Fin r → ℝ, calibre univ g u ∧ (∀ j, |u j| ≤ constante (3*C) (γ/2) / (n:ℝ)) ∧
      let p := cambia a x u
      equilibrioEn a univ p univ ∧ Banda a univ univ p g (2*(C/(n:ℝ))) (γ/2) ∧
      (∀ i, q i / 2 ≤ p i ∧ p i ≤ 2*q i) ∧
      ∀ i, 0 < q i → |p i / q i - 1| ≤ precio C γ / (n:ℝ)

def LeyHolgura : Prop :=
  ∀ {r s n : ℕ} {a : Fin s → Finset (Fin r)} {p : Fin s → ℝ}
    {g : Fin r → ℝ} {C γ : ℝ} {e : Fin s}, r ≤ 6*n → 0 < C → 0 < γ → dominio C γ n →
    Banda a univ univ p g (2*(C/(n:ℝ))) (γ/2) → equilibrioEn a univ p univ →
    (a e).card = 4 →
    ∃ v : Fin r → ℝ, calibre (a e)ᶜ g v ∧ (∀ j, |v j| ≤ constante (8*C) (γ/4) / (n:ℝ)) ∧
      equilibrioEn a (retirados a e)ᶜ (cambia a p v) (a e)ᶜ

def LeyUmbral : Prop :=
  ∀ {C γ : ℝ}, 0 < C → 0 < γ → ∃ N : ℕ, ∀ n ≥ N, dominio C γ n

end
end ReinasMascara
