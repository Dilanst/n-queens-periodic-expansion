import ReinasTaylor.EnunciadosExterior
namespace ReinasTaylor
open ReinasExistencia ReinasAnaliticas

def LeyIntegrales : Prop :=
  ∀ (g : Malla) (P : Perfil) (L : Seccion),
    (∀ p, ∃ B S U I, Margenes p g.iz g.de B S U P I L) →
    Expansion g (densidad P L) ∧
      ∀ (activo : Bool) (e : ℝ), Expansion g (cruce P L activo e)

/-- Certificado finito con un solo orden de regularidad. -/
def LeyCotaFisica : Prop :=
  ∀ (g : Malla) {p : ℕ} {B S U : ℝ} {P I : Perfil} {L : Seccion},
    Margenes p g.iz g.de B S U P I L → 1 ≤ p →
    ∀ (activo : Bool) (e : ℝ), ∃ A,
      (∀ s : ℕ, Periodo (A s) g.D.toNat) ∧
      ∃ w, PesosEuler p w ∧ ∀ n : ℕ, 0 < n →
        |g.suma (cruce P L activo e) n - sumaMalla A p n| ≤
          (g.de-g.iz+2)*carga p w*(precio p (costeInv (B+1) U p) S + |e|)/(n:ℝ)^(p+1)

end ReinasTaylor
