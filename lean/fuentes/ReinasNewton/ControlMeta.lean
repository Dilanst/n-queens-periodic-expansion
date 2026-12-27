import ReinasNewton.FranjaMeta
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

/-- El umbral es común. Al factorizar la potencia de n, la constante
multiplicativa puede crecer con el orden. Sustituye a LeyCambio. -/
def LeyControlD : Prop :=
  ∀ {F : Perfil} {Y : Caminos}, Fisico F → Normal F → valida F Y →
    ∃ N : ℕ, 128 ≤ N ∧ ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (b : CorteD) (n : ℕ), N ≤ n →
      cambio b Y (k+1) n - respuesta b Y n ∈
        Set.Icc (0:ℝ) (C/(n:ℝ)^(2*((2^k : ℕ)+1)))

end
end ReinasNewton
