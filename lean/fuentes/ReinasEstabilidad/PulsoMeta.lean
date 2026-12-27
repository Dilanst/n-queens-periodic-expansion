import ReinasEstabilidad.TrayectoMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

def pulso (A C : ℝ) (n k : ℕ) : ℝ :=
    (C*A/(n:ℝ))^(2^k : ℕ) / (C*(n:ℝ))

/-- Un solo tamaño de entrada para toda la iteración, sin elegirlo de nuevo con k. -/
def LeyPulso : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F →
    ∃ (A C : ℝ) (N : ℕ), 0 < A ∧ 0 < C ∧ 128 ≤ N ∧
    ∀ n ≥ N, ∀ Y, Trayecto F n Y →
      ∀ x : Tabla n, Exacta x → x.r = x.c →
      ∀ k, pulso A C n k ≤ ((1:ℝ)/2)^(2^k : ℕ) ∧
       (∀ i, |Y k i - levanta x i| ≤ pulso A C n k) ∧
       ∀ i j, |p x i j - aprox Y k i j| ≤ alto*Real.exp 1*pulso A C n k

def LeyOrdenCorto : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F →
    ∃ (N : ℕ), 128 ≤ N ∧ ∀ k : ℕ, ∃ E : ℝ, 0 < E ∧
    ∀ n ≥ N, ∀ Y, Trayecto F n Y →
      ∀ x : Tabla n, Exacta x → x.r = x.c →
      ∀ q : ℕ, q ≤ 2^k → ∀ i j,
        |p x i j - aprox Y k i j| ≤ E*(1/(n:ℝ))^(q+1)

open ReinasOperador ReinasL2
def LeyPropagadorCorto : Prop :=
  ∀ {F : Perfil} (hp : Fisico F), Normal F → ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∃ (N : Nucleo Linea Espacio) (M : ℝ), N.H = Hfis F ∧ N.c = columnas F ∧
      N.q = innerₗ Espacio ∧ N.K = (operador hp).toLinearMap ∧ ControlH F M ∧
      let T := costeHilbert δ M (3*M)
      let C := costeHJ M T
      ∃ a : ℝ, 0 ≤ a ∧ PorPerfil F N T C a ∧
      ∀ k : ℕ, ∃ (e : ℝ) (n₀ : ℕ), 0 < e ∧ 128 ≤ n₀ ∧
       ∀ n ≥ n₀, ∀ hn : 0 < n, ∀ Y, Trayecto F n Y →
       ∀ x : Tabla n, Exacta x → x.r = x.c →
       ∀ q : ℕ, 1 ≤ q → q ≤ 2^k → ConclusionExacta N T C a e hn x (aprox Y k) q

end
end ReinasEstabilidad
