import ReinasEstabilidad.NewtonMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

def LeyInicial : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F →
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 128 ≤ n →
      ∃ y : Tabla n, (∀ i j, p y i j = peso F i j) ∧
        (∀ i, Real.exp (y.r i) = F.fila (medio i)) ∧
        (∀ j, Real.exp (y.c j) = F.columna (medio j)) ∧
        (∀ k, Real.exp (y.d k) = F.resta (nd n k)) ∧
        (∀ k, Real.exp (y.a k) = F.suma (na n k)) ∧
        ∀ x : Tabla n, Exacta x → x.r = x.c →
          Ajuste n (tablaPerfil x) F (C/(n:ℝ)^2) ∧
          (∀ i j, |p x i j - peso F i j| ≤ C/(n:ℝ)^2) ∧
          ∀ i, |levanta y i - levanta x i| ≤ C/(n:ℝ)^2

end
end ReinasEstabilidad
