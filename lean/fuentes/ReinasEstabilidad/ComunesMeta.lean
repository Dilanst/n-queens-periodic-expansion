import ReinasEstabilidad.MixtaMeta
import ReinasEstabilidad.NexoMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

open ReinasOperador ReinasL2

/-- Se eligen las constantes antes de conocer la red y sus extremos.
La misma matriz X funciona para todos los factores del producto. -/
def LeyFactoresFisicos : Prop :=
  ∀ {F : Perfil} (hf : Fisico F), Normal F →
  ∃ (N : Nucleo Linea Espacio), N.H = Hfis F ∧ N.c = columnas F ∧
    N.q = innerₗ Espacio ∧ N.K = (operador hf).toLinearMap ∧
    ∀ k q : ℕ, q ≤ 2^k → ∀ B : ℝ, 0 ≤ B →
    ∃ (U D R : ℝ) (m : ℕ), 0 ≤ U ∧ 0 ≤ D ∧ 0 ≤ R ∧ 128 ≤ m ∧
      ∀ n ≥ m, ∀ hn : 0 < n, ∀ Y, Trayecto F n Y →
        ∀ x : Tabla n, Exacta x → x.r = x.c →
        let h := 1/(n:ℝ)
        let W := mallaPesos hn (p x)
        let G := mallaPesos hn (nodosNewton F Y k q)
        let J := muestraInv (lineaFis (hn:=hn)) N.J
        ∃ X, X * pasoInv h W = 1 ∧ pasoInv h W * X = 1 ∧
          (∀ i j, FactorMixto n q U D R (p x i j) (aprox Y k i j)) ∧
          ∀ E, Entradas E B → ∀ i j,
            FactorMixto n q U D R ((pasoInv h E - X) i j / h)
              (sumaCampo h E G J (listaCampo q) i j)

end
end ReinasEstabilidad
