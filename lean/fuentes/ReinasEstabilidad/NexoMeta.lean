import ReinasEstabilidad.PulsoMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

open ReinasOperador ReinasL2

def nodosNewton (F : Perfil) (Y : ℕ → Indice n → ℝ) (k q : ℕ) : Fin n → Fin n → ℝ :=
  if q = 0 then peso F else aprox Y k

/-- El límite de entrada B se aplica a cualquier matriz exterior E.
La misma inversa X sirve para todos los extremos y todas las matrices E. -/
def JuntaInversa {ι : Type} [Fintype ι] [DecidableEq ι]
    (n q : ℕ) (B D R : ℝ) (W G J : Matrix ι ι ℝ) : Prop :=
  let h := 1/(n:ℝ)
  ∃ X : Matrix ι ι ℝ, X * pasoInv h W = 1 ∧ pasoInv h W * X = 1 ∧
    ∀ E : Matrix ι ι ℝ, Entradas E B → ∀ i j : ι,
      Nonempty (Enlace n q D R ((pasoInv h E - X) i j / h)
        (sumaCampo h E G J (listaCampo q) i j))

def LeyNexo : Prop :=
  ∀ {F : Perfil} (hf : Fisico F), Normal F →
  ∃ (N : Nucleo Linea Espacio), N.H = Hfis F ∧ N.c = columnas F ∧
    N.q = innerₗ Espacio ∧ N.K = (operador hf).toLinearMap ∧
    ∀ k q : ℕ, q ≤ 2^k → ∀ B : ℝ, 0 ≤ B →
    ∃ (D R : ℝ) (m : ℕ), 0 ≤ D ∧ 0 ≤ R ∧ 128 ≤ m ∧
      ∀ n ≥ m, ∀ hn : 0 < n, ∀ Y, Trayecto F n Y →
        ∀ x : Tabla n, Exacta x → x.r = x.c →
        JuntaInversa n q B D R (mallaPesos hn (p x)) (mallaPesos hn (nodosNewton F Y k q))
          (muestraInv (lineaFis (hn:=hn)) N.J)

end
end ReinasEstabilidad
