import ReinasEnergia.Energia

namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2
noncomputable section
open scoped Classical

variable {n : ℕ}

/-- El par de líneas fija una sola casilla, con independencia de los
pesos, del perfil o del orden de la expansión. En geoMapa la primera
posición es la línea interior, por eso se invierten los índices. -/
def soporteCruce (hn : 0 < n) (u v : Etiqueta n hn) (h : activoGeo (v,u)) : ParGeo n :=
  Classical.choose (geoTodos hn (v,u) h)

def mallaPesos (hn : 0 < n) (r : Fin n → Fin n → ℝ) :
    Matrix (Etiqueta n hn) (Etiqueta n hn) ℝ :=
  Matrix.of fun u v =>
    (if h : activoGeo (v,u) then
       let q := soporteCruce hn u v h
       r q.1 q.2.1
     else 0) + proy (hojaFis u) (hojaFis v)

/-- Aunque las dimensiones sean distintas, no se pierde constante en
ninguna de las dos direcciones de la comparación uniforme. -/
def LeyPesosEntradas : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (r t : Fin n → Fin n → ℝ) {c : ℝ}, 0 ≤ c →
    (Entradas (mallaPesos hn r - mallaPesos hn t) c ↔ ∀ i j, |r i j - t i j| ≤ c)

def LeyPesosPerfil : Prop :=
  ∀ {n : ℕ} (hn : 0 < n) (P : Perfil),
    mallaPesos hn (peso P) = muestraInv (lineaFis (hn:=hn)) (Hfis P)

/-- El umbral depende de a y e, no de las matrices r y t ni de p.
Los dos controles se piden únicamente sobre las casillas del cuadrado. -/
def LeyInversaCasillas : Prop :=
  ∀ {P : Perfil} (hp : Fisico P), ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∃ (N : Nucleo Linea Espacio) (M : ℝ), N.H = Hfis P ∧ N.c = columnas P ∧ N.q = innerₗ Espacio ∧
      N.K = (operador hp).toLinearMap ∧ ControlH P M ∧
      let T := costeHilbert δ M (3*M)
      let C := costeHJ M T
      ∀ a e : ℝ, 0 ≤ a → 0 ≤ e → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ hn : 0 < n,
        let J := muestraInv (lineaFis (hn:=hn)) N.J
        let h := 1/(n:ℝ)
        ∀ (r t : Fin n → Fin n → ℝ) (p : ℕ),
          (∀ i j, |r i j - peso P i j| ≤ a*h^2) →
          (∀ i j, |r i j - t i j| ≤ e*h^(p+1)) →
          (p = 0 → t = peso P) →
          Conclusion J (mallaPesos hn r) (mallaPesos hn t) h T C a e p

end
end ReinasEnergia
