import ReinasOperador.EnunciadosMalla
import ReinasOperador.EnunciadosCampo

namespace ReinasOperador
open ReinasTaylor ReinasGanancia
noncomputable section

variable {ι : Type} [Fintype ι] [DecidableEq ι]
def LeyFilasPaso : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H F : Matrix ι ι ℝ} {h a : ℝ},
    0 < h → (Fintype.card ι:ℝ) * h ≤ 6 → 0 ≤ a → Entradas (F-H) (a*h^2) →
    Filas (pasoInv h F - pasoInv h H) (6*a*h^2)

def LeyCercania : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H F G : Matrix ι ι ℝ} {h a e : ℝ} {p : ℕ},
    0 < h → h ≤ 1 → 0 ≤ a → 0 ≤ e → Entradas (F-H) (a*h^2) →
    Entradas (F-G) (e*h^(p+1)) → (1 ≤ p ∨ G = H) →
    Entradas (F-H) ((a+e)*h^2) ∧ Entradas (G-H) ((a+e)*h^2) ∧
    Entradas (pasoInv h F - pasoInv h G) (e*h^(p+2))

def costeCampo (T C a e : ℝ) (p : ℕ) : ℝ :=
  2*costeD T * (costeT T C (6*(a+e)) * (6*costeT T C (6*(a+e)))^p + e * (2*costeD T))

def Conclusion (J F G : Matrix ι ι ℝ) (h T C a e : ℝ) (p : ℕ) : Prop :=
  ∃ X : Matrix ι ι ℝ, X * pasoInv h F = 1 ∧ pasoInv h F * X = 1 ∧
    Filas X (2*costeD T) ∧ ∀ (E : Matrix ι ι ℝ) (i j : ι),
      |(pasoInv h E - X) i j / h - campo h E G J p i j| ≤ costeCampo T C a e p * h^(p+1)

def LeyTransferir : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {H J F G : Matrix ι ι ℝ} {h T C a e : ℝ} {p : ℕ},
    MallaInv H J h T C → h ≤ 1 → 0 ≤ a → 0 ≤ e → 6*costeT T C (6*(a+e))*h ≤ 1/2 →
    Entradas (F-H) (a*h^2) → Entradas (F-G) (e*h^(p+1)) → (1 ≤ p ∨ G = H) →
    Conclusion J F G h T C a e p

def Muestreo (H J : Matrix ι ι ℝ) (h T C : ℝ) : Prop :=
  ∀ p : ℕ, Conclusion J H H h T C 0 0 p

/-- La misma inversa continua y los mismos costes para todos los órdenes.
El umbral de tamaño depende de las dos constantes de las entradas. -/
def LeyReglaFisica : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Perfil} {c : Linea → E} {K : E →L[ℝ] E} {R : (Linea → ℝ) → E → Prop} {δ : ℝ},
    Fisico P → DatosL2 P c K R δ →
    ∃ (N : Nucleo Linea E) (M : ℝ), N.H = Hfis P ∧ N.c = c ∧ N.q = innerₗ E ∧
      N.K = K.toLinearMap ∧ ControlH P M ∧
      let T := costeHilbert δ M (3*M)
      let C := costeHJ M T
      (∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ hn : 0 < n,
        Muestreo (muestraInv (lineaFis (hn:=hn)) (Hfis P)) (muestraInv (lineaFis (hn:=hn)) N.J)
          (1/(n:ℝ)) T C) ∧
      ∀ a e : ℝ, 0 ≤ a → 0 ≤ e → ∃ n₀ : ℕ, ∀ (n : ℕ), n₀ ≤ n → ∀ hn : 0 < n,
        let H := muestraInv (lineaFis (hn:=hn)) (Hfis P)
        let J := muestraInv (lineaFis (hn:=hn)) N.J
        let h := 1/(n:ℝ)
        ∀ (F G : Matrix (Etiqueta n hn) (Etiqueta n hn) ℝ) (p : ℕ),
          Entradas (F-H) (a*h^2) → Entradas (F-G) (e*h^(p+1)) → (1 ≤ p ∨ G = H) →
          Conclusion J F G h T C a e p

end
end ReinasOperador
