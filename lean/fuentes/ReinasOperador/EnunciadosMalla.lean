import ReinasOperador.EnunciadosMedida
import ReinasOperador.EnunciadosProducto
import ReinasOperador.EnunciadosIntegracionReal

namespace ReinasOperador
open Set ReinasGanancia ReinasTaylor MeasureTheory
noncomputable section

/-- Representación concreta de las secciones para la medida de las seis hojas. -/
structure DatosL2 {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : Perfil) (c : Linea → E) (K : E →L[ℝ] E) (R : (Linea → ℝ) → E → Prop) (δ : ℝ) : Prop where
  pos : 0 < δ
  energia : ∀ u : E, δ * ‖u‖^2 ≤ innerₗ E (u + K u) u
  adj : ∀ u v, innerₗ E (K u) v = innerₗ E u (K v)
  resta : ∀ f g u v, R f u → R g v → R (fun x => f x - g x) (u-v)
  fila : ∀ y, R (fun x => Hfis P x y) (c y)
  accion : ∀ v, R (fun x => innerₗ E (c x) v) (K v)
  integrable : ∀ x, Integrable (fun y => Hfis P y x) tab
  par : ∀ x f v, R f v → Integrable (fun y => Hfis P y x * f y) tab ∧
    innerₗ E (c x) v = ∫ y, Hfis P y x * f y ∂tab

def LeyMediaHJ : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (N : Nucleo Linea E)
    {R : (Linea → ℝ) → E → Prop}, Secciones N R → Empareja N R tab →
    ∀ n : ℕ, 0 < n → MediaHJ N n

def LeyMallaFisica : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {P : Perfil} {c : Linea → E} {K : E →L[ℝ] E} {R : (Linea → ℝ) → E → Prop} {δ : ℝ},
    Fisico P → DatosL2 P c K R δ →
    ∃ (N : Nucleo Linea E) (M : ℝ), N.H = Hfis P ∧ N.c = c ∧ N.q = innerₗ E ∧
      N.K = K.toLinearMap ∧ ControlH P M ∧
      let T := costeHilbert δ M (3*M)
      ∀ (n : ℕ) (hn : 0 < n),
        MallaInv (muestraInv (lineaFis (hn:=hn)) N.H) (muestraInv (lineaFis (hn:=hn)) N.J)
          (1/(n:ℝ)) T (costeHJ M T)

end
end ReinasOperador
