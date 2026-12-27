import ReinasOperador.EnunciadosDominio
import ReinasOperador.EnunciadosHilbert
import ReinasGanancia.EnunciadosInversaEstable

namespace ReinasOperador
open ReinasTaylor ReinasGanancia Set
noncomputable section

def cortesPar (x y : Linea) (j : Fin 6) := bordesH x j ∪ bordesH y j
def precioHJ (M T : ℝ) := 2*M*(T + M + 390*M*T)

variable {E : Type} [AddCommGroup E] [Module ℝ E]
def parHJ (N : Nucleo Linea E) (x y : Linea) (j : Fin 6) (z : ℝ) : ℝ :=
  N.H x (j,z) * N.J (j,z) y

def DatosHJ (N : Nucleo Linea E) (M T : ℝ) : Prop :=
  0 ≤ M ∧ 0 ≤ T ∧ (∀ x y, |N.J x y| ≤ T) ∧
  ∀ x y : Linea, (∀ j, (cortesPar x y j).card ≤ 4) ∧
    PorDominio (cortesPar x y) (parHJ N x y) (precioHJ M T) ∧
    ∀ j z, |parHJ N x y j z| ≤ M*T

def LeyParHJ : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (N : Nucleo Linea E)
    {R : (Linea → ℝ) → E → Prop} {P : Perfil} {δ M B : ℝ},
    N.H = Hfis P → ControlH P M → 0 < δ → 0 ≤ B →
    EstimaHilbert N R δ M B →
    (∀ i s t, Dom i s → Dom i t → VariacionL1 N R (i,s) (i,t) (390*M*|t-s|)) →
    DatosHJ N M (costeHilbert δ M B)

def costeHJ (M T : ℝ) := 12 * precioHJ M T + 2*50*(M*T)

def MediaHJ (N : Nucleo Linea E) (n : ℕ) : Prop :=
  ∀ x y, IntegracionHojas n (parHJ N x y) (N.q (N.c x) (-(N.L (N.c y))))

def LeyMallaHJ : Prop :=
  ∀ {E : Type} [AddCommGroup E] [Module ℝ E] (N : Nucleo Linea E)
    {R : (Linea → ℝ) → E → Prop} {M T : ℝ} (n : ℕ) (hn : 0 < n),
    Secciones N R → DatosHJ N M T → MediaHJ N n →
    MallaInv (muestraInv (lineaFis (hn:=hn)) N.H) (muestraInv (lineaFis (hn:=hn)) N.J)
      (1/(n:ℝ)) T (costeHJ M T)

end
end ReinasOperador
