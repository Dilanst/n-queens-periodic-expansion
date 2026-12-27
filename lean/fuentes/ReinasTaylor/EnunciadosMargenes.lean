import ReinasTaylor.EnunciadosReciproca
import ReinasTaylor.EnunciadosFisica

namespace ReinasTaylor
open Set
noncomputable section

/-- I es el valor de la integral transversal. Su construcción a partir de
los otros tres campos queda separada de la identidad de margen. -/
def Margen (a b : ℝ) (p : ℕ) (B S U : ℝ) (f I : ℝ → ℝ) (s t σ : ℝ) : Prop :=
  |s| ≤ S ∧ ∃ l r : ℝ, Trazas l r p B I ∧
    Separado l r U (fun x => I x + σ) ∧
    (∀ x ∈ Icc l r, f x = (I x + σ)⁻¹) ∧
    (∀ y ∈ Icc a b, s*y+t ∈ Icc l r)

structure Margenes (p : ℕ) (a b B S U : ℝ) (P I : Perfil) (L : Seccion) : Prop where
  intervalo : a ≤ b
  cota : 0 ≤ B
  escala : 1 ≤ S
  inversa : 0 ≤ U
  fila : Margen a b p B S U P.fila I.fila L.sx L.tx 0
  columna : Margen a b p B S U P.columna I.columna L.sy L.ty 0
  resta : Margen a b p B S U P.resta I.resta (L.sx-L.sy) (L.tx-L.ty) 1
  suma : Margen a b p B S U P.suma I.suma (L.sx+L.sy) (L.tx+L.ty) 1

def LeyMargenes : Prop :=
  ∀ {p : ℕ} {a b B S U : ℝ} {P I : Perfil} {L : Seccion},
    Margenes p a b B S U P I L → Admisible p a b (costeInv (B+1) U p) S P L

end
end ReinasTaylor
