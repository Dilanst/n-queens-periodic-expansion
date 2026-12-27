import ReinasGanancia.EnunciadosInversaMalla
import ReinasTaylor.EnunciadosIntegral

namespace ReinasGanancia
open ReinasTaylor Finset Set
noncomputable section

/-- Cada celda tiene peso h, también una oblicua de ancho 2h y densidad
1/2. Se registran medias s por celda y z en las omitidas. En una celda
regular se usa la variable normalizada en [0,1] y se admite cualquier
punto de muestra. En las que tocan cortes se acotan por separado el valor
prescrito y la media, sin imponer continuidad a través de una cara. -/
def CeldasInv {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → ℝ) (q h L B r : ℝ) : Prop :=
  ∃ (malas : Finset ι) (m : ℕ) (s : ι → ℝ) (z : Fin m → ℝ),
    (malas.card:ℝ) + (m:ℝ) ≤ r ∧
    q = h * ((∑ i, s i) + ∑ j, z j) ∧
    (∀ j, |z j| ≤ B) ∧
    (∀ i ∈ malas, |v i| ≤ B ∧ |s i| ≤ B) ∧
    ∀ i ∉ malas, ∃ (g : ℝ → ℝ) (t : ℝ), t ∈ Icc (0:ℝ) 1 ∧ v i = g t ∧
      Integral g (s i) ∧ Lip 0 1 (2*h*L) g

def LeyCuadraturaInv : Prop :=
  ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {v : ι → ℝ} {q h L B r : ℝ},
    0 < h → (Fintype.card ι:ℝ) * h ≤ 6 → 0 ≤ L → 0 ≤ B → CeldasInv v q h L B r →
    |h * (∑ i, v i) - q| ≤ (12*L + 2*r*B)*h

def LeyMallaCeldas : Prop :=
  ∀ {ι α E : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup E] [Module ℝ E]
    (N : Nucleo α E) {R : (α → ℝ) → E → Prop} (e : ι → α) {h M L B r : ℝ},
    Secciones N R → 0 < h → (Fintype.card ι:ℝ) * h ≤ 6 →
    0 ≤ M → 0 ≤ L → 0 ≤ B → 0 ≤ r →
    (∀ i j, |N.J (e i) (e j)| ≤ M) →
    (∀ i j, CeldasInv (fun k => N.H (e i) (e k) * N.J (e k) (e j))
      (N.q (N.c (e i)) (-(N.L (N.c (e j))))) h L B r) →
    MallaInv (muestraInv e N.H) (muestraInv e N.J) h M (12*L + 2*r*B)

end
end ReinasGanancia
