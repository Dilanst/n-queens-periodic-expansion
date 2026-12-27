import ReinasGanancia.EnunciadosSeccion
import ReinasTaylor.EnunciadosExterior
namespace ReinasGanancia
open ReinasTaylor ReinasExistencia ReinasAnaliticas Set
noncomputable section

def escala (g : Malla) (q : ℤ) (hq : 0 < q) : Malla :=
  ⟨q*g.A,q*g.C,q*g.D,q*g.E,mul_pos hq g.positivo,mul_lt_mul_of_pos_left g.orden hq⟩

def celda (D E i : ℤ) (h : 0 < D) : Malla := ⟨i,i+1,D,E,h,by omega⟩

def LeyEscala : Prop :=
  ∀ (g : Malla) (q : ℤ) (hq : 0 < q), (escala g q hq).iz = g.iz ∧
    (escala g q hq).de = g.de ∧ ∀ f, (escala g q hq).suma f = g.suma f

def LeyDivide : Prop :=
  ∀ (p : ℕ) (g : Malla) (f : ℝ → ℝ),
    (∀ i : ℤ, g.A ≤ i → i < g.C → Piezas p ((celda g.D g.E i g.positivo).suma f)) →
    Piezas p (g.suma f)

/-- Recta racional en las coordenadas del tablero. -/
def Racional (s t : ℝ) : Prop :=
  ∃ a b d : ℤ, 0 < d ∧ s = (a:ℝ)/d ∧ t = (b:ℝ)/d

def RacionalL (L : Seccion) : Prop := Racional L.sx L.tx ∧ Racional L.sy L.ty

def EnTablero (g : Malla) (L : Seccion) : Prop :=
  ∀ z ∈ Icc g.iz g.de, L.sx*z+L.tx ∈ Icc (0:ℝ) 1 ∧ L.sy*z+L.ty ∈ Icc (0:ℝ) 1

def LeyAlinea : Prop :=
  ∀ (g : Malla) (L : Seccion), RacionalL L → EnTablero g L →
    ∀ p : ℕ, ∃ q : ℤ, ∃ hq : 0 < q, ∀ i : ℤ, q*g.A ≤ i → i < q*g.C →
      let c := celda (q*g.D) (q*g.E) i (mul_pos hq g.positivo)
      SeccionLimpia p c.iz c.de L

def LeyCompleta : Prop :=
  ∀ (P : Perfil) (g : Malla) (L : Seccion), Fisico P → RacionalL L → EnTablero g L →
    ∀ p : ℕ, Piezas p (g.suma (densidad P L)) ∧
      ∀ (activo : Bool) (e : ℝ), Piezas p (g.suma (cruce P L activo e))

end
end ReinasGanancia
