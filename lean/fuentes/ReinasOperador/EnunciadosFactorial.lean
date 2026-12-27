import ReinasExistencia.Base
import Mathlib.Data.Fintype.Perm

namespace ReinasOperador
open Finset
noncomputable section

/-- Una vez fijados h índices distintos en cada eje, las biyecciones
de los índices libres se enumeran mediante permutaciones de M-h elementos. -/
def fondo (M h : ℕ) : ℝ :=
  ∑ _ : Equiv.Perm (Fin (M-h)), Real.exp M / (M:ℝ)^(M-h)

def insercion (h : ℕ) (u : ℝ) : ℝ :=
  ∏ i ∈ range h, (1 - (i:ℝ)*u)⁻¹

def LeyFondo : Prop :=
  ∀ M h : ℕ, fondo M h = Real.exp M * ((M-h).factorial:ℝ) / (M:ℝ)^(M-h)

def LeyFactorial : Prop :=
  ∀ {M h : ℕ}, h ≤ M → fondo M h / fondo M 0 = insercion h (1/(M:ℝ))

/-- La recurrencia triangular fija cada coeficiente de b_h.
El paso h a h+1 corresponde a multiplicar por la serie de 1/(1-hu). -/
def coefIns : ℕ → ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ)
    (fun k => if k = 0 then 1 else 0)
    (fun h prev => Nat.rec (motive := fun _ => ℝ) 1
      (fun k menor => prev (k+1) + (h:ℝ)*menor))

def LeyCoefIns : Prop :=
  (∀ h, coefIns h 0 = 1) ∧ (∀ k, coefIns 0 (k+1) = 0) ∧
  (∀ h k, coefIns (h+1) (k+1) = coefIns h (k+1) + (h:ℝ)*coefIns (h+1) k) ∧
  ∀ h k, 0 ≤ coefIns h k

/-- Coeficiente k de (1-hu) T_h. La marca incluye el término de contacto. -/
def marca (T : ℕ → ℕ → ℝ) (h : ℕ) : ℕ → ℝ
  | 0 => T h 0
  | k+1 => T h (k+1) - (h:ℝ)*T h k

/-- La hipótesis es la integración por partes formal de las dos variables
colectivas. El resultado es la identidad sin dividir por la serie libre. -/
def LeyMarca : Prop :=
  ∀ (T : ℕ → ℕ → ℝ), (∀ h k, marca T (h+1) k = T h k) →
    ∀ h k, marca T h k = ∑ i ∈ range (k+1), coefIns h i * T 0 (k-i)

/-- Suma de los índices de los factores y truncación en grados menores que k. -/
def pesoIns (h : ℕ) : ℝ := ∑ i ∈ range h, (i:ℝ)
def corteIns (h k : ℕ) (u : ℝ) : ℝ := ∑ i ∈ range k, coefIns h i * u^i
def restoIns (h k : ℕ) (u : ℝ) : ℝ := insercion h u - corteIns h k u

def LeyPasoResto : Prop :=
  ∀ (h k : ℕ) (u : ℝ), (h:ℝ)*u < 1 →
    restoIns (h+1) (k+1) u = restoIns h (k+1) u + ((h:ℝ)*u) * restoIns (h+1) k u

def LeyRestoIns : Prop :=
  ∀ (k h : ℕ) {u : ℝ}, 0 ≤ u → pesoIns h*u < 1 →
    0 ≤ restoIns h k u ∧ restoIns h k u ≤ insercion h u * (pesoIns h*u)^k

/-- Uniforme en h, M y J. El intervalo permitido llega al orden raíz de M.
La constante es independiente de J y no se impone un máximo al truncamiento. -/
def LeyFactorialUniforme : Prop :=
  ∀ {h M : ℕ}, 0 < M → h ≤ M → 2*pesoIns h ≤ (M:ℝ) → ∀ J : ℕ,
    let u := 1/(M:ℝ)
    |fondo M h / fondo M 0 - corteIns h (J+1) u| ≤ 2 * (pesoIns h*u)^(J+1)

end
end ReinasOperador
