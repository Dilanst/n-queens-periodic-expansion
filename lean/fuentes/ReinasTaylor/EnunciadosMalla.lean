import ReinasTaylor.EnunciadosCentro
import ReinasTaylor.EnunciadosFisica
import ReinasExistencia.EnunciadosFases

namespace ReinasTaylor
open ReinasExistencia ReinasAnaliticas Finset
noncomputable section

/-- Malla de puntos (i+E/D)/n en el intervalo abierto (A/D,C/D).
El primer índice se incluye. El índice de salida se excluye. -/
structure Malla where
  A : ℤ
  C : ℤ
  D : ℤ
  E : ℤ
  positivo : 0 < D
  orden : A < C

namespace Malla
def iz (g : Malla) : ℝ := (g.A:ℝ)/g.D
def de (g : Malla) : ℝ := (g.C:ℝ)/g.D
def ini (g : Malla) (n : ℕ) : ℤ := (g.A*n-g.E)/g.D+1
def fin (g : Malla) (n : ℕ) : ℤ := (g.C*n-g.E-1)/g.D+1
def cuenta (g : Malla) (n : ℕ) := (g.fin n - g.ini n).toNat
def z (g : Malla) (n : ℕ) : ℝ :=
  ((g.D - (g.A*n-g.E)%g.D : ℤ) : ℝ)/g.D
def z' (g : Malla) (n : ℕ) : ℝ :=
  ((g.D-1 - (g.C*n-g.E-1)%g.D : ℤ) : ℝ)/g.D
def inicio (g : Malla) (n : ℕ) : ℝ := ((g.ini n:ℝ)+(g.E:ℝ)/g.D)/n
def suma (g : Malla) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ i ∈ range (g.cuenta n), f (g.inicio n+(i:ℝ)/n)) / (n:ℝ)
def coef (g : Malla) (F : Campos) (w : ℕ → ℝ) (s n : ℕ) : ℝ :=
  extremo F w g.de (g.z' n) s - extremo F w g.iz (g.z n) s
end Malla

def LeyIndices : Prop :=
  ∀ (g : Malla) (n : ℕ) (i : ℤ), 0 < n →
    (g.A*n < i*g.D+g.E ∧ i*g.D+g.E < g.C*n ↔
      ∃ k : ℕ, k < g.cuenta n ∧ i = g.ini n + k)

def LeyDatosRed : Prop :=
  ∀ g : Malla, g.iz ≤ g.de ∧ Periodo g.z g.D.toNat ∧ Periodo g.z' g.D.toNat ∧
    ∀ n : ℕ, 0 < n →
      g.inicio n = g.iz + g.z n / n ∧
      g.inicio n + (g.cuenta n:ℝ)/n = g.de + g.z' n / n ∧
      0 ≤ g.z n ∧ g.z n ≤ 1 ∧ 0 ≤ g.z' n ∧ g.z' n ≤ 1

def LeyFija : Prop :=
  ∀ (g : Malla) {p : ℕ} {M : ℝ} {F : Campos} {w : ℕ → ℝ},
    Acotado p g.iz g.de M F → PesosEuler p w → 1 ≤ p →
    (∀ s, Periodo (g.coef F w s) g.D.toNat) ∧
    ∀ n : ℕ, 0 < n →
      |g.suma (F 1) n - sumaMalla (g.coef F w) p n| ≤
        (g.de-g.iz+2)*carga p w*M / (n:ℝ)^(p+1)

def Expansion (g : Malla) (f : ℝ → ℝ) : Prop :=
  ∃ A, (∀ s, Periodo (A s) g.D.toNat) ∧ ∀ p, Corte (g.suma f) A p

def LeyPieza : Prop :=
  ∀ (g : Malla) (f : ℝ → ℝ), (∀ p, ∃ M, Uniforme p g.iz g.de M f) →
    Expansion g f

def LeyPerfil : Prop :=
  ∀ (g : Malla) (P : Perfil) (L : Seccion),
    (∀ p, ∃ B S, Admisible p g.iz g.de B S P L) →
    Expansion g (densidad P L) ∧ ∀ (activo : Bool) (e : ℝ), Expansion g (cruce P L activo e)

end
end ReinasTaylor
