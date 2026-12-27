import ReinasTaylor.EnunciadosTrazas
import ReinasTaylor.EnunciadosBorde

namespace ReinasTaylor
open Set ReinasExistencia
noncomputable section

def LeyCadenaFuerte : Prop :=
  ∀ {a b B : ℝ} {p : ℕ} {f : ℝ → ℝ}, Suave a b p B f →
    ∃ H : Campos, H 0 = f ∧ (∀ i : ℕ, i < p → Deriva a b (H i) (H (i+1))) ∧
      Lip a b B (H p) ∧ (∀ i : ℕ, i ≤ p → ∀ x ∈ Icc a b, |H i x| ≤ B)

def LeyConstruccion : Prop :=
  ∀ {a b B : ℝ} {p : ℕ} {f : ℝ → ℝ}, a ≤ b → Suave a b p B f →
    ∃ F : Campos, F 0 a = 0 ∧ F 1 = f ∧ Acotado p a b B F

structure Perfil where
  fila : ℝ → ℝ
  columna : ℝ → ℝ
  resta : ℝ → ℝ
  suma : ℝ → ℝ

/-- Coordenadas de una casilla sobre una sección afín, en la variable
que avanza en pasos de 1/n. Un paso fijo en la red se incluye en las pendientes. -/
structure Seccion where
  sx : ℝ
  tx : ℝ
  sy : ℝ
  ty : ℝ

def densidad (P : Perfil) (L : Seccion) (z : ℝ) : ℝ :=
  let x := L.sx*z+L.tx
  let y := L.sy*z+L.ty
  (P.fila x * P.columna y) * (P.resta (x-y) * P.suma (x+y))

/-- La admisibilidad de un cruce se fija en cada pieza.
El escalar e representa el término axial ½ ω(x)ω(y) en las familias elegidas. -/
def cruce (P : Perfil) (L : Seccion) (activo : Bool) (e z : ℝ) : ℝ :=
  (if activo then densidad P L z else 0) + e

def Rama (a b : ℝ) (p : ℕ) (B S : ℝ) (f : ℝ → ℝ) (s t : ℝ) : Prop :=
  |s| ≤ S ∧ ∃ l r : ℝ, Trazas l r p B f ∧ ∀ z ∈ Icc a b, s*z+t ∈ Icc l r

structure Admisible (p : ℕ) (a b B S : ℝ) (P : Perfil) (L : Seccion) : Prop where
  intervalo : a ≤ b
  mayorante : 0 ≤ B
  escala : 1 ≤ S
  fila : Rama a b p B S P.fila L.sx L.tx
  columna : Rama a b p B S P.columna L.sy L.ty
  resta : Rama a b p B S P.resta (L.sx-L.sy) (L.tx-L.ty)
  suma : Rama a b p B S P.suma (L.sx+L.sy) (L.tx+L.ty)

def precio (p : ℕ) (B S : ℝ) : ℝ :=
  let X := S^(p+1)*B
  let Y := 2^(p+1)*X*X
  2^(p+1)*Y*Y

def LeyDensidad : Prop :=
  ∀ {p : ℕ} {a b B S : ℝ} {P : Perfil} {L : Seccion}, Admisible p a b B S P L →
    Suave a b p (precio p B S) (densidad P L)

def LeyCruce : Prop :=
  ∀ {p : ℕ} {a b B S : ℝ} {P : Perfil} {L : Seccion}, Admisible p a b B S P L →
    ∀ (activo : Bool) (e : ℝ), Suave a b p (precio p B S + |e|) (cruce P L activo e)

def Uniforme (p : ℕ) (a b M : ℝ) (f : ℝ → ℝ) : Prop :=
  ∃ F : Campos, F 0 a = 0 ∧ F 1 = f ∧ Acotado p a b M F ∧
    ∀ (n m : ℕ), 0 < n → ∀ t : ℝ, a ≤ t → t + (m:ℝ)/n ≤ b →
      TaylorLocal p n m M (muestras F t n)

def LeyFisica : Prop :=
  ∀ {p : ℕ} {a b B S : ℝ} {P : Perfil} {L : Seccion}, Admisible p a b B S P L →
    Uniforme p a b (precio p B S) (densidad P L) ∧
      ∀ (activo : Bool) (e : ℝ), Uniforme p a b (precio p B S + |e|) (cruce P L activo e)

end
end ReinasTaylor
