import ReinasGanancia.EnunciadosNivel

namespace ReinasGanancia
open Set ReinasTaylor

/-- La imagen de la coordenada afín cabe en un intervalo del dominio
que no contiene ningún punto de la malla en su interior. -/
def ArgumentoLimpio (m : ℕ) (a b s t : ℝ) (L R : ℤ) : Prop :=
  ∃ c d : ℝ, (L:ℝ) ≤ c ∧ c ≤ d ∧ d ≤ (R:ℝ) ∧ Limpio m c d ∧
    ∀ z ∈ Icc a b, s*z+t ∈ Icc c d

structure SeccionLimpia (p : ℕ) (a b : ℝ) (L : Seccion) : Prop where
  fila : ArgumentoLimpio (12^p) a b L.sx L.tx 0 1
  columna : ArgumentoLimpio (12^p) a b L.sy L.ty 0 1
  resta : ArgumentoLimpio (12^p) a b (L.sx-L.sy) (L.tx-L.ty) (-1) 1
  suma : ArgumentoLimpio (12^p) a b (L.sx+L.sy) (L.tx+L.ty) 0 2

def LeySuaveTrazas : Prop :=
  ∀ {p : ℕ} {a b B : ℝ} {f : ℝ → ℝ}, Suave a b p B f → Trazas a b p B f

def LeyRestringeSuave : Prop :=
  ∀ {p : ℕ} {a b c d B : ℝ} {f : ℝ → ℝ}, Suave a b p B f →
    a ≤ c → d ≤ b → Suave c d p B f

/-- Una misma constante para todos los subintervalos limpios, incluidos
los degenerados y los que sólo ocupan una parte de la celda. -/
def LeyCotaCampo : Prop :=
  ∀ {m p : ℕ} {L R : ℤ} {f : ℝ → ℝ}, 0 < m → L < R → Campo m p L R f →
    ∃ B : ℝ, 0 ≤ B ∧ ∀ c d : ℝ, (L:ℝ) ≤ c → c ≤ d → d ≤ (R:ℝ) →
      Limpio m c d → Suave c d p B f

def LeySeccionesAdmisibles : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ p : ℕ, ∃ B : ℝ, 0 ≤ B ∧
    ∀ {a b S : ℝ} {L : Seccion}, a ≤ b → |L.sx| ≤ S → |L.sy| ≤ S →
      SeccionLimpia p a b L → Admisible p a b B (max 1 (2*S)) P L

/-- M se fija antes de escoger el intervalo, los desplazamientos,
las pendientes acotadas y el tipo de cruce. -/
def LeySecciones : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ (p : ℕ) (S : ℝ), ∃ M : ℝ,
    ∀ {a b : ℝ} {L : Seccion}, a ≤ b → |L.sx| ≤ S → |L.sy| ≤ S →
      SeccionLimpia p a b L →
      Uniforme p a b M (densidad P L) ∧
        ∀ (activo : Bool) (e : ℝ), Uniforme p a b (M+|e|) (cruce P L activo e)

def LeySeccion : Prop :=
  ∀ {P : Perfil} {p : ℕ} {a b : ℝ} {L : Seccion},
    Fisico P → a ≤ b → SeccionLimpia p a b L → ∃ M : ℝ,
      Uniforme p a b M (densidad P L) ∧
        ∀ (activo : Bool) (e : ℝ), Uniforme p a b (M+|e|) (cruce P L activo e)

end ReinasGanancia
