import ReinasTaylor.EnunciadosMalla
import ReinasTaylor.EnunciadosMargenes
import ReinasExistencia.EnunciadosEnteros

namespace ReinasTaylor
open ReinasExistencia Finset
noncomputable section

def LeyEq : Prop :=
  ∀ {p : ℕ} {a b B S U : ℝ} {P I : Perfil} {L : Seccion},
    Margenes p a b B S U P I L →
    Uniforme p a b (precio p (costeInv (B+1) U p) S) (densidad P L) ∧
      ∀ (activo : Bool) (e : ℝ),
       Uniforme p a b (precio p (costeInv (B+1) U p) S + |e|) (cruce P L activo e)

variable {ι : ℕ → Type}

def coefExterior (g : ∀ n, ι n → Malla) (F : ∀ n, ι n → Campos) (w : ℕ → ℝ)
    (s n : ℕ) (i : ι n) : ℝ := (g n i).coef (F n i) w s n
def valorExterior (g : ∀ n, ι n → Malla) (f : ∀ n, ι n → ℝ → ℝ)
    (n : ℕ) (i : ι n) : ℝ := (g n i).suma (f n i) n

/-- Ni D, ni la forma de las fibras, ni el número de ellas se fijan.
La uniformidad procede de la longitud y la regularidad en la coordenada de malla. -/
def LeyExterior : Prop :=
  ∀ {ι : ℕ → Type} (S : ∀ n, Finset (ι n)) (g : ∀ n, ι n → Malla)
    (f : ∀ n, ι n → ℝ → ℝ) (d p N : ℕ) (L B M : ℝ) (w : ℕ → ℝ),
    1 ≤ p → PesosEuler p w → 0 ≤ L → 0 ≤ B → 0 ≤ M →
    (∀ n ≥ N, 0 < n → ((S n).card:ℝ) ≤ L*(n:ℝ)^d) →
    (∀ n ≥ N, 0 < n → ∀ i ∈ S n, (g n i).de - (g n i).iz ≤ B ∧
      Uniforme p (g n i).iz (g n i).de M (f n i)) →
    ∃ F : ∀ n, ι n → Campos,
      (∀ n ≥ N, 0 < n → ∀ i ∈ S n, F n i 0 (g n i).iz = 0 ∧
        F n i 1 = f n i ∧ Acotado p (g n i).iz (g n i).de M (F n i)) ∧
      (∀ n ≥ N, 0 < n →
       |normalizada S d (valorExterior g f) n -
        sumaMalla (fun s => normalizada S d (coefExterior g F w s)) p n| ≤
         L*((B+2)*carga p w*M)/(n:ℝ)^(p+1)) ∧
      ((∀ s : ℕ, s ≤ p → Arbol d (p-s) (normalizada S d (coefExterior g F w s))) →
        Arbol (d+1) p (normalizada S d (valorExterior g f)))

/-- Admite un reparto diferente a cada precisión. Las repeticiones son
sumandos, no un cociente por igualdad de sus valores. -/
inductive Piezas (p : ℕ) : (ℕ → ℝ) → Prop where
  | tramo (g : Malla) (f : ℝ → ℝ) (M : ℝ) (h : Uniforme (p+1) g.iz g.de M f) :
      Piezas p (g.suma f)
  | punto (f : ℕ → ℝ) (h : Ciclica f) : Piezas p (fun n => f n / n)
  | suma {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (h : ∀ i ∈ s, Piezas p (f i)) :
      Piezas p (fun n => ∑ i ∈ s, f i n)

def LeyPiezas : Prop :=
  ∀ {p : ℕ} {f : ℕ → ℝ}, Piezas p f → ∃ A, Corte f A p

def LeyReduccionPerfil : Prop :=
  ∀ (motor : Motor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ), Raiz motor ℓ u → Rutas motor →
    (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Piezas p (u j)) →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ ∃! c, SerieZ (ReinasAnaliticas.residuoLog Q ℓ) c
end
end ReinasTaylor
