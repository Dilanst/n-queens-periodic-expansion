import ReinasGanancia.EnunciadosPuente
import ReinasGanancia.EnunciadosPerdidas

namespace ReinasGanancia
open ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section

/-- Una sola tabla de coeficientes, válida para todos los cortes de orden p. -/
def LeyFibra : Prop :=
  ∀ (P : Perfil) (g : Malla) (L : Seccion), Fisico P → RacionalL L → EnTablero g L →
    (∃ A, ∀ p, Corte (g.suma (ReinasTaylor.densidad P L)) A p) ∧
    ∀ (activo : Bool) (e : ℝ), ∃ A, ∀ p, Corte (g.suma (cruce P L activo e)) A p

/-- Las hojas de perfil incluyen fronteras racionales interiores. El término
de una pared y las sumas de hojas respetan la normalización de Piezas. -/
inductive Hojas (P : Perfil) (p : ℕ) : (ℕ → ℝ) → Prop where
  | lista {f : ℕ → ℝ} (hf : Piezas p f) : Hojas P p f
  | fibra (g : Malla) (L : Seccion) (r : RacionalL L) (t : EnTablero g L) :
      Hojas P p (g.suma (ReinasTaylor.densidad P L))
  | cruceL (g : Malla) (L : Seccion) (r : RacionalL L) (t : EnTablero g L)
      (activo : Bool) (e : ℝ) : Hojas P p (g.suma (cruce P L activo e))
  | suma {ι : Type} (s : Finset ι) (f : ι → ℕ → ℝ) (h : ∀ i ∈ s, Hojas P p (f i)) :
      Hojas P p (fun n => ∑ i ∈ s, f i n)

/-- El árbol puede ser distinto a cada precisión. La profundidad puede
variar entre hijos. El error en un nodo se exige a la precisión local. -/
inductive Ramas (P : Perfil) : ℕ → (ℕ → ℝ) → Prop where
  | hoja {p : ℕ} {f : ℕ → ℝ} (h : Hojas P p f) : Ramas P p f
  | paso {p : ℕ} {f : ℕ → ℝ} (g : ℕ → ℕ → ℝ)
      (aprox : ErrorO (p+1) (fun n => f n - sumaMalla g p n))
      (hijos : ∀ i : ℕ, i ≤ p → Ramas P (p-i) (g i)) : Ramas P p f

def LeyHojas : Prop := ∀ {P : Perfil} {p : ℕ} {f : ℕ → ℝ},
    Fisico P → Hojas P p f → Piezas p f

def LeyRamas : Prop := ∀ {P : Perfil} {p : ℕ} {f : ℕ → ℝ},
    Fisico P → Ramas P p f → ∃ A, Corte f A p

def LeyGlobalReducida : Prop :=
  ∀ (P : Perfil) (D : OrdenMotor) (ℓ : ℕ → ℝ) (u : ℕ → ℕ → ℝ), Fisico P →
    OrdenRaiz D ℓ u → Presupuestos D → (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, Ramas P p (u j)) →
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ ∃! c, SerieZ (residuoLog Q ℓ) c

end
end ReinasGanancia
