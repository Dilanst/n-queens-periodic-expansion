import ReinasMomentos.Mixta
namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}


/-- El campo inicial del continuo y el equilibrio discreto se distinguen.
En la segunda entrada se usan el Gram y los factores del equilibrio, pero
la fuente sigue siendo la de la malla inicial. -/
def quieta (X : ∀ n, Tabla n) : Caminos := fun n _ => levanta (X n)

def lecturaReal {ι : ℕ → Type} {β : Type} (S : ∀ n, Finset (ι n)) (d : ℕ)
    (s : Finset β) (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : Caminos) (X : ∀ n, Tabla n) (n : ℕ) :=
  parFisico (fuente (inicial Y n))
    (adjunta (quieta X) n (carga S d s w e (quieta X) n))

/-- Reemplazar a la vez el Gram y los pesos de observación deja invariantes
los dos coeficientes del momento que entran en el corte cúbico. -/
def LeyEquilibrioDual : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F →
    ∀ {ι : ℕ → Type} {β : Type} {X : ∀ n, Tabla n} {Y : Caminos}
      {S : ∀ n, Finset (ι n)} {d : ℕ} {w : ∀ n, ι n → ℝ},
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c) → DatosProducto F Y S d w →
    ∀ (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n),
    let U := normalizada S d (red s w (leeCasillas e (fun n => p (X n))))
    let M := momentoProducto S d s w e Y (fun _ => 1)
    let D := lecturaReal S d s w e Y X
    ErrorO 2 (fun n => M 1 n - D n) ∧
    (∀ b, Corte (M 1) b 1 ↔ Corte D b 1) ∧
    (∀ a b, Corte (M 0) a 3 → Ciclica (b 0) → Ciclica (b 1) →
      (Corte U (dosTerminos a b) 3 ↔ Corte D b 1))

/-- El test mixto puede usar dos representantes con errores de primer orden. -/
structure CertificaMixta (Y : Caminos) (c a b : ∀ n, Indice n → ℝ) : Prop where
  resto : ∃ (A B : ℝ) (N : ℕ), 0 ≤ A ∧ 0 ≤ B ∧ ∀ n ≥ N, 0 < n →
    ∃ e h, RepresentaError (inicial Y n) (fuenteEscalada Y n) (a n) e ∧
      RepresentaError (inicial Y n) (c n) (b n) h ∧
      (∀ i, |e i| ≤ A / n) ∧ (∑ i, masas n i * |h i|) ≤ B * n

def lecturaMixta (Y : Caminos) (c a b : ∀ n, Indice n → ℝ) (n : ℕ) :=
  mixta (inicial Y n) (fuenteEscalada Y n) (c n) (a n) (b n)

def LeyCorteMixto : Prop :=
  ∀ {F : Perfil} {Y : Caminos}, Fisico F → Normal F →
    ∀ {ι : ℕ → Type} {β : Type} {X : ∀ n, Tabla n}
      {S : ∀ n, Finset (ι n)} {d : ℕ} {w : ∀ n, ι n → ℝ},
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c) → DatosProducto F Y S d w →
    ∀ (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n) (l r : ∀ n, Indice n → ℝ),
    let c := carga S d s w e Y
    let U := normalizada S d (red s w (leeCasillas e (fun n => p (X n))))
    let M := momentoProducto S d s w e Y (fun _ => 1)
    CertificaMixta Y c l r →
      ErrorO 2 (fun n => M 1 n - lecturaMixta Y c l r n) ∧
      ∀ a b, Corte (M 0) a 3 → Corte (lecturaMixta Y c l r) b 1 →
        Corte U (dosTerminos a b) 3

end
end ReinasMomentos
