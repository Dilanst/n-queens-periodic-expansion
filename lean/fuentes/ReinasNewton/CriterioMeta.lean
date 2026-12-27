import ReinasNewton.RedFirme
import ReinasNewton.Ramas
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

open ReinasOperador

def dosTerminos (a b : ℕ → ℕ → ℝ) (j : ℕ) : ℕ → ℝ :=
  if j < 2 then a j else fun n => a j n + b (j-2) n

/-- En el orden tres se puede recorrer también el camino inverso.
Cada candidato periódico para el primer momento da una prueba equivalente. -/
def LeyPrimerMomento : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F →
    ∀ {ι : ℕ → Type} {β : Type} {X : ∀ n, Tabla n} {Y : Caminos}
      {S : ∀ n, Finset (ι n)} {d : ℕ} {w : ∀ n, ι n → ℝ},
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c) → DatosProducto F Y S d w →
    ∀ (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n),
    let U := normalizada S d (red s w (leeCasillas e (fun n => p (X n))))
    let V := normalizada S d (red s w (leeCasillas e (fun n => aprox (Y n) 1)))
    let M := momentoProducto S d s w e Y (fun _ => 1)
    ∀ a b : ℕ → ℕ → ℝ, Corte (M 0) a 3 → Ciclica (b 0) → Ciclica (b 1) →
      (Corte V (dosTerminos a b) 3 ↔ Corte (M 1) b 1) ∧
      (Corte U (dosTerminos a b) 3 ↔ Corte (M 1) b 1)

end
end ReinasNewton
