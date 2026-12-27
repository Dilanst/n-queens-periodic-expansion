import ReinasNewton.Ramas
import ReinasNewton.RedFirme
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

open ReinasOperador
/-- Cada inserción conserva una coordenada ya determinada por los datos
anteriores y añade una libre. El selector nunca recibe la nueva coordenada. -/
inductive Injerto (ι : ℕ → Type) : ℕ → Type
  | base : Injerto ι 0
  | adj {l : ℕ} (a : Injerto ι l) (col : Bool)
    (f : ∀ n, ι n → (Fin l → Fin n) → Fin n) : Injerto ι (l+1)

variable {ι : ℕ → Type} {l d : ℕ}

def aristas : ∀ {k : ℕ}, Injerto ι k → ∀ n,
    (ι n × (Fin k → Fin n)) → Fin k → Fin n × Fin n
  | 0, .base, _, _ => Fin.elim0
  | k+1, .adj a col f, n, (i,x) =>
    let y := fun j : Fin k => x j.succ
    let z := f n i y
    Fin.cases (if col then (x 0,z) else (z,x 0)) (aristas a n (i,y))

def conHojas (a : Injerto ι l) (S : ∀ n, Finset (ι n)) (e : ℕ)
    (w : ∀ n, ι n → ℝ) (V : ∀ n, Fin n → Fin n → ℝ) :=
  normalizada (fun n => (S n) ×ˢ (univ : Finset (Fin l → Fin n))) (e+l)
    (red univ (fun n ix => w n ix.1) (leeCasillas (aristas a) V))

def LeyPoda : Prop :=
  ∀ {ι : ℕ → Type} {l : ℕ} (a : Injerto ι l) (S : ∀ n, Finset (ι n)) (e : ℕ)
    (w : ∀ n, ι n → ℝ) {X : ∀ n, Tabla n} {n : ℕ}, 0 < n → Exacta (X n) →
    conHojas a S e w (fun m => p (X m)) n = normalizada S e w n

def LeyHojas : Prop :=
  ∀ {F : Perfil} {X : ∀ n, Tabla n} {Y : Caminos}, Fisico F → Normal F →
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    ∀ {ι : ℕ → Type} {l : ℕ} (a : Injerto ι l) (S : ∀ n, Finset (ι n)) (e : ℕ)
      (w : ∀ n, ι n → ℝ), DatosProducto F Y S e w → ∀ k q : ℕ, q < 2^(k+1) →
      let U := normalizada S e w
      let V := conHojas a S e w (fun n => aprox (Y n) k)
      ErrorO (q+1) (fun n => V n - U n) ∧
        (Rama F q U ↔ Rama F q V) ∧ ∀ c, Corte U c q ↔ Corte V c q

def LeyHojasClase : Prop :=
  ∀ {F : Perfil} {X : ∀ n, Tabla n} {Y : Caminos}, Fisico F → Normal F →
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    ∀ {l d : ℕ} (a : Injerto Fin l) (b : Clase d) (k q : ℕ), q < 2^(k+1) →
      let V := conHojas a (fun _ => univ) 1 (fun _ i => marcaClase b i.val)
        (fun n => aprox (Y n) k)
      Corte V (coefClases (fun _ : Unit => b)) q ∧ Rama F q V

end
end ReinasNewton
