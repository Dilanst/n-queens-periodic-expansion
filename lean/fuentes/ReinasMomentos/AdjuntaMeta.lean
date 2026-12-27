import ReinasNewton
namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}


/-- Emparejamiento físico, contando n veces cada vacante, sin dividir por n². -/
def parFisico (b v : Indice n → ℝ) := ∑ i, masas n i * b i * v i

def inicial (Y : Caminos) (n : ℕ) (i : Indice n) := Real.exp (Y n 0 i)

variable {ι : ℕ → Type} {β : Type}

/-- Derivada de la lectura con respecto al logaritmo de cada casilla.
Se conservan coincidencias y signos. Al momento reescalado le corresponde n². -/
def carga (S : ∀ n, Finset (ι n)) (d : ℕ) (s : Finset β)
    (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : Caminos) (n : ℕ) (i : Indice n) :=
  (∑ a ∈ S n, w n a * (productoRed s e Y 0 n a *
    ((n:ℝ)^2 * ∑ b ∈ s, if i = Sum.inl (e n a b) then (1:ℝ) else 0))) / (n:ℝ)^d

def adjunta (Y : Caminos) (n : ℕ) (c : Indice n → ℝ) :=
  resolvente (Y n 0) (fun i => c i / inicial Y n i)

def lecturaDual (Y : Caminos) (c : ∀ n, Indice n → ℝ) (n : ℕ) :=
  parFisico (fuente (inicial Y n)) (adjunta Y n (c n))

def LeyDual : Prop :=
  ∀ {F : Perfil} {Y : Caminos} {n : ℕ}, 0 < n → Trayecto F n (Y n) →
    ∀ {ι : ℕ → Type} {β : Type} (S : ∀ n, Finset (ι n)) (d : ℕ) (s : Finset β)
      (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n),
    momentoProducto S d s w e Y (fun _ => 1) 1 n =
      lecturaDual Y (carga S d s w e Y) n

/-- El test se puede evaluar sin la corrección de márgenes por casilla. -/
def lecturaMargenes (w : Indice n → ℝ) (x : Tabla n) :=
  (∑ i, ((n:ℝ) - ∑ j, w (.inl (i,j))) * x.r i) +
  (∑ j, ((n:ℝ) - ∑ i, w (.inl (i,j))) * x.c j) +
  (∑ k, ((n:ℝ)*(1 - w (.inr (.inl k))) - ∑ z ∈ sitio idD k, w (.inl z)) * x.d k) +
  (∑ k, ((n:ℝ)*(1 - w (.inr (.inr k))) - ∑ z ∈ sitio idA k, w (.inl z)) * x.a k)

def LeyMargenesDual : Prop :=
  ∀ {n : ℕ}, 0 < n → ∀ (w : Indice n → ℝ) (x : Tabla n),
    parFisico (fuente w) (levanta x) = lecturaMargenes w x

end
end ReinasMomentos
