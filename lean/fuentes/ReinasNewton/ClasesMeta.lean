import ReinasEstabilidad

namespace ReinasNewton
open ReinasEquilibrio ReinasEstabilidad ReinasTaylor ReinasGanancia ReinasExistencia
open ReinasAnaliticas ReinasOperador Finset
noncomputable section

/-- Cada casilla tiene una coordenada libre. La otra se restringe a una
clase de residuos de los índices 0, ..., n-1. -/
structure Clase (d : ℕ) where
  columna : Bool
  r : Fin d

variable {d n : ℕ}

def marcaClase (a : Clase d) (i : ℕ) : ℝ :=
  if i % d = a.r.val then 1 else 0

def bordeClase (a : Clase d) (n : ℕ) : ℝ :=
  (if a.r.val < n % d then 1 else 0) - ((n % d : ℕ) : ℝ) / d

def leeClase (a : Clase d) (ij : Fin n × Fin n) : ℝ :=
  marcaClase a (if a.columna then ij.2.val else ij.1.val)

variable {β : Type} [Fintype β] [DecidableEq β]

/-- Los índices de casilla son independientes, sin prohibir coincidencias.
La red tiene dos índices de suma por factor. -/
def pesoClases (a : β → Clase d) (n : ℕ) (z : β → Fin n × Fin n) : ℝ :=
  ∏ i, leeClase (a i) (z i)

def redClases (a : β → Clase d) (v : ∀ n, Fin n → Fin n → ℝ) : ℕ → ℝ :=
  normalizada (fun n => (univ : Finset (β → Fin n × Fin n))) (2 * Fintype.card β)
    (red univ (pesoClases a) (leeCasillas (fun _ z i => z i) v))

/-- El subconjunto s elige los factores que aportan una corrección de borde. -/
def coefClases (a : β → Clase d) (j n : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset β).powerset, if s.card = j then
    (∏ i ∈ s, bordeClase (a i) n) * (∏ _i ∈ univ \ s, (1 / (d:ℝ))) else 0

def LeyBordeClase : Prop :=
  (∀ {d : ℕ} (a : Clase d), ReinasAnaliticas.Minimo (bordeClase a) d ∧
    coefClases (fun _ : Unit => a) 1 = bordeClase a) ∧
  ∀ (eje : Bool) (n : ℕ), bordeClase ⟨eje,(0 : Fin 2)⟩ n =
    if n % 2 = 1 then (1:ℝ)/2 else 0

/-- Una malla con término principal constante se puede representar por ramas
usando sólo hojas constantes y puntos periódicos ya conocidos. -/
def LeyRamaConstante : Prop :=
  ∀ {F : Perfil} {f : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {q : ℕ} {c : ℝ},
    Corte f a q → (∀ n, a 0 n = c) → ReinasOperador.Rama F q f

def CortesClases (F : Perfil) (X : ∀ n, Tabla n) (Y : ∀ n, ℕ → Indice n → ℝ) : Prop :=
  ∀ {d : ℕ}, 0 < d → ∀ {β : Type} [Fintype β] [DecidableEq β] (a : β → Clase d),
    let U := redClases a (fun n => p (X n))
    (∀ j, Periodo (coefClases a j) d) ∧
    (∀ n, coefClases a 0 n = (1 / (d:ℝ)) ^ Fintype.card β) ∧
    (∀ n, 128 ≤ n → U n = ∏ i, (1 / (d:ℝ) + bordeClase (a i) n / (n:ℝ))) ∧
    (∀ q, Corte U (coefClases a) q ∧ ReinasOperador.Rama F q U) ∧
    ∀ k q : ℕ, q ≤ 2^k →
      let V := redClases a (fun n => aprox (Y n) k)
      Corte V (coefClases a) q ∧ ReinasOperador.Rama F q V

def LeyCortesClases : Prop :=
  ∀ {F : Perfil} {X : ∀ n, Tabla n} {Y : ∀ n, ℕ → Indice n → ℝ},
    Fisico F → Normal F →
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    CortesClases F X Y

def LeyClasesFisicas : Prop :=
  ∃ (F : Perfil) (X : ∀ n, Tabla n) (Y : ∀ n, ℕ → Indice n → ℝ),
    Fisico F ∧ Normal F ∧
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) ∧
    CortesClases F X Y

end
end ReinasNewton
