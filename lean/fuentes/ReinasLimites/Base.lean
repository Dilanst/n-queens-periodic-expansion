import ReinasMomentos
import ReinasRedes
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000


def partida (l : ℕ) (f : ℝ → ℝ) (n : ℕ) : ℝ :=
  (∑ h : Fin n, if l*h.val < n then
    (if h.val = 0 then (1:ℝ) else 2) * f (((l*h.val : ℕ) : ℝ) / n) else 0) / n

def bloque (l : ℕ) (f : ℕ → ℕ → ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ h : Fin n, (if h.val = 0 then (1:ℝ) else 2) *
    (∑ a : Fin (n-l*h.val), ∑ x : Fin (n-l*h.val), f h.val a.val x.val)) / (n:ℝ)^3

def plano2 (f : ℕ → ℝ) : Prop :=
  ∃ t, ErrorO 2 (fun n => f n - t) ∧ Plano f t

def tramo (B : ℝ) (f : ℝ → ℝ) : Prop :=
  Cero 0 1 B f ∧ ∃ U : Finset ℝ, (U.card:ℝ) ≤ B ∧
    ∀ u v : ℝ, 0 ≤ u → u ≤ v → v ≤ 1 →
      (∀ x ∈ U, ¬ (u < x ∧ x < v)) → Suave u v 1 B f

def cubo (B : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : Prop :=
  ∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
    tramo B (fun x => f x u v) ∧ tramo B (fun x => f u x v) ∧ tramo B (fun x => f u v x)

def pesoR (P : Perfil) (x y : ℝ) :=
  (P.fila x * P.columna y) * (P.resta (x-y) * P.suma (x+y))

def lado (s t : ℝ) : Prop := ∀ x ∈ Set.Icc (0:ℝ) 1, s*x+t ∈ Set.Icc (0:ℝ) 1

def muestra (V : ∀ n, Fin n → Fin n → ℝ) (n a x : ℕ) :=
  if h : a < n ∧ x < n then V n ⟨a,h.1⟩ ⟨x,h.2⟩ else 0

end
end ReinasLimites
