import ReinasEquilibrio
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

def norma (t : Tabla n) :=
  (∑ i, |t.r i|) + (∑ j, |t.c j|) + (∑ k, |t.d k|) + ∑ k, |t.a k|

def carga (t : Tabla n) :=
  (∑ i, ∑ j, (z t i j)^2) + (n:ℝ)*(∑ k, (t.d k)^2) + (n:ℝ)*(∑ k, (t.a k)^2)

def LeyL1 : Prop :=
  ∀ {n : ℕ} {t : Tabla n} {ε : ℝ}, 0 < n → 0 ≤ ε → t.r = t.c →
    carga t ≤ (n:ℝ)*ε*norma t → norma t ≤ 1000*(n:ℝ)*ε

structure Banda (t : Tabla n) (L U : ℝ) : Prop where
  r : ∀ i, Real.exp (t.r i) ∈ Set.Icc L U
  c : ∀ j, Real.exp (t.c j) ∈ Set.Icc L U
  d : ∀ k, Real.exp (t.d k) ∈ Set.Icc L U
  a : ∀ k, Real.exp (t.a k) ∈ Set.Icc L U
  celda : ∀ i j, p t i j ∈ Set.Icc L U

structure ErrorTabla (t : Tabla n) (ε : ℝ) : Prop where
  r : ∀ i, |(∑ j, p t i j) - (n:ℝ)| ≤ (n:ℝ)*ε
  c : ∀ j, |(∑ i, p t i j) - (n:ℝ)| ≤ (n:ℝ)*ε
  d : ∀ k, |fibra t idD k + (n:ℝ)*Real.exp (t.d k) - (n:ℝ)| ≤ (n:ℝ)*ε
  a : ∀ k, |fibra t idA k + (n:ℝ)*Real.exp (t.a k) - (n:ℝ)| ≤ (n:ℝ)*ε

def LeyMuestreo : Prop :=
  ∀ {F : Perfil}, Fisico F → (∀ t ∈ Set.Icc (0:ℝ) 1, F.fila t = F.columna t) →
  ∃ L U A : ℝ, 0 < L ∧ 0 < U ∧ 0 ≤ A ∧ ∀ (n : ℕ), 0 < n →
    ∃ y : Tabla n, y.r = y.c ∧ Banda y L U ∧ ErrorTabla y (A/(n:ℝ)^2) ∧
      (∀ i, Real.exp (y.r i) = F.fila (medio i)) ∧
      (∀ j, Real.exp (y.c j) = F.columna (medio j)) ∧
      (∀ k, Real.exp (y.d k) = F.resta (nd n k)) ∧
      (∀ k, Real.exp (y.a k) = F.suma (na n k)) ∧
      ∀ i j, p y i j = peso F i j

end
end ReinasEstabilidad
