import ReinasTrayecto.ProcesoMeta
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

def tramoD (π : OrdenFila n) (t : ℕ) (z : Posicion n) (j : ℕ) :=
  (atomos n (vivas π t z)).filter (fun S => S.card = 4 ∧ j ∈ S)

/-- La discrepancia de una oblicua se computa en la máscara, con divisor n. -/
def Observa (π : OrdenFila n) (t : ℕ) (z : Posicion n) (ρ : ℝ) :=
  ∀ j ∈ vivas π t z, 2*n ≤ j →
    ∃ (l : ℕ) (I : Finset ℕ → Fin l) (F u : Fin l → ℝ),
      (∑ k, |observaOblicua (tramoD π t z j) I n k - F k|) ≤ ρ ∧
      (∀ k, F k ≤ (((n-t : ℕ):ℝ)/n)^2 * u k) ∧ (∑ k, u k) ≤ 1

def Corto (π : OrdenFila n) (t : ℕ) (z : Posicion n) (α : ℝ) :=
  ∀ j ∈ vivas π t z, 2*n ≤ j →
    ((tramoD π t z j).card : ℝ) / ((n-t : ℕ):ℝ) ≤ α

def Baja (π : OrdenFila n) (t : ℕ) (z : Posicion n) (q : Peso) (δ : ℝ) :=
  ∀ j ∈ vivas π t z, 2*n ≤ j →
    (∑ S ∈ tramoD π t z j, q S) ≤ δ ∧
      ∀ D : Peso, (∀ S ∈ tramoD π t z j, D S ≤ 2*q S) →
        (∑ S ∈ tramoD π t z j, D S) ≤ 2*δ

def LeyCorta : Prop :=
  ∀ {n : ℕ} {π : OrdenFila n} {z : Posicion n} {b ρ α : ℝ},
    0 < n → 0 < b → b < 1 → 0 ≤ ρ → b + 1/(n:ℝ) + ρ/b ≤ α →
    Observa π (parada b n) z ρ → Corto π (parada b n) z α

def LeyBaja : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : Peso} {C c γ α : ℝ},
    0 ≤ C → Perfil π t z q C c γ → Corto π t z α → Baja π t z q (C*α)

structure Auditoria (X : Proceso n) (b ρ α C : ℝ) (J : ℕ) (fuera L η δ B : ℝ) : Prop where
  paso : ∀ π t (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → X.desvio π t z < ρ →
    RecorteHasta n J fuera L η
      (∑ k ∈ columnas π t h z, Real.exp
        (pot (para X b ρ) π (t+1,coloca π t h z k) - pot (para X b ρ) π (t,z)))
  diagonal : ∀ π z, ParcialLegal π (parada b n) z →
    X.desvio π (parada b n) z < ρ → Observa π (parada b n) z ρ
  llegada : ∀ π z, ParcialLegal π (parada b n) z → X.desvio π (parada b n) z < ρ →
    Corto π (parada b n) z α → Baja π (parada b n) z (X.masas π (parada b n) z) (C*α) →
    Real.exp (pot (para X b ρ) π (parada b n,z) - δ) ≤ terminan (filasRuta π (parada b n)) z ∧
    terminan (filasRuta π (parada b n)) z ≤ Real.exp (pot (para X b ρ) π (parada b n,z) + δ)
  salida : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    ρ ≤ X.desvio π t z → X.desvio π t z < 2*ρ →
    terminan (filasRuta π t) z ≤ Real.exp (pot (para X b ρ) π (t,z) + B)

def LeyLocal : Prop :=
  ∀ {n J : ℕ} {X : Proceso n} {b ρ α C c γ U fuera L η δ B : ℝ},
    0 < n → 0 < b → b < 1 → 0 < ρ → 0 ≤ C → 1 ≤ parada b n → parada b n < n →
    b + 1/(n:ℝ) + ρ/b ≤ α → Zona X J b ρ C c γ U → Auditoria X b ρ α C J fuera L η δ B →
    Local (para X b ρ) J fuera L η δ B

end
end ReinasTrayecto
