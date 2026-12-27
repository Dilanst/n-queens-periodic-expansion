import ReinasRecorte.Complejo

namespace ReinasRecorte
open ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Cada letra retira h ejes de cada lado. El escalar ya incluye
    el signo del logaritmo y el radio de extracción. -/
def productoIns (l : List ℕ) (u : ℝ) : ℝ := (l.map fun h => insercion h u).prod

def serieIns (z : ℂ) : List ℕ → ℕ → ℂ
  | [] => fun k => if k = 0 then z else 0
  | h :: t => fun k => ∑ i ∈ range (k+1), coefIns h i • serieIns z t (k-i)

theorem paquetePalabra {N : ℕ} (z : ℂ) (l : List ℕ) (hl : l.sum ≤ N) :
    PaqueteC N (2^l.sum * ‖z‖) (fun u => productoIns l u • z) (serieIns z l) := by
  induction l with
  | nil => simpa [productoIns, serieIns] using PaqueteC.constante (N := N) z
  | cons h t ih =>
    rw [List.sum_cons] at hl
    simpa only [productoIns, serieIns, List.map_cons, List.prod_cons, List.sum_cons,
      pow_add, mul_assoc, mul_smul] using
      (ih (by omega)).inserta h (by omega)

def asignacion (s : ℕ) (l : List ℕ) : ℝ :=
  (l.map fun h => fondo s h / fondo s 0).prod

theorem asignacionEq {s : ℕ} (l : List ℕ) (hl : l.sum ≤ s) :
    asignacion s l = productoIns l (1/(s:ℝ)) := by
  induction l with
  | nil => rfl
  | cons h t ih =>
    rw [List.sum_cons] at hl
    change fondo s h / fondo s 0 * asignacion s t = insercion h _ * productoIns t _
    rw [ReinasOperador.factorial (show h ≤ s by omega), ih (by omega)]

structure Palabras where
  indices : Finset ℕ
  letras : ℕ → List ℕ
  amplitud : ℕ → ℂ

def valorIns (W : Palabras) (u : ℝ) :=
  ∑ i ∈ W.indices, productoIns (W.letras i) u • W.amplitud i

def valorTorres (W : Palabras) (s : ℕ) :=
  ∑ i ∈ W.indices, asignacion s (W.letras i) • W.amplitud i

def tablaIns (W : Palabras) (k : ℕ) :=
  ∑ i ∈ W.indices, serieIns (W.amplitud i) (W.letras i) k

def Admisible (W : Palabras) (a s : ℕ) : Prop :=
  (∀ i ∈ W.indices, (W.letras i).sum ≤ a+1) ∧
    (∑ i ∈ W.indices, ‖W.amplitud i‖) ≤ ((s:ℝ)/4)^(a+1)

theorem valorEnFondo {W : Palabras} {a s : ℕ} (hw : Admisible W a s) (ha : a < s) :
    valorTorres W s = valorIns W (1/(s:ℝ)) := by
  exact sum_congr rfl fun i hi => by rw [asignacionEq _ ((hw.1 i hi).trans ha)]

theorem palabrasAdmisibles {N a s : ℕ} {W : Palabras} (ha : a < N)
    (hw : Admisible W a s) :
    PaqueteC N (((s:ℝ)/2)^(a+1)) (valorIns W) (tablaIns W) := by
  apply (paqueteSuma (N := N)
    (B := fun i => (2:ℝ)^(W.letras i).sum * ‖W.amplitud i‖)
    (F := fun i u => productoIns (W.letras i) u • W.amplitud i)
    (c := fun i => serieIns (W.amplitud i) (W.letras i)) W.indices
    (fun i hi => paquetePalabra _ _ ((hw.1 i hi).trans ha))).mayor
  calc
    _ ≤ ∑ i ∈ W.indices, (2:ℝ)^(a+1)*‖W.amplitud i‖ :=
      sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by norm_num) (hw.1 i hi)) (norm_nonneg _)
    _ ≤ (2:ℝ)^(a+1)*((s:ℝ)/4)^(a+1) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hw.2 (by positivity)
    _ = _ := by rw [← mul_pow]; congr 1; ring

end
end ReinasRecorte
