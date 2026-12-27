import ReinasPuente.SuaveMeta

namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

abbrev VectorR (n : ℕ) := Ind n (raiz n) → ℝ

def EsProyector (n : ℕ) (q : VectorR n) (P : VectorR n →L[ℝ] VectorR n) : Prop :=
  ∀ x : VectorR n, (∀ i, (∑ a ∈ univ.filter (fun a => i ∈ inc n (raiz n) a), P x a) = 0) ∧
    ∃ w, ∀ a, x a - P x a = q a * ReinasMascara.lectura (inc n (raiz n)) w a

def LeyProyector : Prop :=
  ∀ {n : ℕ} {q : VectorR n}, 0 < n → EsPunto n (raiz n) 0 q → 0 < detFis n →
    q = familiaRaiz n 0 → ∃ P, EsProyector n q P

def LeyInversa : Prop :=
  ∀ {n : ℕ} {F : ℝ × VectorR n → VectorR n}, F 0 = 0 → ContDiffAt ℝ 2 F 0 →
    (∀ x : VectorR n, fderiv ℝ F 0 (0,x) = 0) →
    ∃ x : ℝ → VectorR n, x 0 = 0 ∧ ContDiffAt ℝ 2 x 0 ∧ ∀ᶠ t : ℝ in 𝓝 0, x t = F (t,x t)

/-- Restamos la parte lineal del logaritmo. Se resuelve en todas las
coordenadas y el proyector se aplica sólo a la variación de masas. -/
def fijaR (n : ℕ) (q : VectorR n) (P : VectorR n →L[ℝ] VectorR n)
    (z : ℝ × VectorR n) (a : Ind n (raiz n)) :=
  let v := P z.2 a
  v - q a * (Real.log (q a + v) - Real.log (q a) +
    if (inc n (raiz n) a).card = 4 then
      3 * Real.log (1 - (n:ℝ)*z.1*(q a + v)) else 0)

def LeyRama : Prop := LeyProyector → LeyInversa → Suavidad
end
end ReinasPuente
