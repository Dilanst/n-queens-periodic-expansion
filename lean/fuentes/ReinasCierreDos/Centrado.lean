import ReinasUnion.Actividad

/-! Momentos de la suma de los desplazamientos de las piezas.
Los índices de las coordenadas pueden parametrizar vectores generadores.
La suma sobre las familias compatibles se toma antes del valor absoluto. -/
namespace ReinasCierreDos.Centrado
open Finset ReinasUnion.Gas ReinasUnion.Norma
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 2800

variable {s : ℕ} {κ ι τ : Type}
  (A : Finset κ) (r : κ → Fin s) (d : ℕ)
  (D : ι → ι → Prop) (W : ι → Finset κ → ℝ) (L : Finset ι) (T : ι → τ → ℝ)

def familias :=
  let libre : Finset ι → Prop := fun U => ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ¬ D i j
  L.powerset.filter libre

theorem familiasZ (Y : Finset κ) :
    (∑ U ∈ familias D L, ∏ i ∈ U, W i Y) = Z D W L Y := rfl

def media (a : τ) (Y : Finset κ) : ℝ :=
  (∑ U ∈ familias D L, (∏ i ∈ U, W i Y) * ∑ i ∈ U, T i a) / Z D W L Y

def desvio (U : Finset ι) (a : τ) (Y : Finset κ) : ℝ :=
  (∑ i ∈ U, T i a) - media D W L T a Y

def momento (l : ℕ) (v : Fin l → τ) (Y : Finset κ) : ℝ :=
  (∑ U ∈ familias D L, (∏ i ∈ U, W i Y) * ∏ j, desvio D W L T U (v j) Y) / Z D W L Y

def masa [Fintype τ] (l : ℕ) : ℝ :=
  ∑ v : Fin l → τ, precio A r d (momento D W L T l v)

theorem gradoCero (v : Fin 0 → τ) {Y : Finset κ} (h : 0 < Z D W L Y) :
    momento D W L T 0 v Y = 1 := by
  simp only [momento, Fintype.prod_empty, mul_one]
  rw [familiasZ,div_self h.ne']

theorem gradoUno (v : Fin 1 → τ) (Y : Finset κ) : momento D W L T 1 v Y = 0 := by
  by_cases hz : Z D W L Y = 0
  · simp [momento,hz]
  rw [momento]
  simp only [Fin.prod_univ_one,desvio,mul_sub,sum_sub_distrib,← sum_mul]
  unfold media
  rw [familiasZ,mul_div_cancel₀ _ hz,sub_self,zero_div]

theorem masaUno [Fintype τ] : masa A r d D W L T 1 = 0 := by
  simp [masa,precio,ReinasInserta.diferenciaActiva,gradoUno]

end
end ReinasCierreDos.Centrado

