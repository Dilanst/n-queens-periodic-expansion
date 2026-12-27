import ReinasTasas.Paso
import ReinasTasas.Mueve
import ReinasTasas.Margen


namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000


/-- Variación del logaritmo del determinante y de la parte cuadrática. -/
def VariacionLocal : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 →
    ∃ D ρ₀ : ℝ, 0 ≤ D ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n →
    ∀ z, ParcialLegal π t z → totalTC (Dfis m n) π t z < ρ →
      ∀ k ∈ columnas π t h z, |dPaso π t h z k| ≤ D/(n:ℝ)

/-- El coste de Taylor es uniforme para cada par de órdenes fijos.
La constante se escoge antes del radio y de la partición. -/
theorem errorFirmado (hL : VariacionLocal) (J d : ℕ) {b : ℝ} (hb : 0 < b) (hb1 : b < 1) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n →
    ∀ z, ParcialLegal π t z → totalTC (Dfis m n) π t z < ρ →
      |fila J m b ρ π t h z - 1 - firmadoPaso d J m b ρ π t h z| ≤ C/(n:ℝ)^d := by
  obtain ⟨K,A,ρ₁,hK,hA,hρ₁,h₁⟩ := comparacionPaso J d hb hb1
  obtain ⟨_,_,ρ₂,_,hρ₂,h₂⟩ := insercionPaso J hb hb1
  obtain ⟨D,ρ₃,hD,hρ₃,h₃⟩ := hL b hb hb1
  refine ⟨K*(D^d+A),min ρ₁ (min ρ₂ ρ₃),by positivity,lt_min hρ₁ (lt_min hρ₂ hρ₃),?_⟩
  intro ρ hρ hρ'
  obtain ⟨hp₁,hp₂,hp₃⟩ := (show ρ ≤ ρ₁ ∧ ρ ≤ ρ₂ ∧ ρ ≤ ρ₃ by simpa using hρ')
  obtain ⟨m₁,hm₁⟩ := h₁ ρ hρ hp₁
  obtain ⟨m₂,hm₂⟩ := h₂ ρ hρ hp₂
  obtain ⟨m₃,hm₃⟩ := h₃ ρ hρ hp₃
  refine ⟨m₁+m₂+m₃,fun m hm => ?_⟩
  obtain ⟨N₁,hN₁⟩ := hm₁ m (by omega)
  obtain ⟨N₂,hN₂⟩ := hm₂ m (by omega)
  obtain ⟨N₃,hN₃⟩ := hm₃ m (by omega)
  refine ⟨N₁+N₂+N₃,?_⟩
  intro n hn hp π t ht hs z hz hd
  obtain ⟨he,hi⟩ := hN₂ n (by omega) hp π t ht hs z hz hd
  have hv := hN₃ n (by omega) hp π t ht hs z hz hd
  have hx : momentoLocalPaso d π t ht z ≤ (D/(n:ℝ))^d := calc
    _ ≤ ∑ k ∈ columnas π t ht z, qPaso π t ht z k * (D/(n:ℝ))^d :=
      sum_le_sum fun k hk =>
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hv k hk) _) (hi k hk).1.le
    _ = _ := by rw [← sum_mul, he, one_mul]
  refine (hN₁ n (by omega) hp π t ht hs z hz hd).trans ?_
  rw [div_pow] at hx
  rw [mul_div_assoc,add_div]
  exact mul_le_mul_of_nonneg_left (add_le_add hx (le_refl _)) hK

def lecturaFila {n : ℕ} (u : Bool) (J m : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ)
    (h : t < n) (z : Posicion n) :=
  if u then firmadoPaso 4 J m b ρ π t h z else fila J m b ρ π t h z - 1

def PruebaFila (u : Bool) (J : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        |lecturaFila u J m b ρ π t h z| ≤ C / (n:ℝ)^4


def FilaFirmada := PruebaFila true

theorem cambiaLectura (hL : VariacionLocal) {J : ℕ} {u : Bool}
    (h : PruebaFila u J) : PruebaFila (!u) J := by
  intro b hb hb1
  obtain ⟨K,ρ₁,hK,hρ₁,h₁⟩ := errorFirmado hL J 4 hb hb1
  obtain ⟨ρ₂,hρ₂,h₂⟩ := h b hb hb1
  refine ⟨min ρ₁ ρ₂,lt_min hρ₁ hρ₂,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₁,hm₁⟩ := h₁ ρ hρ (hρ'.trans (min_le_left _ _))
  obtain ⟨m₂,hm₂⟩ := h₂ ρ hρ (hρ'.trans (min_le_right _ _))
  refine ⟨max m₁ m₂,?_⟩
  intro m hm
  obtain ⟨N₁,hN₁⟩ := hm₁ m (le_of_max_le_left hm)
  obtain ⟨C,hC,N₂,hN₂⟩ := hm₂ m (le_of_max_le_right hm)
  refine ⟨K+C,by positivity,N₁+N₂,?_⟩
  intro n hn hp π t ht hs z hz hh hd
  have hr := hN₁ n (by omega) hp π t ht hs z hz hd
  have hf := hN₂ n (by omega) hp π t ht hs z hz hh hd
  rw [add_div]
  rw [abs_le] at hr hf ⊢
  cases u <;> simp only [lecturaFila,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,
    ite_false] at hf ⊢ <;> constructor <;> linarith only [hr.1,hr.2,hf.1,hf.2]

theorem firmaIff (hL : VariacionLocal) (J : ℕ) : FilaCuarta J ↔ FilaFirmada J :=
  ⟨cambiaLectura hL (u:=false),cambiaLectura hL (u:=true)⟩


end
end ReinasTasas
