import ReinasEmpareja

/-! B6. Para cada permutación fija de columnas a filas se suma la
desviación de cada paso respecto de la distribución uniforme. La
constante de la cota es independiente del tamaño y de la permutación. -/
namespace ReinasNexos.Poisson
open Finset
open ReinasDiscos.Ancla (Clase)
open ReinasEmpareja.Prescribe (Perm camino tam mezcla)
open ReinasRamas.Camino (caminoBase)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 1900

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {C ρ : ℝ}

def tasa (ρ : ℝ) := (max 0 ρ + 1)/2

def amplitud (C ρ : ℝ) := max 1 ((C/tasa ρ)^2)

def constante (C ρ : ℝ) := tasa ρ * amplitud C ρ / (1-tasa ρ)

theorem intervalo (hρ : ρ < 1) : 0 < tasa ρ ∧ ρ ≤ tasa ρ ∧ tasa ρ < 1 := by
  have h₀ : 0 ≤ max 0 ρ := le_max_left _ _
  have h₁ : ρ ≤ max 0 ρ := le_max_right _ _
  have h₂ : max 0 ρ < 1 := max_lt zero_lt_one hρ
  unfold tasa
  exact ⟨by linarith,by linarith,by linarith⟩

theorem positiva (C : ℝ) (hρ : ρ < 1) : 0 < constante C ρ := by
  obtain ⟨h₀,_,h₁⟩ := intervalo hρ
  have hu : 0 < amplitud C ρ := zero_lt_one.trans_le (le_max_left _ _)
  exact div_pos (mul_pos h₀ hu) (sub_pos.mpr h₁)

/-- El índice cero corresponde a D. La permutación σ asigna a cada
columna c la fila desde la que continúa el camino. -/
def G (D : Fin s → Fin s → ℝ) (σ : Perm s) (i j : Fin s) : ℝ :=
  ∑' n : ℕ, (camino D σ n i j - (s:ℝ)⁻¹)

theorem mayorante (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hρ : ρ < 1) (σ : Perm s) (i j : Fin s) (n : ℕ) :
    ‖camino D σ n i j - (s:ℝ)⁻¹‖ ≤
      (tasa ρ * amplitud C ρ / s) * tasa ρ ^ n := by
  obtain ⟨hd,hr,_⟩ := intervalo hρ
  have hu : 1 ≤ amplitud C ρ := le_max_left _ _
  have ht : (C/tasa ρ)^2 ≤ amplitud C ρ := le_max_right _ _
  obtain ⟨A,hA,he⟩ := mezcla h hf hc hd (caminoBase h hd hr hu ht) σ n
  rw [Real.norm_eq_abs,he,add_sub_cancel_left,abs_mul,abs_of_nonneg (pow_nonneg hd.le _)]
  refine (mul_le_mul_of_nonneg_left (hA.par i j) (pow_nonneg hd.le (n+1))).trans_eq ?_
  rw [pow_succ]
  ring

private theorem geometrica (s : ℕ) (C : ℝ) (hρ : ρ < 1) :
    HasSum (fun n : ℕ => (tasa ρ * amplitud C ρ / s) * tasa ρ ^ n)
      (constante C ρ / s) := by
  obtain ⟨hd,_,hr⟩ := intervalo hρ
  convert (hasSum_geometric_of_lt_one hd.le hr).mul_left (tasa ρ * amplitud C ρ / s) using 1
  unfold constante
  simp only [div_eq_mul_inv]
  ring

theorem serie (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hρ : ρ < 1) (σ : Perm s) (i j : Fin s) :
    HasSum (fun n : ℕ => camino D σ n i j - (s:ℝ)⁻¹) (G D σ i j) :=
  (Summable.of_norm_bounded (f:=fun n : ℕ => camino D σ n i j - (s:ℝ)⁻¹)
    _ (geometrica s C hρ).summable (mayorante h hf hc hρ σ i j)).hasSum

theorem cota (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hρ : ρ < 1) (σ : Perm s) (i j : Fin s) :
    |G D σ i j| ≤ constante C ρ / s := by
  rw [← Real.norm_eq_abs]
  exact (serie h hf hc hρ σ i j).norm_le_of_bounded (geometrica s C hρ)
    (mayorante h hf hc hρ σ i j)

/-- Las columnas de cada iterado siguen sumando uno. -/
theorem columna (hc : ∀ j, ∑ i, D i j = 1) (σ : Perm s) (j : Fin s) (n : ℕ) :
    ∑ i, camino D σ n i j = 1 := by
  induction n with
  | zero => exact hc j
  | succ n ih =>
    simp only [camino]
    rw [sum_comm]
    simp_rw [← sum_mul,hc,one_mul]
    exact (Equiv.sum_comp σ (fun i => camino D σ n i j)).trans ih

theorem centrada (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hρ : ρ < 1) (σ : Perm s) (j : Fin s) :
    ∑ i, G D σ i j = 0 := by
  have hz (n : ℕ) : (∑ i, (camino D σ n i j - (s:ℝ)⁻¹)) = 0 := by
    rw [sum_sub_distrib,columna hc,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_inv_cancel₀ (tam h).ne',sub_self]
  have ht : HasSum (fun n : ℕ => ∑ i, (camino D σ n i j - (s:ℝ)⁻¹))
      (∑ i, G D σ i j) :=
    hasSum_sum (f:=fun i : Fin s => fun n : ℕ => camino D σ n i j - (s:ℝ)⁻¹)
      (fun i _ => serie h hf hc hρ σ i j)
  simpa only [hz,tsum_zero] using ht.tsum_eq.symm

/-- La traslación de la serie da la ecuación de Poisson para el
operador de transición con σ fija. -/
theorem ecuacion (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hρ : ρ < 1) (σ : Perm s) (i j : Fin s) :
    G D σ i j = D i j - (s:ℝ)⁻¹ + ∑ c, D i c * G D σ (σ c) j := by
  have hp (n : ℕ) : camino D σ (n+1) i j - (s:ℝ)⁻¹ =
      ∑ c, D i c * (camino D σ n (σ c) j - (s:ℝ)⁻¹) := by
    simp only [camino,mul_sub,sum_sub_distrib,← sum_mul,hf,one_mul]
  have ht : HasSum (fun n : ℕ => ∑ c, D i c * (camino D σ n (σ c) j - (s:ℝ)⁻¹))
      (∑ c, D i c * G D σ (σ c) j) :=
    hasSum_sum (f:=fun c : Fin s => fun n : ℕ => D i c * (camino D σ n (σ c) j - (s:ℝ)⁻¹))
      (fun c _ => (serie h hf hc hρ σ (σ c) j).mul_left (D i c))
  calc
    _ = D i j - (s:ℝ)⁻¹ + ∑' n : ℕ, (camino D σ (n+1) i j - (s:ℝ)⁻¹) :=
      (serie h hf hc hρ σ i j).summable.tsum_eq_zero_add
    _ = _ := congrArg (fun x => D i j - (s:ℝ)⁻¹ + x) ((tsum_congr hp).trans ht.tsum_eq)

/-- Una constante común a todos los tamaños y todas las permutaciones. -/
theorem uniforme (C : ℝ) (hρ : ρ < 1) :
    ∃ B : ℝ, 0 < B ∧ ∀ {s : ℕ} {D : Fin s → Fin s → ℝ}, Clase D C ρ →
      (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      ∃ g : Perm s → Fin s → Fin s → ℝ,
        (∀ σ i j, g σ i j = D i j - (s:ℝ)⁻¹ + ∑ c, D i c * g σ (σ c) j) ∧
        (∀ σ j, ∑ i, g σ i j = 0) ∧ (∀ σ i j, |g σ i j| ≤ B/s) :=
  ⟨constante C ρ,positiva C hρ,fun {_} {D} h hf hc =>
    ⟨G D,ecuacion h hf hc hρ,centrada h hf hc hρ,cota h hf hc hρ⟩⟩

end
end ReinasNexos.Poisson
