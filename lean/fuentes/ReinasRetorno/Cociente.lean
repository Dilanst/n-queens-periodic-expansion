import ReinasTerna.Pares

/-! La identidad de menores del artículo 6 sobre los índices que quedan.
La misma normalización se utiliza en el menor y en la máscara entera. -/
namespace ReinasRetorno.Cociente
open Finset ReinasExtraccion ReinasRecorte ReinasEmpareja
open ReinasEmpareja.Local (Sitio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2100000
variable {s k : ℕ} {M : Fin s → Fin s → ℝ} {N D : Fin k → Fin k → ℝ}
  {U : Finset (Sitio s)}

def razon (s k : ℕ) : ℝ := (s:ℝ)^(s-k) * (k.factorial:ℝ) / s.factorial

theorem escala (s : ℕ) (a b : Fin k → ℝ)
    (h : ∀ i j, N i j = ((k:ℝ)/s * Real.exp (a i) * Real.exp (b j)) * D i j) :
    perHoja N = ((k:ℝ)/s)^k * Real.exp ((∑ i, a i) + ∑ j, b j) * perHoja D := by
  rw [perHoja,perHoja,mul_sum]
  refine sum_congr rfl fun σ _ => ?_
  simp_rw [h]
  rw [prod_mul_distrib,prod_mul_distrib,prod_mul_distrib,
    Equiv.prod_comp σ (fun j => Real.exp (b j)),prod_const,card_univ,Fintype.card_fin,
    Real.exp_add,Real.exp_sum,Real.exp_sum,mul_assoc (((k:ℝ)/s)^k)]

theorem normaliza (hs : 0 < s) (hk : 0 < k) (hks : k ≤ s)
    (a b : Fin k → ℝ)
    (h : ∀ i j, N i j = ((k:ℝ)/s * Real.exp (a i) * Real.exp (b j)) * D i j) :
    perHoja N / perHoja M =
      (Real.exp ((∑ i, a i) + ∑ j, b j) * razon s k) * (Hhoja D / Hhoja M) := by
  rw [escala s a b h]
  unfold razon Hhoja
  have hu : (0:ℝ) < s := by exact_mod_cast hs
  have hv : (0:ℝ) < k := by exact_mod_cast hk
  have hsf : (0:ℝ) < s.factorial := by positivity
  have hkf : (0:ℝ) < k.factorial := by positivity
  by_cases hm : perHoja M = 0
  · simp [hm]
  rw [div_pow,show (s:ℝ)^s = (s:ℝ)^(s-k)*(s:ℝ)^k by
    rw [← pow_add,Nat.sub_add_cancel hks]]
  field_simp
  ring

theorem relativo {x y ε : ℝ} (hx : |x| ≤ ε) (hy : |y| ≤ ε)
    (he : ε ≤ 1/2) :
    ∃ δ : ℝ, |δ| ≤ 4*ε ∧ (1+x)/(1+y) = 1+δ := by
  have hp : 1/2 ≤ 1+y := by linarith only [(abs_le.mp hy).1,he]
  have hy' : 0 < 1+y := by linarith
  have h0 := (abs_nonneg _).trans hx
  refine ⟨(x-y)/(1+y),?_,by field_simp⟩
  rw [abs_div,abs_of_pos hy',div_le_iff₀ hy']
  refine (abs_sub x y).trans ((add_le_add hx hy).trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hp h0]

/-- Las cantidades S, F y G son, respectivamente, el exponente de las
etiquetas vivas, el logaritmo factorial y el del aproximante gamma.
Para G se resta la evaluación g₀ de la misma máscara sin borrar. -/
def datos (N : Fin k → Fin k → ℝ) (s : ℕ) (S F G ε : ℝ) : Prop :=
  ∃ (D : Fin k → Fin k → ℝ) (a b : Fin k → ℝ) (x : ℝ),
    0 < k ∧ k ≤ s ∧
    (∀ i j, N i j = ((k:ℝ)/s * Real.exp (a i) * Real.exp (b j)) * D i j) ∧
    (∑ i, a i) + (∑ j, b j) = S ∧ Real.exp F = razon s k ∧
    |x| ≤ ε ∧ Hhoja D = Real.exp G * (1+x)

theorem inclusion (hU : ejesLibres U) (hs : 0 < s)
    {S F G g₀ ε : ℝ} (he : ε ≤ 1/2)
    (hM : ∃ y : ℝ, |y| ≤ ε ∧ Hhoja M = Real.exp g₀ * (1+y))
    (hN : datos (menor (U.image Prod.fst) (prolonga hU) M) s S F G ε) :
    ∃ δ : ℝ, |δ| ≤ 4*ε ∧
      pIncluye M U = (∏ x ∈ U, M x.1 x.2) * Real.exp (S+F+G-g₀) * (1+δ) := by
  obtain ⟨D,a,b,x,hk,hks,h,hS,hF,hx,hD⟩ := hN
  obtain ⟨y,hy,hM⟩ := hM
  obtain ⟨δ,hδ,eq⟩ := relativo hx hy he
  refine ⟨δ,hδ,?_⟩
  rw [inclusionMenor M hU,normaliza hs hk hks a b h,hS,← hF,hD,hM,
    mul_div_mul_comm,eq,Real.exp_sub,Real.exp_add,Real.exp_add]
  ring

end
end ReinasRetorno.Cociente
