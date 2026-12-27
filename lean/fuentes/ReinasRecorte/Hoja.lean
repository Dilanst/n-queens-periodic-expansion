import ReinasInserta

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

def perHoja {s : ℕ} (D : Fin s → Fin s → ℝ) : ℝ :=
  ∑ σ : Equiv.Perm (Fin s), ∏ i : Fin s, D i (σ i)

/-- La masa que se deja en cada permutación, incluidas las de peso cero. -/
def FibrasHoja (U : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (L : Finset ℕ)
    {s : ℕ} (D : Fin s → Fin s → ℝ) (q : ℝ) : Prop :=
  ∃ φ : Finset (Finset ℕ) → Equiv.Perm (Fin s),
    ∀ σ : Equiv.Perm (Fin s), (∑ X ∈ familiaFila U L,
      if φ X = σ then ∏ e ∈ X, w e else 0) =
      Real.exp q * ∏ i : Fin s, D i (σ i)

theorem masaDeFibras {U : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} {L : Finset ℕ}
    {s : ℕ} {D : Fin s → Fin s → ℝ} {q : ℝ} (h : FibrasHoja U w L D q) :
    masaActiva U w L = Real.exp q * perHoja D := by
  obtain ⟨φ,hφ⟩ := h
  unfold perHoja
  rw [Finset.mul_sum]
  simp_rw [← hφ]
  rw [sum_comm]
  unfold masaActiva Zfila
  rw [Complex.re_sum]
  simp
  apply Finset.sum_congr rfl
  intro X _
  rw [← Complex.ofReal_prod]
  rfl

/-- El término logarítmico de la permanente uniforme. -/
def logUnif (s : ℕ) := Real.log ((s.factorial:ℝ)/(s:ℝ)^s)

def Hhoja {s : ℕ} (D : Fin s → Fin s → ℝ) := (s:ℝ)^s * perHoja D / s.factorial

theorem normalizaHoja {s : ℕ} (hs : 0 < s) (D : Fin s → Fin s → ℝ) (q : ℝ) :
    Real.exp q * perHoja D = Real.exp (q + logUnif s) * Hhoja D := by
  unfold logUnif Hhoja
  have h₁ : (0:ℝ) < s := by exact_mod_cast hs
  have h₂ : (0:ℝ) < s.factorial := by positivity
  rw [Real.exp_add, Real.exp_log (by positivity)]
  field_simp
  ring

theorem uniformeExacta (s : ℕ) : Hhoja (fun _ _ : Fin s => (s:ℝ)⁻¹) = 1 := by
  by_cases hs : s = 0
  · subst s
    simp [Hhoja, perHoja, Fintype.card_perm]
  · have hh : (s:ℝ) ≠ 0 := by exact_mod_cast hs
    have h₂ : (0:ℝ) < s.factorial := by positivity
    simp [Hhoja, perHoja, Fintype.card_perm]
    field_simp

/-- Entrada gamma relativa en el mismo menor equilibrado. No se asume
    positividad de la masa de la hoja ni se toma su logaritmo. -/
def ControlHoja (U : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (L : Finset ℕ)
    (P l : ℝ) : Prop :=
  ∃ s : ℕ, 0 < s ∧ ∃ (D : Fin s → Fin s → ℝ) (q g δ : ℝ), FibrasHoja U w L D q ∧
    |Hhoja D * Real.exp (-g) - 1| ≤ δ ∧ δ ≤ 1/2 ∧
    |q + logUnif s + g - P| + 2*δ ≤ l

theorem hojaDeGamma {U : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} {L : Finset ℕ}
    {P l : ℝ} (h : ControlHoja U w L P l) : Encierra (masaActiva U w L) P l := by
  obtain ⟨s,hs,D,q,g,δ,hf,hd,he,hp⟩ := h
  have hh := anchoRelativo he hd
  have hpm := abs_le.mp (show |q + logUnif s + g - P| ≤ l-2*δ by linarith)
  unfold Encierra
  rw [masaDeFibras hf, normalizaHoja hs]
  constructor
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left hh.1 (Real.exp_pos _).le)
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [hpm.1]
  · refine le_trans (mul_le_mul_of_nonneg_left hh.2 (Real.exp_pos _).le) ?_
    rw [← Real.exp_add, Real.exp_le_exp]
    linarith [hpm.2]

end
end ReinasRecorte
