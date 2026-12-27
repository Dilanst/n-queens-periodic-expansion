import ReinasC2Fisica.Ancla
import ReinasTransferencias.Origen

/-! Artículo 6, hoja sin borrados. El resolvente de las etiquetas en
el origen es el de la matriz axial completa. -/
namespace ReinasC2Fisica.Ancla
open ReinasCatalogo ReinasCatalogo.Masa ReinasFisica.Coordenadas
open ReinasComponentes.Llegada ReinasNudos Finset Metric
open scoped Classical Topology Matrix.L2OpNorm
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 1800

variable {s : ℕ}

/-- El precio tiene radio X y tamaño K+1, por el centrado de D. -/
theorem nucleo (K ρ X : ℝ) (hK : 1 ≤ K) (hX : 1 ≤ X) (hg : X*ρ < 1) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {s : ℕ} (D : Fin s → Fin s → ℝ),
      ReinasDiscos.Ancla.Clase D K ρ → ∀ z : ℂ, ‖z‖ ≤ X → ∀ i j : Lado s,
      AnalyticAt ℂ (fun y => Canonico.libre (Canonico.axial D) y i j) z ∧
      ‖Canonico.libre (Canonico.axial D) z i j‖ ≤ B/s := by
  have hK' : 1 ≤ K+1 := by linarith
  have hK0 := zero_le_one.trans hK'
  refine ⟨Disco.precio X (K+1) ρ, Disco.precioUno hX hK' hg, ?_⟩
  intro s D h z hz i j
  have hs : (0:ℝ) < s := by exact_mod_cast h.tam
  have hv : viva (0:E s) = fun _ => 1 := by
    funext l
    cases l <;> simp [viva,eje]
  have hi : Disco.izq (0:E s) = fun _ => 1 := by
    funext l
    simp [Disco.izq,hv]
  have hd : Disco.der (0:E s) = fun _ => 1 := by
    funext l
    simp [Disco.der,hv,hi]
  have hop : ‖Disco.sim (0:E s) (Canonico.axial D)‖ ≤ ρ := by
    rw [Disco.sim,hd,hi,Matrix.diagonal_one,one_mul,mul_one]
    exact ReinasTransferencias.Origen.original h.operador
  have heq : Disco.K (0:E s) (Canonico.axial D) =
      Canonico.libre (Canonico.axial D) := by
    funext u
    rw [Disco.K,Disco.den,Disco.base,hv,Matrix.diagonal_one,mul_one,Canonico.libre]
  have hm : ∑ t, ‖viva (0:E s) t‖ ≤ 3*s := by
    rw [hv,Fintype.sum_sum_type]
    simp <;> linarith
  have hentry (r c : Fin s) : ‖(centrada D (r,c):ℂ)‖ ≤ (K+1)/s := by
    have hx : ‖(D r c:ℂ)‖ ≤ K/s := by
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (h.entrada r c).1,
        le_div_iff₀ hs,mul_comm]
      exact (h.entrada r c).2
    simp only [centrada,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast]
    apply (norm_sub_le _ _).trans
    rw [norm_inv,Complex.norm_natCast,add_div,one_div]
    exact add_le_add hx le_rfl
  have ha : ∀ u v, ‖Canonico.axial D u v‖ ≤ (K+1)/s := by
    have h0 : ‖(0:ℂ)‖ ≤ (K+1)/s := by rw [norm_zero]; exact div_nonneg hK0 hs.le
    rintro (r|c) (r'|c')
    · exact h0
    · exact hentry r c'
    · exact hentry r' c
    · exact h0
  rw [← heq]
  exact ⟨Disco.analitica hop hg i j z (mem_closedBall_zero_iff.mpr hz),
    Disco.entrada h.tam hK0 hm ha hop hg hz i j⟩

end
end ReinasC2Fisica.Ancla
