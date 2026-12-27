import ReinasC2Cambio

/-! La carta del campo físico también expresa la masa de referencia
en la máscara completa. El control se toma en el argumento cero. -/
namespace ReinasC2Soportes.Ancla
open Finset Metric ReinasRecorte ReinasFisica
open ReinasEmpareja.Local (Sitio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

variable {s : ℕ} {A : Finset (Sitio s)} {C σ ζ χ δ : ℝ}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}

def valor (u v : Fin s → ℝ) (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ) :=
  Real.log ((∏ i, u i) * ∏ j, v j) + ReinasRecorte.logUnif s +
    (Gamma.campo P.H P.W 0).re

theorem anclaFina (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hlista : ReinasC2Gamma.Ventana.lista χ δ ζ s)
    (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ) :
    0 < perHoja M ∧
      2 * |ReinasEmpareja.Llegada.origen u v M - valor u v P| ≤ Real.exp (-(1/(2*δ))*s) := by
  have h := Fisico.deClase he hσ
  have hs := h.pos
  have hc := P.pos
  have hm : ∀ i j, 0 ≤ M i j := fun i j => (h.entrada i j).1
  have h0 : 0 ∈ ball (0 : Coordenadas.E s) (P.c*s) := mem_ball_self (by positivity)
  obtain ⟨x,hx,hh⟩ := Gamma.relativo P.carta h0 (Gamma.noNeg hm) P.compara.1
  have hx' : |x| ≤ 1/2 := hx.trans hlista.1
  have hp : 0 < 1+x := by linarith only [(abs_le.mp hx').1]
  have hz : perHoja M = Real.exp (logUnif s + (Gamma.campo P.H P.W 0).re) * (1+x) := by
    have ht := normalizaHoja hs M 0
    rw [Real.exp_zero,one_mul,zero_add,hh,← mul_assoc,← Real.exp_add] at ht
    exact ht
  have hl : |Real.log (1+x)| ≤ 2*|x| := by
    simpa using ReinasUnion.Llegada.dos hx' (show |(0:ℝ)| ≤ 1/2 by norm_num)
  have hd : ReinasEmpareja.Llegada.origen u v M - valor u v P = Real.log (1+x) := by
    rw [ReinasEmpareja.Llegada.origen,valor,hz,
      Real.log_mul (Real.exp_pos _).ne' hp.ne',Real.log_exp]
    ring
  constructor
  · rw [hz]
    exact mul_pos (Real.exp_pos _) hp
  rw [hd]
  exact le_trans (by linarith only [hl,hx] :
    2 * |Real.log (1+x)| ≤ 4*χ*Real.exp (-(s/δ))) hlista.2.1

theorem ancla (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hσ : σ < 1)
    (hlista : ReinasC2Gamma.Ventana.lista χ δ ζ s)
    (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ) :
    0 < perHoja M ∧
      |ReinasEmpareja.Llegada.origen u v M - valor u v P| ≤ Real.exp (-(1/(2*δ))*s) := by
  obtain ⟨hp,ht⟩ := anclaFina he hσ hlista P
  exact ⟨hp,(le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans ht⟩

end
end ReinasC2Soportes.Ancla
