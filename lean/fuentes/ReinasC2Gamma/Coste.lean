import ReinasC2Avance
import Mathlib.Analysis.Complex.Schwarz

/-! Prescripciones cortas. El coste de los potenciales se estima sobre el
menor ya equilibrado. Las dos franjas borradas se restan antes de acotar. -/
namespace ReinasC2Gamma.Coste
open Finset Filter Metric ReinasExtraccion ReinasRecorte ReinasRetorno
open ReinasFisica ReinasFisica.Coordenadas
open scoped Classical
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 3400
variable {s k : ℕ} {M : Fin s → Fin s → ℝ} {C γ c δ B : ℝ}
  {a b : Campo s} {U : Finset (Sit s)}

theorem izqReal (he : ejesLibres U) (v : Fin s → ℝ) :
    (∑ i, v (izq U i)) = (∑ i, v i) - ∑ e ∈ U, v e.1 := by
  have hr := margen he (fun i => (v i : ℂ))
  rw [extraccion U (fun e => (v e.1 : ℂ))] at hr
  exact_mod_cast hr

theorem derReal (he : ejesLibres U) (v : Fin s → ℝ) :
    (∑ i, v (der he i)) = (∑ i, v i) - ∑ e ∈ U, v e.2 := by
  have hr := margenDer he (fun i => (v i : ℂ))
  rw [extraccion U (fun e => (v e.2 : ℂ))] at hr
  exact_mod_cast hr

theorem interseccion (hm : Newton.Datos M C γ) (he : ejesLibres U) :
    (∑ i, ∑ j, M (izq U i) (der he j)) =
      s - 2*(U.card:ℝ) + ∑ e ∈ U, ∑ f ∈ U, M e.1 f.2 := by
  simp_rw [derReal he (M _),hm.filas]
  rw [sum_sub_distrib,izqReal he (fun i => ∑ f ∈ U, M i f.2)]
  rw [sum_comm (s:=univ) (t:=U)]
  simp only [hm.columnas,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one,
    vivos he,Nat.cast_sub (show U.card ≤ s by
      rw [← card_image_of_injOn he.1]
      exact (card_le_univ _).trans_eq (Fintype.card_fin _))]
  ring

theorem escalado (X Y : Fin k → Fin k → ℝ) (u v : Fin k → ℝ)
    (hp : ∀ i j, 0 ≤ Y i j) (hf : ∀ i, ∑ j, Y i j = 1) (hg : ∀ j, ∑ i, Y i j = 1)
    (hs : 0 < s) (hk : 0 < k)
    (h : ∀ i j, X i j = ((k:ℝ)/s * Real.exp (u i) * Real.exp (v j)) * Y i j) :
    (∑ i, u i) + (∑ j, v j) + k ≤ (s:ℝ)/k * ∑ i, ∑ j, X i j := by
  have he (i j : Fin k) : u i * Y i j + v j * Y i j + Y i j ≤ (s:ℝ)/k * X i j := by
    rw [h i j,show (s:ℝ)/k * ((k/s * Real.exp (u i) * Real.exp (v j)) * Y i j) =
      Real.exp (u i + v j) * Y i j by rw [Real.exp_add]; field_simp; ring]
    convert mul_le_mul_of_nonneg_right (Real.add_one_le_exp (u i + v j)) (hp i j) using 1
    ring
  have hy := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => he i j))
  simp only [sum_add_distrib,← mul_sum,hf,mul_one,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul] at hy
  rw [sum_comm (f:=fun i j => v j * Y i j)] at hy
  simpa only [← mul_sum,hg,mul_one] using hy

theorem potencial (hm : Newton.Datos M C γ) (hf : Fisico.Equilibrado M a b c δ)
    (he : ejesLibres U) (hu : (U.card:ℝ) < c*s) (ht : 8*C*(U.card:ℝ) ≤ s) :
    (S a b (borra U)).re ≤ (U.card:ℝ)/4 := by
  have hs := hm.pos
  have hs' : 0 < (s:ℝ) := by positivity
  have h₁ := hm.capacidad
  have hx : 8*(U.card:ℝ) ≤ s := by
    nlinarith only [ht,mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α:=ℝ) U.card)]
  have hc : U.card < s := Nat.cast_lt.mp (by linarith : (U.card:ℝ) < s)
  have hk : 0 < s - (U.image Prod.fst).card := by rw [vivos he]; omega
  obtain ⟨hrow,hcol⟩ := hf.balance U he hu
  have heq := escalado _ _ _ _ (Vivos.positiva (fun i j => (hm.entrada i j).1) he)
    hrow hcol hs hk (Vivos.escala M a b he hc)
  have hs0 : (∑ i, Vivos.ejeA a U i) + (∑ j, Vivos.ejeB b he j) =
      (S a b (borra U)).re := fisica a b he
  change _ ≤ _ * ∑ i, ∑ j, M (izq U i) (der he j) at heq
  rw [hs0,interseccion hm he,vivos he,Nat.cast_sub hc.le] at heq
  have ha : (∑ e ∈ U, ∑ f ∈ U, M e.1 f.2) ≤ (U.card:ℝ) * (U.card * (C/s)) := by
    simpa only [sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=U) (fun i _ => sum_le_sum (s:=U) (fun j _ => (hm.entrada i.1 j.2).2)))
  have hp : 0 < (s:ℝ) - U.card := sub_pos.mpr (Nat.cast_lt.mpr hc)
  apply le_of_add_le_add_right (heq.trans _)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp]
  have hq := mul_le_mul_of_nonneg_left ha hs'.le
  rw [show (s:ℝ)*(U.card*(U.card*(C/s))) = C * U.card * U.card by field_simp; ring] at hq
  nlinarith only [hq,mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg (α:=ℝ) U.card),
    mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α:=ℝ) U.card),
    sq_nonneg (U.card:ℝ)]

/-- Con la prescripción vacía los dos escalados se pueden comparar en
ambas direcciones, sin elegir un calibre de los potenciales. -/
theorem origen (hm : Newton.Datos M C γ) (hf : Fisico.Equilibrado M a b c δ)
    (hc : 0 < c) : (S a b 0).re = 0 := by
  let U : Finset (Sit s) := ∅
  have he : ejesLibres U := by
    constructor <;> intro x hx <;> simp [U] at hx
  have hs := hm.pos
  have hp : (U.card:ℝ) < c*s := by simp only [U,card_empty,Nat.cast_zero]; positivity
  have hle := potencial hm hf he hp (by simp [U])
  have hk : 0 < s - (U.image Prod.fst).card := by rw [vivos he]; simpa [U] using hs
  have hrow (i) : (∑ j, M (izq U i) (der he j)) = 1 := by
    rw [derReal he (M _),hm.filas]; simp [U]
  have hcol (j) : (∑ i, M (izq U i) (der he j)) = 1 := by
    rw [izqReal he (fun l => M l (der he j)),hm.columnas]; simp [U]
  have hi := escalado (s:=s) (Vivos.matriz M a b he) (fun i j => M (izq U i) (der he j))
    (fun i => -Vivos.ejeA a U i) (fun j => -Vivos.ejeB b he j)
    (fun i j => (hm.entrada _ _).1) hrow hcol hs hk (by
      intro i j
      unfold Vivos.matriz
      rw [neg_add,Real.exp_add,show ((s-(U.image Prod.fst).card:ℕ):ℝ) = (s:ℝ) by simp [U],
        div_self (by positivity : (s:ℝ) ≠ 0)]
      ring)
  simp only [(hf.balance U he hp).1, sum_neg_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,mul_one,vivos he,show s-U.card = s by simp [U],div_self (by positivity : (s:ℝ) ≠ 0),
    one_mul] at hi
  have hS : (∑ i, Vivos.ejeA a U i) + (∑ j, Vivos.ejeB b he j) =
      (S a b (borra U)).re := fisica a b he
  have h0 : borra U = 0 := by simp [borra,U]
  rw [h0] at hle hS
  exact le_antisymm (by simpa [U] using hle) (by linarith only [hi,hS])

theorem razon {h : ℕ} (hs : 0 < s) (hh : 8*h ≤ s) :
    Cociente.razon s (s-h) ≤ Real.exp ((h:ℝ)/4) := by
  induction h with
  | zero =>
    simp [Cociente.razon,show (s.factorial:ℝ) ≠ 0 by positivity]
  | succ h ih =>
    have hm : 0 < s-h := by omega
    have hp : (s:ℝ) / ↑(s-h) ≤ Real.exp (1/4) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      rw [div_le_iff₀ (by positivity : (0:ℝ) < ↑(s-h)),Nat.cast_sub (by omega : h ≤ s)]
      linarith only [(show 8*(h:ℝ) ≤ s by exact_mod_cast (show 8*h ≤ s by omega)),
        Nat.cast_nonneg (α:=ℝ) s]
    have recu : Cociente.razon s (s-(h+1)) =
        (s:ℝ) / ↑(s-h) * Cociente.razon s (s-h) := by
      unfold Cociente.razon
      rw [show s-(s-(h+1)) = h+1 by omega,show s-(s-h) = h by omega,pow_succ]
      have ht : (s-h).factorial = (s-h) * (s-(h+1)).factorial := by
        simpa only [show s - (h+1) + 1 = s-h by omega] using Nat.factorial_succ (s-(h+1))
      rw [ht,Nat.cast_mul]
      field_simp; ring
    rw [recu,Nat.cast_succ,show ((h:ℝ)+1)/4 = 1/4 + h/4 by ring,Real.exp_add]
    exact mul_le_mul hp (ih (by omega)) (by unfold Cociente.razon; positivity) (Real.exp_pos _).le

theorem factorial (hs : 0 < s) (hh : 8*U.card ≤ s) :
    Menores.ajuste s U ≤ (U.card:ℝ)/4 := by
  apply Real.exp_le_exp.mp
  rw [Menores.ajuste,Real.exp_log (by unfold Cociente.razon; positivity)]
  exact razon hs hh

end
end ReinasC2Gamma.Coste

/-! Una sola estimación en el disco de borrado y una sola reducción de tasa
para todas las cartas posteriores. -/
namespace ReinasC2Gamma.Ventana
open Finset Metric Filter ReinasFisica ReinasFisica.Coordenadas
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {s : ℕ} {H W : E s → ℂ} {c L B d ζ : ℝ} {U : Finset (Sit s)}

theorem regular (hg : Gamma.Carta H W (c*s) L) (hl : L+1 ≤ B)
    (hs : 2*(2*B+1) ≤ c*s) (ht : (U.card:ℝ) < c*s) :
    (Gamma.campo H W (borra U)).re - (Gamma.campo H W 0).re ≤ (U.card:ℝ)/2 := by
  by_cases h0 : U.card = 0
  · have hu := Finset.card_eq_zero.mp h0
    simp [hu,borra]
  have hu : 0 < (U.card:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
  let R := c*s/(U.card:ℝ)
  let f := fun z : ℂ => Gamma.campo H W (z • borra U)
  have hR : 1 < R := (one_lt_div hu).mpr ht
  have hr := zero_lt_one.trans hR
  have hr' : 0 < c*s := hu.trans ht
  have inner (z : ℂ) (hz : z ∈ ball (0:ℂ) R) : z • borra U ∈ ball (0:E s) (c*s) := by
    rw [mem_ball_zero_iff,norm_smul]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (tam U) (norm_nonneg z))
      ((lt_div_iff₀ hu).mp (mem_ball_zero_iff.mp hz))
  have hd : DifferentiableOn ℂ f (ball 0 R) := by
    intro z hz
    have hgx : DifferentiableAt ℂ (fun w : ℂ => w • borra U) z := differentiableAt_id.smul (differentiableAt_const _)
    exact ((Gamma.analitica hg _ (inner z hz)).differentiableAt.comp z hgx).differentiableWithinAt
  have hm : Set.MapsTo f (ball 0 R) (ball (f 0) (2*B+1)) := by
    intro z hz
    rw [mem_ball,dist_eq_norm]
    refine (norm_sub_le _ _).trans_lt ?_
    have h₁ : ‖f z‖ ≤ B := (Gamma.cota hg (inner z hz)).trans hl
    have h₂ : ‖f 0‖ ≤ B := (Gamma.cota hg (inner 0 (mem_ball_self hr))).trans hl
    linarith only [h₁,h₂]
  have h := Complex.dist_le_div_mul_dist_of_mapsTo_ball hd hm
    (show (1:ℂ) ∈ ball 0 R by simpa using hR)
  rw [dist_eq_norm, dist_zero_right,norm_one,mul_one] at h
  have hh := (Complex.re_le_norm _).trans h
  simp only [f,Complex.sub_re,one_smul,zero_smul] at hh
  refine hh.trans ((div_le_iff₀ hr).mpr ?_)
  rw [show (U.card:ℝ)/2 * R = c*s/2 by unfold R; field_simp; ring]
  linarith only [hs]

def lista (B d ζ : ℝ) (s : ℕ) : Prop :=
  B*Real.exp (-((s:ℝ)/d)) ≤ 1/2 ∧
  4*B*Real.exp (-((s:ℝ)/d)) ≤ Real.exp (-(1/(2*d))*s) ∧
  2*(2*B+1) ≤ ζ*s

theorem umbral (hb : 0 ≤ B) (hd : 0 < d) (hz : 0 < ζ) :
    ∀ᶠ s : ℕ in atTop, lista B d ζ s := by
  filter_upwards [ReinasRetorno.Menores.umbral B hd,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (4*B*(2*d)),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (2*(2*B+1)/ζ)]
    with s h ht ht'
  have hx := mul_nonneg hb (Real.exp_pos (-((s:ℝ)/d))).le
  refine ⟨by linarith only [hx,h.2],?_,?_⟩
  · have hu : 4*B ≤ Real.exp ((s:ℝ)/(2*d)) := by
      refine le_trans ?_ (Real.add_one_le_exp _)
      exact le_trans ((le_div_iff₀ (by positivity : 0 < 2*d)).mpr ht) (le_add_of_nonneg_right zero_le_one)
    calc
      _ ≤ Real.exp ((s:ℝ)/(2*d))*Real.exp (-((s:ℝ)/d)) :=
        mul_le_mul_of_nonneg_right hu (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; field_simp; ring
  · rw [mul_comm ζ]; exact (div_le_iff₀ hz).mp ht'

end
end ReinasC2Gamma.Ventana


