import ReinasC2Soportes.Bloque
import ReinasC2Soportes.Ancla
import ReinasC2Soportes.Tasa

namespace ReinasC2Soportes.Modelo
open ReinasRealiza.Empalme (largo reserva)
open ReinasRealiza.Puente (extremo)
open ReinasRealiza.Sitios (normada fisica cubierta)
open ReinasOperador (gradoAux)
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasEmpareja.Local (Sitio)
open ReinasUnion.Norma (precio)
open ReinasC2Paso ReinasCierreDos ReinasC2Avance
open ReinasSaldo ReinasContraccion ReinasFisica ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasUnion.Actividad (Admite piezasZ)
open ReinasUnion
open scoped Classical
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 3700
variable {s d : ℕ} {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {C σ ζ χ δ α : ℝ}


open ReinasC2Radios.Franja
open ReinasC2Gamma

def valor (u v : Fin s → ℝ) (D : Sitio s → Sitio s → Prop)
    (p : ReinasC2Gamma.Carta.Datos A M ζ χ δ) (d : ℕ) :=
  Ancla.valor u v p + Conteo.corte A D (Bloque.aprox M D (Carta.valor p)) d

def precioTotal (s d : ℕ) : ℝ := 4*(2:ℝ)^d * (1+(s:ℝ)^2)^d

theorem minimo (s d : ℕ) : 4 ≤ precioTotal s d := by
  have ht : (1:ℝ) ≤ 2^d := one_le_pow₀ (by norm_num)
  have hs : (1:ℝ) ≤ (1+(s:ℝ)^2)^d := one_le_pow₀ (by nlinarith)
  unfold precioTotal
  exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 4) ht).trans
    (le_mul_of_one_le_right (by positivity) hs)

/-- Error común procedente de los menores, incluido el vacío. -/
theorem comun (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (hσ : σ < 1) (hz : 0 < ζ) (hd : 0 < δ)
    (ht : Ventana.lista χ δ ζ s) (p : Carta.Datos A M ζ χ δ)
    (hk : (d:ℝ) ≤ Carta.corto ζ C*s)
    (hq : (d:ℝ)*(2*Real.exp 1*C/s) ≤ 1/8) :
    0 < perHoja M ∧
    |ReinasEmpareja.Llegada.origen u v M + saldo A D M d - valor u v D p d| ≤
      (precioTotal s d * Real.exp (-(1/(2*δ))*s))/2 := by
  obtain ⟨hp,h₀⟩ := Ancla.ancla he hσ ht p
  have hg := Carta.aplica he hσ hz ht p
  have h := Bloque.conjunto (D:=D) he hσ hp (by positivity) hg (Carta.vacia he hσ p) hk hq
  have hm := mul_le_mul_of_nonneg_right (minimo s d)
    (Real.exp_pos (-(1/(2*δ))*s)).le
  refine ⟨hp,?_⟩
  unfold valor
  rw [add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  unfold precioTotal at hm ⊢
  linarith only [h₀,h,hm,Real.exp_pos (-(1/(2*δ))*s)]

theorem reservaExtra {b γ a : ℝ} (hb : 0 < b) (hb1 : b < 1)
    (hC : 1 ≤ C) (hγ : 0 < γ) (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop,
      let d := ReinasRealiza.Empalme.largo n 2 1
      let s := n - parada b n
      (d:ℝ) ≤ a*s ∧ (d:ℝ)*(2*Real.exp 1*C/s) ≤ 1/8 ∧
      precioTotal s d * Real.exp (-γ*s) ≤ (1/(n:ℝ))*pesoOrden n 2 1 := by
  obtain ⟨N,hN⟩ := ReinasTrayecto.corte hb hb1
  have hγ' : 0 < γ/2 := by positivity
  filter_upwards [Tasa.tasa hb hb1 zero_lt_one 2 hC hγ' ha,
    eventually_gt_atTop 0,eventually_ge_atTop N,
    ReinasInserta.potenciaLogFila (mul_pos hγ' hb) 1 1] with n h hn ht hl
  let s := n - parada b n
  let d := ReinasRealiza.Empalme.largo n 2 1
  have hs : b*(n:ℝ) ≤ s := (hN n ht hn).2.2 _ le_rfl
  have hn' : 0 < (n:ℝ) := by positivity
  rw [pow_one,one_mul,mul_assoc] at hl
  have he : Real.exp (-(γ/2)*s) ≤ 1/(n:ℝ) := by
    rw [neg_mul,Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le hn' ((Real.log_le_iff_le_exp hn').mp
      (hl.trans (mul_le_mul_of_nonneg_left hs hγ'.le)))
  refine ⟨h.1,h.2.1,?_⟩
  change precioTotal s d * Real.exp (-γ*s) ≤ _
  rw [show -γ*(s:ℝ) = -(γ/2)*s + -(γ/2)*s by ring,Real.exp_add,mul_left_comm]
  exact mul_le_mul he h.2.2 (mul_nonneg (by unfold precioTotal; positivity)
    (Real.exp_pos _).le) (by positivity)

/-- La llegada se controla en todos los conjuntos de la misma máscara,
con una única carta, y sin una suposición sobre el error del logaritmo. -/
theorem efectivo (hC : 1 ≤ C) (hσ : σ < 1) (hz : 0 < ζ) (hx : 0 < χ)
    (hd : 0 < δ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∀ᶠ n : ℕ in atTop,
      let s := n - parada b n
      let d := ReinasRealiza.Empalme.largo n 2 1
      ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      ∀ D : Sitio s → Sitio s → Prop, Symmetric D →
      Arbol.Carga D A M (α*C) → ∀ p : Carta.Datos A M ζ χ δ,
      0 < perHoja M ∧ 0 < activaMenor M (Oblicuas.legal D) A ∧
      |ReinasEmpareja.Llegada.origen u v M + fisica M D A - valor u v D p d| ≤
        (2/(n:ℝ))*pesoOrden n 2 1 := by
  obtain ⟨α₀,hα₀,h⟩ := ReinasC2Cambio.cubo hC hσ
  refine ⟨α₀,hα₀,?_⟩
  intro α hα hα' b hb hb'
  have hc := zero_lt_one.trans_le hC
  have ha : 0 < Carta.corto ζ C := by unfold Carta.corto; positivity
  have hinf := ReinasTransferencias.Llegada.tamano hb hb'
  filter_upwards [hinf.eventually (h α hα hα'),hinf.eventually (Ventana.umbral hx.le hd hz),
    reservaExtra hb hb' hC (by positivity : 0 < 1/(2*δ)) ha,
    eventually_gt_atTop 0] with n hcub ht hr hn
  let d := ReinasRealiza.Empalme.largo n 2 1
  try dsimp only
  intro A M u v he D hD hca p
  have hp := hcub he D hD hca d
  obtain ⟨hper,hf⟩ := comun (D:=D) he hσ hz hd ht p hr.1 hr.2.1
  have htail := orden hn (Nat.sub_le n (parada b n)) hD hp.2 (M:=M) (J:=2) (θ:=1)
  refine ⟨hper,hp.1 A (Subset.refl _),?_⟩
  have hprice := hf.trans (div_le_div_of_nonneg_right hr.2.2 (by norm_num : (0:ℝ) ≤ 2))
  rw [show ReinasEmpareja.Llegada.origen u v M + fisica M D A - valor u v D p d =
      (fisica M D A - saldo A D M d) +
      (ReinasEmpareja.Llegada.origen u v M + saldo A D M d - valor u v D p d) by ring]
  refine (abs_add_le _ _).trans ((add_le_add htail hprice).trans (le_of_eq ?_))
  ring

end
end ReinasC2Soportes.Modelo
