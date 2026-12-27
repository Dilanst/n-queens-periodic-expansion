import ReinasC2Avance.Escala
import ReinasC2Avance.Largos

/-! Se usa la misma función logarítmica para todas las prescripciones de
una máscara. La fracción de truncación precede a la elección de carga. -/
namespace ReinasC2Avance.Cortos
open Finset Filter Topology ReinasCierreDos ReinasUnion ReinasExtraccion
open ReinasNexos ReinasRecorte ReinasC2Paso ReinasEmpareja
open ReinasC2Paso.Aplicacion
open ReinasUnion.Norma (precio)
open ReinasUnion.Actividad (choque)
open ReinasEmpareja.Bosque (piezas)
open ReinasEmpareja.Local (Sitio)
open ReinasNexos.Factores (unionDe)
open ReinasC2Avance.Escala (Datos grado tasa Apto)
open ReinasC2Avance.Largos (h)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 4000
variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
  {M : Fin s → Fin s → ℝ} {d : ℕ} {κ a γ C α c₀ r B : ℝ} {R : Datos}
  {x : Campo.Vector s} {P f : Campo.Escalar s}

/-- Sólo para menores compatibles en la región corta. El coste de la
estimación exponencial y la función se fijan para la máscara completa. -/
def Gamma (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ) (a γ : ℝ)
    (f : Campo.Escalar s) : Prop :=
  ∀ U ⊆ A, ejesLibres U → (U.card:ℝ) ≤ a*s →
    f U ≤ U.card ∧ ∃ δ : ℝ, UnionFisica.factor M U = Real.exp (f U)*(1+δ) ∧
      |δ| ≤ Real.exp (-γ*s)

def serie (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (M : Fin s → Fin s → ℝ) (d : ℕ) (R : Datos) (κ a r : ℝ) (x : Campo.Vector s)
    (P f : Campo.Escalar s) : Prop :=
  ∃ (b : (l : ℕ) → (Fin l → Sitio s) → Campo.Escalar s) (w : ℕ → ℝ),
    let E := Campo.evalua x
    let W := Fisica.actividad D M E
    (∀ l ∈ Icc 2 (grado κ s), Cola.Mayor A Prod.fst d b w
      (Real.exp (-R.c) * Real.sqrt ((s:ℝ)*l)) (Real.exp (R.D*l))) ∧
    Cola.Mayor A Prod.fst d b w (r*s) (Real.exp (tasa κ*s)) ∧
    ∀ H ∈ Centrado.familias (choque D) (piezas D A), ejesLibres (unionDe H) → h H ≤ a*s →
    ∀ Y ⊆ A, Tendsto (fun n => Media.polinomio (choque D) W (piezas D A)
      Campo.t n b H Y) atTop
        (𝓝 (Real.exp (f (unionDe H)) * Real.exp (-(P Y + ∑ U ∈ H, E U Y))))

theorem error (hg : Gamma A M a γ f)
    {H : Finset (Finset (Sitio s))}
    (hH : H ∈ Centrado.familias (choque D) (piezas D A))
    (he : ejesLibres (unionDe H)) (hh : h H ≤ a*s)
    (hx : Punto.Bola A Prod.fst d x) (hP : precio A Prod.fst d P ≤ 4*B) :
    precio A Prod.fst d (fun Y => Fisica.correccion M (Campo.evalua x) P H Y -
      Real.exp (f (unionDe H)) * Real.exp (-(P Y + ∑ U ∈ H, Campo.evalua x U Y))) ≤
      Real.exp (4*B + 2*h H - γ*s) := by
  have hG : H ∈ UnionFisica.grupos D A := by
    simpa only [UnionFisica.grupos,Oblicuas.vale,Centrado.familias,mem_filter] using hH
  have hu : ((unionDe H).card:ℝ) ≤ h H := by
    rw [UnionFisica.abre,Largos.h,← Nat.cast_sum]
    exact Nat.cast_le.mpr card_biUnion_le
  obtain ⟨hl,δ,hd,hδ⟩ := hg _ (UnionFisica.cubre hG) he (hu.trans hh)
  unfold Fisica.correccion
  simp only [← sub_mul]
  rw [Derivada.homogenea]
  have hfac : |UnionFisica.factor M (unionDe H) - Real.exp (f (unionDe H))| ≤
      Real.exp (h H) * Real.exp (-γ*s) := by
    rw [hd,show Real.exp (f (unionDe H)) * (1+δ) - Real.exp (f (unionDe H)) =
        Real.exp (f (unionDe H))*δ by ring,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul (Real.exp_le_exp.mpr (hl.trans hu)) hδ (abs_nonneg _) (Real.exp_pos _).le
  refine (mul_le_mul hfac (Largos.exponencial H hx hP) (Norma.pago _ _ _ _) (by positivity)).trans ?_
  rw [← Real.exp_add,← Real.exp_add]
  exact le_of_eq (congrArg Real.exp (by ring))

theorem porTramos (hc : 1 ≤ c₀) (hr : 4*a ≤ r) (ha : 0 < a) (hα : 0 < α) (hC : 1 ≤ C)
    (hs : Apto C R κ a γ (c₀+2) α s)
    (hU : ∀ U ⊆ A, |UnionFisica.factor M U| ≤ Real.exp (c₀ * U.card))
    (hg : Gamma A M a γ f)
    (hx : Punto.Bola A Prod.fst d x)
    (hμ : Campo.volumen A d (Campo.gas D A M x) ≤ 2*masa s (α*C))
    (hP : precio A Prod.fst d P ≤ 4*masa s (α*C))
    (hser : serie D A M d R κ a r x P f) :
    Aplicacion.PorTramos D A M d (α*C) (c₀+2) x P := by
  obtain ⟨b,w,hb,hR,hf⟩ := hser
  refine ⟨grado κ s,b,w,R.D,R.c,hs.taylor,hs.momento,hb,?_⟩
  intro H hH he
  let q := masa s (α*C)
  let v := cola s (α*C) (c₀+2)
  have sn := Nat.cast_nonneg (α:=ℝ) s
  have hq : 0 ≤ q := by unfold q Aplicacion.masa Paso.gasto; have := zero_lt_one.trans_le hC; positivity
  have hv : v ≤ 0 := by
    have hε : 0 ≤ α*C := mul_nonneg hα.le (zero_le_one.trans hC)
    have h₁ : 0 ≤ Paso.gasto s (α*C) (1+(c₀+2)) := by unfold Paso.gasto; positivity
    have h₂ : 0 ≤ Paso.gasto s (α*C) (1+1) := by unfold Paso.gasto; positivity
    unfold v Aplicacion.cola
    linarith only [h₁,h₂]
  have lim : 1 + 4*q - v ≤ a*s :=
    hs.pago.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) sn)
  by_cases hh : h H ≤ a*s
  · have hγ : 1 + 4*q - v ≤ γ*s :=
      hs.pago.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_left _ _)) sn)
    have hκ : 1 + 4*q - v ≤ tasa κ*s :=
      hs.pago.trans (mul_le_mul_of_nonneg_right
        ((min_le_right _ _).trans (min_le_right _ _)) sn)
    have hmul : 0 ≤ c₀*h H := mul_nonneg (zero_le_one.trans hc) (Largos.hPos H)
    have hsz : 4*(a*s) ≤ r*s := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hr sn
    refine Or.inl ⟨_,r*s,Real.exp (tasa κ*s),hf H hH he hh,hR,?_,?_,?_,?_⟩
    · apply (Largos.volumen H hμ).trans
      change 2*q+h H ≤ r*s/2
      linarith only [lim,hv,hh,hsz,mul_nonneg ha.le sn]
    · exact mul_nonneg (le_trans (by positivity : 0 ≤ 4*a) hr) sn
    · apply (error hg hH he hh hx hP).trans
      apply Escala.mitad
      rw [← mul_sum]
      change 4*q+2*h H-γ*s+1 ≤ v+(c₀+2)*h H
      linarith only [hγ,hmul]
    · apply (Escala.geometrica κ s).trans
      apply Escala.mitad
      rw [← mul_sum]
      change -(tasa κ)*s+1 ≤ v+(c₀+2)*h H
      linarith only [hκ,hq,hmul,Largos.hPos H]
  · have hz : 4*q + (1+c₀)*h H + 1 ≤ v+(c₀+2)*h H := by
      linarith only [lim,lt_of_not_ge hh]
    exact Largos.largo H c₀ hc hx hμ hP (Largos.familia hc hU hH) hz _ b w

end
end ReinasC2Avance.Cortos
