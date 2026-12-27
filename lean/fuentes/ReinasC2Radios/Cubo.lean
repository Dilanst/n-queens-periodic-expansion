import ReinasC2Campo

namespace ReinasC2Radios.Cubo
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
variable {s : ℕ} {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {C σ ζ χ δ α : ℝ}

/-- Sólo las dos afirmaciones de RADIOS. No hay potencial físico, extremos
de Taylor en filas ni comparaciones con terminaciones en esta entrada. -/
def Analitica : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → ∀ hσ : σ < 1, ∀ ζ χ δ : ℝ, 0 < ζ → 0 < χ → 0 < δ →
    ∃ K a α₀ : ℝ, 0 < K ∧ (2*χ+1)/ζ ≤ K ∧ 0 < a ∧ a ≤ 1/8 ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ → ∀ᶠ s : ℕ in atTop,
    ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
    ∀ he : ReinasNexos.Escala.Equilibrio A C σ M u v,
    ∀ hp : ReinasFisica.Enlace.Fisica A M C σ ζ χ δ, ∀ d : ℕ,
    let P := ReinasC2Campo.Elegida.rama he hσ hp
    let q := Aplicacion.masa s (α*C)
    ReinasC2Campo.Empalme.Derivadas P d q K ∧
    ∀ μ, Campo.volumen A d μ ≤ 2*q → ReinasC2Campo.Empalme.Coeficientes P d a K μ

theorem precioDos {ι : Type} (A : Finset ι) (r : ι → Fin s) (d : ℕ) (f : Finset ι → ℝ) :
    normaSitios A f ≤ precio A r d f := by
  exact sum_le_sum fun U _ => mul_le_mul_of_nonneg_right
    (ReinasRealiza.Sitios.domina r d U) (abs_nonneg _)

/-- En el cubo físico el precio es lineal en el tamaño de la máscara.
El precio se obtiene antes de introducir la función sobre filas. -/
theorem logFisico {ε u₀ : ℝ} {d : ℕ}
    (hs : 0 < s) (hsym : Symmetric D) (hm : ∀ i j, 0 ≤ M i j)
    (he : 0 ≤ ε) (ha : Aplicacion.Cargas D A M ε u₀)
    {x : Campo.Vector s} (hx : Punto.Bola A Prod.fst d x) {p : Campo.Escalar s}
    (hp : precio A Prod.fst d p ≤ 4 * Aplicacion.masa s ε)
    (hw : Aplicacion.PorTramos D A M d ε u₀ x p) :
    let Z := activaMenor M (Oblicuas.legal D)
    (∀ Y ⊆ A, 0 < Z Y) ∧
    precio A Prod.fst d (fun Y => Real.log (Z Y)) ≤ 2*(s:ℝ)+1 := by
  intro Z
  obtain ⟨had,hF,herr⟩ := Aplicacion.suma hs hsym hm he ha hx
    (Aplicacion.porTramos hs he hw)
  obtain ⟨ht,ht',ht''⟩ := Actividad.particion hsym had ha.hc' he ha.hr'
  let T := piezasZ D A (Fisica.actividad D M (Campo.evalua x))
  let f := Fisica.error M (Campo.evalua x) p D A
  let q := fun Y => p Y + 1 * Real.log (T Y)
  have hq (Y) (hy : Y ⊆ A) : Z Y = Real.exp (q Y) * (1 + f Y) := by
    dsimp only [q]
    rw [one_mul,Real.exp_add,Real.exp_log (show 0 < T Y from ht Y hy)]
    exact hF Y hy
  obtain ⟨hz,_,hg⟩ := ReinasUnion.Norma.factoriza Z q hq herr
  have hp' : precio A Prod.fst d p ≤ (s:ℝ) := by
    simpa using hp.trans (ReinasC2Paso.Empalme.lineal (B:=0) le_rfl s s le_rfl ha.hr)
  have ht₁ : precio A Prod.fst d (fun Y => Real.log (T Y)) ≤ (s:ℝ) := ht'.trans ht''
  have hq' : precio A Prod.fst d q ≤ (s:ℝ)+s := by
    have hu := ReinasUnion.Norma.triangular A Prod.fst d p (fun Y => Real.log (T Y)) 1
    rw [abs_one,one_mul] at hu
    exact hu.trans (add_le_add hp' ht₁)
  refine ⟨hz,hg.trans ?_⟩
  change precio A Prod.fst d q + 2 * precio A Prod.fst d f ≤ _
  have hf : precio A Prod.fst d f ≤ 1/2 := herr
  linarith only [hq',hf]

theorem cubo (h : Analitica) (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ᶠ s : ℕ in atTop, ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      ∀ D : Sitio s → Sitio s → Prop, Symmetric D →
      Arbol.Carga D A M (α*C) →
      ∀ d : ℕ, let Z := activaMenor M (Oblicuas.legal D)
      (∀ Y ⊆ A, 0 < Z Y) ∧ precio A Prod.fst d (fun Y => Real.log (Z Y)) ≤ 2*(s:ℝ)+1 := by
  obtain ⟨ζ,χ,δ,hζ,hχ,hδ,hy⟩ := ReinasContraccion.Junta.gamma hC hσ
  obtain ⟨K,a₀,t₀,hK,hK',ha₀,h8,ht₀,hyp⟩ := h C σ hC hσ ζ χ δ hζ hχ hδ
  obtain ⟨c₀,hc,ht⟩ := Largos.uniforme C hC hσ
  let a₁ := ReinasC2Gamma.Carta.corto ζ C
  have ha₁ : 0 < a₁ := by unfold a₁ ReinasC2Gamma.Carta.corto; positivity
  let r₀ := 1/(2*K)
  have hr : 0 < r₀ := by unfold r₀; positivity
  obtain ⟨Δ,hΔ,hf⟩ := ReinasC2Avance.Escala.elige C (Radio.datos K (2*K))
  let κ := min Δ (r₀^2)
  have hk : 0 < κ := lt_min hΔ (by positivity)
  obtain ⟨a,ha,hle,har,hg⟩ := Radio.acorta (2*K) (lt_min ha₀ ha₁) hr hk
  obtain ⟨t,pt,he⟩ := hf κ hk (min_le_left _ _) a (1/(2*δ)) (c₀+2) ha (by positivity)
  obtain ⟨c,hc',hu⟩ := Arbol.umbralCosto (4+1) hC (β:=1/2) (by norm_num)
  obtain ⟨c',hc'',hu'⟩ := Arbol.umbralCosto (1+1) hC (β:=1/2) (by norm_num)
  obtain ⟨c₃,hc₃,hu₃⟩ := Arbol.umbralCosto (1+(c₀+2)) hC (β:=1/2) (by norm_num)
  refine ⟨min (min t₀ t) (min c (min c' c₃)),by positivity,?_⟩
  intro α hα hh
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp hh
  obtain ⟨h₃,h₄⟩ := hu α hα.le (le_min_iff.mp h₂).1
  obtain ⟨h₅,h₆⟩ := hu' α hα.le (le_min_iff.mp (le_min_iff.mp h₂).2).1
  obtain ⟨h₇,_⟩ := hu₃ α hα.le (le_min_iff.mp (le_min_iff.mp h₂).2).2
  filter_upwards [hy,ht,he α hα (le_min_iff.mp h₁).2,hyp α hα (le_min_iff.mp h₁).1,
    ReinasC2Gamma.Ventana.umbral hχ.le hδ hζ] with s hs₀ hU hs hdatos hv
  intro A M u v hM D hsym hca d
  have hp := (hs₀ _ M u v ζ le_rfl hM).1
  let P := ReinasC2Campo.Elegida.rama hM hσ hp
  have hram : Ramificada P := ReinasC2Campo.Elegida.ecuacion hM hσ hp
  obtain ⟨hder,hcoef⟩ := hdatos hM hp d
  have hq : 0 ≤ Aplicacion.masa s (α*C) := by
    unfold Aplicacion.masa Paso.gasto
    positivity
  have hreg := ReinasC2Campo.Empalme.regular hM hσ hram hζ hχ.le hq hK hK' hder
  have hε := mul_nonneg hα.le (zero_le_one.trans hC)
  have ha' : Aplicacion.Cargas D A M (α*C) (c₀+2) :=
    ⟨Arbol.resumen hM hε hca h₇,Arbol.resumen hM hε hca h₃,h₄,Arbol.resumen hM hε hca h₅,h₆⟩
  have hm := fun i j => (hM.1.entrada i j).1
  obtain ⟨x,hx,hμ,hfix,_,hP⟩ := Campo.existe hsym hm ha'.hc h₄
    (le_refl (Aplicacion.masa _ _)) hq (div_nonneg (abs_nonneg K) (Nat.cast_nonneg s)) hs.campo hs.contra hreg
  have hser := ReinasC2Campo.Empalme.serie hs.pos hK h8 hfix (hcoef _ hμ)
  have hgamma : Cortos.Gamma A M a (1/(2*δ)) (fun U => eleva P (fun i _ => Campo.t U i) ∅) := by
    intro U hu hu' hsize
    have hle' := hle.trans ((min_le_left a₀ a₁).trans h8)
    have ht' := hsize.trans (mul_le_mul_of_nonneg_right hle' (Nat.cast_nonneg _))
    have hh' : 8 * U.card ≤ s := by exact_mod_cast (show 8*(U.card:ℝ) ≤ s by linarith)
    simp only [restituye P U hh']
    exact ReinasC2Gamma.Carta.aplica hM hσ hζ hv P U hu hu'
      (hsize.trans (mul_le_mul_of_nonneg_right (hle.trans (min_le_right _ _)) (Nat.cast_nonneg _)))
  have htr := Cortos.porTramos hc (le_refl (4*a)) ha hα hC hs (hU hM) hgamma hx hμ hP
    (Radio.serie (K:=K) hs.pos hr ha har hk (min_le_right _ _) hg
      (Radio.cortaSerie (hle.trans (min_le_left _ _)) hser))
  exact logFisico hs.pos hsym hm hε ha' hx hP htr

theorem activada (h : Analitica) (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ᶠ s : ℕ in atTop, ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      ∀ D : Sitio s → Sitio s → Prop, Symmetric D →
      Arbol.Carga D A M (α*C) →
      ReinasRecorte.Carga A (activaMenor M (Oblicuas.legal D)) s (2*(s:ℝ)+2) := by
  obtain ⟨α₀,ht,hp⟩ := cubo h hC hσ
  refine ⟨α₀,ht,?_⟩
  intro α hα ha
  filter_upwards [hp α hα ha,eventually_gt_atTop 0] with s hs hs'
  intro A M u v he D hsym hd
  obtain ⟨hz,hg⟩ := hs he D hsym hd s
  exact ReinasRamas.Perdidas.desdeNorma hs' hz
    ((precioDos A Prod.fst s _).trans hg) (by linarith)

end
end ReinasC2Radios.Cubo
