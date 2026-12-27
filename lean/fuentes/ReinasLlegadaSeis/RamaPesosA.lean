import ReinasLlegadaSeis.MasasComunes

/-!
# Rama con pesos · Parte A. Trayectoria de unas masas cualesquiera

La clase exterior usa la recta que va del fondo de torres a las masas de Poisson. Aquí el extremo es cualquier
familia q de masas no negativas con márgenes uno, difusión y brecha (`rpBase`), en una máscara L del catálogo
de D. Se obtienen la matriz invertible en el entorno del segmento (`rpTramo`) y el equilibrio regular de cada
hija (`rpHija`), con las mismas constantes que en la clase exterior.
-/

namespace ReinasLlegadaSeis
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasRefina (ejesF ejesC)
open ReinasMetas.Exterior (Margen Borde equilibrioPadre)
open ReinasDoble.Equilibrio
open ReinasFirmada (Coerciva entorno entornoAbierto entornoInicio entornoAcotado costeTubo costeMinimo
  RegularEn coercivaOrigen coercivaTramo detCoerciva filasCoerciva inversaCorregida)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {n s j : ℕ} {D L : Finset ℕ} {q : Finset ℕ → ℝ} {B K γ : ℝ}

/-- Recta del fondo de torres a las masas q de la máscara L. -/
def rpVia (n s : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) : Finset ℕ → ℂ → ℂ :=
  recorrido (fibrasFila U L) (ejesF n L) (ejesC n L) s q

/-- Matriz axial de la trayectoria. -/
def rpGram (n s : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) (z : ℂ) : Matrix L L ℂ :=
  gramAxial U L (ejesF n L) (ejesC n L) s (rpVia n s U L q) z

/-- Lo que se usa del extremo: fondo axial, masas con márgenes uno, difusión y brecha. -/
structure rpBase (n s : ℕ) (D L : Finset ℕ) (q : Finset ℕ → ℝ) (B γ : ℝ) : Prop where
  fondo : FondoAxial (catalogo n D) L (ejesF n L) (ejesC n L) s
  pos : ∀ a ∈ fibrasFila (catalogo n D) L, 0 ≤ q a
  eq : ∀ i ∈ L, ∑ a ∈ fibrasFila (catalogo n D) L with i ∈ a, q a = 1
  dif : ∀ a ∈ fibrasFila (catalogo n D) L, 1 < a.card → q a ≤ B/s
  brecha : Coerciva (rpGram n s (catalogo n D) L q 1) γ

theorem rpExtremo (U : Atomos) (a : Finset ℕ) (ha : a ∈ fibrasFila U L) : rpVia n s U L q a 1 = (q a : ℂ) := by
  simp [rpVia,recorrido,ha]

theorem rpAnalitica (U : Atomos) (a : Finset ℕ) (z : ℂ) : AnalyticAt ℂ (rpVia n s U L q a) z :=
  analiticoRecorrido _ _ _ _ _ _ _

theorem rpRegular (U : Atomos) (a : Finset ℕ) (T : Set ℂ) : DifferentiableOn ℂ (rpVia n s U L q a) T :=
  fun z _ => (rpAnalitica U a z).differentiableAt.differentiableWithinAt

theorem rpPadre (h : rpBase n s D L q B γ) (hB : 1 ≤ B) :
    OrigenPlano (catalogo n D) L (ejesF n L) (ejesC n L) s (rpVia n s (catalogo n D) L q) ∧
    Calibre (catalogo n D) L (rpVia n s (catalogo n D) L q) (rpVia n s (catalogo n D) L q) (fun _ _ => 0) ∧
    (∀ z, Margen (catalogo n D) L (rpVia n s (catalogo n D) L q) z) ∧
    Borde (catalogo n D) L (rpVia n s (catalogo n D) L q) s 1 B :=
  equilibrioPadre h.fondo (Subset.refl _) h.pos h.eq hB h.dif

theorem rpCotas (h : rpBase n s D L q B γ) (hB : 1 ≤ B) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    (∀ a ∈ fibrasFila (catalogo n D) L, 1 < a.card → ‖rpVia n s (catalogo n D) L q a z‖ ≤ (5*B)/s) ∧
    (∀ i ∈ L, ∑ a ∈ ramaFila (catalogo n D) L i, ‖rpVia n s (catalogo n D) L q a z‖ ≤ 5) :=
  cotasFisicas h.pos hB h.dif (rpPadre h hB).2.2.1 hz

/-- En el segmento real los pesos son reales y no negativos. -/
theorem rpReal (h : rpBase n s D L q B γ) {t : ℝ} (ht : t ∈ Set.Icc (0:ℝ) 1) (a : Finset ℕ) :
    ∃ c : ℝ, 0 ≤ c ∧ rpVia n s (catalogo n D) L q a t = c := by
  let y := if a ∈ fibrasFila (catalogo n D) L then q a else 0
  let p := precioOrigen (ejesF n L) (ejesC n L) s a
  have hp : 0 ≤ p := by unfold p precioOrigen; split_ifs <;> positivity
  have hy : 0 ≤ y := by unfold y; split; exact h.pos _ (by assumption); exact le_rfl
  refine ⟨(1-t)*p + t*y,add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) hp) (mul_nonneg ht.1 hy),?_⟩
  by_cases h' : a ∈ fibrasFila (catalogo n D) L <;> simp [rpVia,recorrido,p,y,h']

theorem rpAfin (U : Atomos) (t : ℝ) (i k : L) : rpGram n s U L q t i k =
    ((1-t:ℝ):ℂ) * rpGram n s U L q 0 i k + (t:ℂ) * rpGram n s U L q 1 i k := by
  have he (a : Finset ℕ) : (if k.val ∈ a then rpVia n s U L q a t else 0) =
      ((1-t:ℝ):ℂ) * (if k.val ∈ a then rpVia n s U L q a 0 else 0) +
        (t:ℂ) * (if k.val ∈ a then rpVia n s U L q a 1 else 0) := by
    by_cases h : k.val ∈ a <;> simp [h,rpVia,recorrido]
  simp only [rpGram,gramAxial,entrada,he,sum_add_distrib,← mul_sum,Complex.ofReal_sub,Complex.ofReal_one]
  ring

theorem rpTramoReal (h : rpBase n s D L q B γ) (hB : 1 ≤ B) (hs : 0 < s) (ht : (L.card:ℝ) ≤ K*s)
    (hg : 0 < γ) (hg' : γ ≤ 1) (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (rpGram n s (catalogo n D) L q u).det ≠ 0 ∧
      filasC (rpGram n s (catalogo n D) L q u)⁻¹ (costeTubo B K γ) := by
  have hb := zero_le_one.trans hB
  have hm := (rpPadre h hB).2.2.1
  have h₀ : Coerciva (rpGram n s (catalogo n D) L q 0) γ := by
    unfold rpGram rpVia
    rw [gramPadre h.fondo (origenRecorrido _ _ _ _ _ _ _)]
    apply coercivaOrigen hg' (by positivity)
    intro i
    simp [ejePadre,apply_ite (starRingEnd ℂ)]
  have hh : Coerciva (rpGram n s (catalogo n D) L q u) γ :=
    coercivaTramo h₀ h.brecha hu.1 hu.2 (rpAfin _ u)
  have hu' : ‖(u:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact hu.2.trans (by norm_num)
  have h₂ := onceEntradas (ejesF n L) (ejesC n L) (Subset.refl (catalogo n D)) (hm u) hB (rpCotas h hB hu').1
  refine ⟨detCoerciva hg hh,fun i => (filasCoerciva hg hh (by positivity) h₂ i).trans ?_⟩
  rw [Fintype.card_coe]
  refine add_le_add (by norm_num : (1:ℝ) ≤ 2) (div_le_div_of_nonneg_right ?_ hg.le)
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 11*B/s)).trans_eq (by field_simp; ring)

/-- La matriz es invertible, con filas acotadas, en todo el entorno del segmento. -/
theorem rpTramo (h : rpBase n s D L q B γ) (hB : 1 ≤ B) (hs : 0 < s) (hk : 0 ≤ K) (ht : (L.card:ℝ) ≤ K*s)
    (hg : 0 < γ) (hg' : γ ≤ 1) : ∀ z ∈ entorno (costeTubo B K γ),
      (rpGram n s (catalogo n D) L q z).det ≠ 0 ∧
        filasC (rpGram n s (catalogo n D) L q z)⁻¹ (2*costeTubo B K γ) := by
  intro z hz
  have hA : 2 ≤ costeTubo B K γ := costeMinimo hB hk hg
  have hm := (rpPadre h hB).2.2.1
  have hc := Subset.refl (catalogo n D)
  rcases hz with hz|hz
  · have h₀ := arranque h.fondo hs (origenRecorrido (fibrasFila (catalogo n D) L) (catalogo n D) L (ejesF n L)
      (ejesC n L) s q)
    have ht' : ‖z-0‖ ≤ 1/(16*(2:ℝ)) := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).le.trans (by norm_num)
    obtain ⟨hd,hu⟩ := mueve (by norm_num : (0:ℝ)<2) hc h.pos hm z 0 ht' h₀.1 h₀.2
    exact ⟨hd,fun i => (hu i).trans (by linarith only [hA])⟩
  obtain ⟨t,ht',h'⟩ := Set.mem_iUnion₂.mp hz
  have he := Metric.mem_ball.mp h'
  rw [dist_eq_norm] at he
  obtain ⟨hd,hu⟩ := rpTramoReal h hB hs ht hg hg' t ht'
  exact mueve (by linarith : 0 < costeTubo B K γ) hc h.pos hm z t he.le hd hu

/-- Equilibrio de una hija, regular en todo el entorno. Vale también para las opciones de peso cero. -/
theorem rpHija (h : rpBase n s D L q B γ) (hB : 1 ≤ B) (hs : 1 < s) (hj : j ∈ ejesF n L) {d : Finset ℕ}
    (hd : d ∈ ramaFila (catalogo n D) L j) (hk : 0 ≤ K) (ht : (L.card:ℝ) ≤ K*s) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hu : 76800*(2*(2*costeTubo B K γ))^2*B ≤ s) :
    ∃ (v : ℕ → ℂ → ℂ) (y : Finset ℕ → ℂ → ℂ),
      OrigenPlano (catalogo n D) (L \ d) (ejesF n L ∩ (L \ d)) (ejesC n L ∩ (L \ d)) (s-1) y ∧
      (∀ i ∈ L \ d, AnalyticAt ℂ (v i) 0) ∧
      Calibre (catalogo n D) (L \ d) (rpVia n s (catalogo n D) L q) y v ∧
      (∀ᶠ z in 𝓝 (0:ℂ), Margen (catalogo n D) (L \ d) y z) ∧
      Borde (catalogo n D) (L \ d) y (s-1) (1/64) (20*B) ∧ (∀ i, ‖v i 0‖ ≤ 1/8) ∧
      RegularEn n (s-1) D (L \ d) (ejesF n L ∩ (L \ d)) (ejesC n L ∩ (L \ d)) y v (costeTubo B K γ) B s := by
  let A := costeTubo B K γ
  let M := L \ d
  let P := ejesF n L ∩ M
  let Q := ejesC n L ∩ M
  let x := rpVia n s (catalogo n D) L q
  let G := gramAxial (catalogo n D) M P Q (s-1) x
  have hA : 2 ≤ A := costeMinimo hB hk hg
  have hK : 1 ≤ 2*(2*A) := by linarith
  have hD := entornoAbierto A
  have hZ := entornoAcotado hA
  have h₀ : (0:ℂ) ∈ entorno A := entornoInicio A (Metric.mem_closedBall_self (by norm_num))
  have hc := Subset.refl (catalogo n D)
  have hy := Subset.refl (fibrasFila (catalogo n D) L)
  have hm : ∀ z, Margen (catalogo n D) L x z := (rpPadre h hB).2.2.1
  have he (z) (hz : z ∈ entorno A) : (G z).det ≠ 0 ∧ filasC (G z)⁻¹ (2*(2*A)) := by
    obtain ⟨h₁,h₂⟩ := rpTramo h hB (by omega) hk ht hg hg' z hz
    obtain ⟨h₃,h₄⟩ := rpCotas h hB (hZ z hz)
    exact comprimeHija hc hd hs hB (show 1 ≤ 2*A by linarith) hu h₁ h₂
      (onceEntradas _ _ hc (hm z) hB h₃) (veintiuno h.fondo (by omega) hc h₄)
      (diferenciaGram h.fondo hc hj hd hs hB h₃)
  obtain ⟨v,hv,hcal,hv'⟩ := equilibrioGram h.fondo hc hy h.pos h.eq hB h.dif hj hd hs
    hD hZ hK hu (fun z hz => (he z hz).1) (fun z hz => (he z hz).2)
  obtain ⟨h₁,h₂⟩ := umbralHija hs hB hK hu
  refine ⟨fun i z => v z i,corrige x v,?_,fun i _ => (hv i).analyticAt (hD.mem_nhds h₀),
    hcal,?_,?_,?_,hv,?_,?_⟩
  · exact origenReducido (origenHija h.fondo hj hd (origenRecorrido _ _ _ _ _ _ _) (hv' 0 h₀).2.2)
  · exact (eventually_mem_set.mpr (hD.mem_nhds h₀)).mono (fun z h => (hv' z h).2.2)
  · exact bordeHija (d:=d) hc h.pos hB h.dif hm hs hK hu hZ (by norm_num)
      (entornoInicio A) hv (fun z h => (hv' z h).1)
  · intro i
    exact ((hv' 0 h₀).1 i).trans (by linarith only [h₁])
  · intro e
    have hv₁ : DifferentiableOn ℂ (fun z => lee (v z) e) (entorno A) := DifferentiableOn.sum fun i _ => hv i
    exact (rpRegular (catalogo n D) e (entorno A)).mul hv₁.cexp
  intro z hz
  have hw' : ∀ i ∈ M, ∑ a ∈ ramaFila (catalogo n D) M i, ‖x a z‖ ≤ 5 := by
    intro i hi
    have h₃ : ramaFila (catalogo n D) M i ⊆ ramaFila (catalogo n D) L i :=
      fun _ h => mem_filter.mpr ⟨restriccion _ L d (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    exact (sum_le_sum_of_subset_of_nonneg h₃ (fun _ _ _ => norm_nonneg _)).trans
      ((rpCotas h hB (hZ z hz)).2 i (mem_sdiff.mp hi).1)
  refine ⟨(hv' z hz).2.2,(hv' z hz).1,?_⟩
  exact inversaCorregida (R:=P) (C:=Q) (s:=s-1) hc hw' hK (hv' z hz).1 h₁ h₂ (he z hz).1 (he z hz).2

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.rpHija
