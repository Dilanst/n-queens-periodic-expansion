import ControlMallas

/-! # El sistema en t de la familia de comparación de la raíz, para n fijo

Cerca de t = 0, con h la respuesta (`respuestaEscala`), Y la inversa de `matrizR n t` y s = 3 n q²/(1 − 4 n t q)
en las casillas y cero en las vacantes, q' = s − h · lectura(Y margen(s)). Es la unicidad de la proyección en la
métrica 1/h: q' y el segundo miembro son tangentes, y difieren de s en h por una lectura. Después, dos hechos de
una curva de matrices: Y' = −Y M' Y y (log det M)' = tr(Y M'). -/
namespace ReinasMalla
open Finset Filter Topology ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasPuente ReinasTasas ReinasTramo
open ReinasConjunto ReinasEnergia ReinasEstabilidad ReinasExistencia
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000

variable {n : ℕ}

/-- La fuente s del sistema. -/
def es_fuente (n : ℕ) (t : ℝ) : VectorR n := fun a =>
  if (inc n (raiz n) a).card = 4 then
    3*(n:ℝ)*familiaRaiz n t a^2/(1-4*((n:ℝ)*t)*familiaRaiz n t a) else 0

/-- La respuesta es positiva en todo punto estacionario. -/
theorem es_respuestaPos {t : ℝ} (h : EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t)) (a : Ind n (raiz n)) :
    0 < respuestaEscala n t a := by
  have hp := h.pos a
  unfold respuestaEscala
  split_ifs with hc
  · have hr := h.rango a hc
    exact div_pos (mul_pos hp (by linarith)) (by linarith)
  · exact hp

/-- La derivada de la lectura de un átomo es (q' − s)/h. -/
theorem es_derivLectura {t : ℝ} (h : EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t)) (a : Ind n (raiz n))
    (hd : DifferentiableAt ℝ (fun s => familiaRaiz n s a) t) :
    HasDerivAt (lecturaM n a) ((deriv (fun s => familiaRaiz n s a) t - es_fuente n t a)/respuestaEscala n t a)
      t := by
  have hp := h.pos a
  have hq := hd.hasDerivAt
  have hl := hq.log hp.ne'
  unfold lecturaM es_fuente respuestaEscala
  by_cases hc : (inc n (raiz n) a).card = 4
  · have hr := h.rango a hc
    have h1 : 1-(n:ℝ)*t*familiaRaiz n t a ≠ 0 := by
      have : 0 < 1-(n:ℝ)*t*familiaRaiz n t a := by linarith
      exact this.ne'
    have h4 : 1-4*((n:ℝ)*t)*familiaRaiz n t a ≠ 0 := by
      have : 0 < 1-4*((n:ℝ)*t)*familiaRaiz n t a := by linarith
      exact this.ne'
    have hu := (((hasDerivAt_id' t).const_mul (n:ℝ)).mul hq).const_sub 1
    simp only [if_pos hc]
    refine (hl.add ((hu.log h1).const_mul 3)).congr_deriv ?_
    have hp' := hp.ne'
    field_simp
    ring
  · simp only [if_neg hc,sub_zero]
    exact (hl.add_const 0)

/-- El proyector de la métrica 1/h, para pesos cualesquiera con matriz corregida invertible. -/
theorem es_proyector (hn : 0 < n) {q : VectorR n}
    (hd : (Matrix.of (corregida (inc n (raiz n)) q (polar n (raiz n)))).det ≠ 0) :
    EsProyector n q (LinearMap.toContinuousLinearMap (restaMargen (inc n (raiz n)) q
      (Matrix.of (corregida (inc n (raiz n)) q (polar n (raiz n))))⁻¹)) := by
  let a := inc n (raiz n)
  let g := polar n (raiz n)
  let W := Matrix.of (corregida a q g)
  have hWI : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hd)
  have hg : (∑ j, g j ^ 2) ≠ 0 := by
    unfold g
    rw [polarRaiz]
    positivity
  intro x
  let w := (W⁻¹).mulVec (ReinasMascara.margen a univ x)
  have hw : W.mulVec w = ReinasMascara.margen a univ x := by
    unfold w
    rw [Matrix.mulVec_mulVec,hWI,Matrix.one_mulVec]
  refine ⟨anulaCalibre (fq_nula n (raiz n)) hg hw,w,fun k => ?_⟩
  change x k - (x k - q k * ReinasMascara.lectura a w k) = _
  rw [sub_sub_cancel]

theorem es_analiticaCerca (hn : 128 ≤ n) : ∀ᶠ t : ℝ in 𝓝 0, ∀ a, AnalyticAt ℝ (fun s => familiaRaiz n s a) t :=
  eventually_all.mpr fun a => (fisAnalitica hn a).eventually_analyticAt

theorem es_detCerca (hn : 128 ≤ n) (hd : 0 < detFis n) : ∀ᶠ t : ℝ in 𝓝 0, (matrizR n t).det ≠ 0 := by
  have h : AnalyticAt ℝ (detEscala n) 0 := regularDet (M := matrizR n) (analiticaMatriz hn)
  exact h.continuousAt.eventually_ne (by rw [fo_detCero]; exact hd.ne')

/-- Sistema de las masas. -/
theorem es_sistema (hn : 128 ≤ n) (hd : 0 < detFis n) : ∀ᶠ t : ℝ in 𝓝 0, ∀ a,
    deriv (fun s => familiaRaiz n s a) t = es_fuente n t a - respuestaEscala n t a *
      ReinasMascara.lectura (inc n (raiz n))
        ((matrizR n t)⁻¹.mulVec (ReinasMascara.margen (inc n (raiz n)) univ (es_fuente n t))) a := by
  filter_upwards [eventually_eventually_nhds.mpr (puntoCerca hn),es_analiticaCerca hn,es_detCerca hn hd]
    with t hp ha hdet
  have h0 := hp.self_of_nhds
  have hdif (a) : DifferentiableAt ℝ (fun s => familiaRaiz n s a) t := (ha a).differentiableAt
  let v : VectorR n := fun a => deriv (fun s => familiaRaiz n s a) t
  have hv : Tangente v := by
    intro i
    let S := univ.filter (fun a => i ∈ inc n (raiz n) a)
    have h1 : HasDerivAt (fun s => ∑ a ∈ S, familiaRaiz n s a) (∑ a ∈ S, v a) t :=
      HasDerivAt.sum (A := fun a s => familiaRaiz n s a) fun a _ => (hdif a).hasDerivAt
    have h2 : (fun s => ∑ a ∈ S, familiaRaiz n s a) =ᶠ[𝓝 t] fun _ => (1:ℝ) := by
      filter_upwards [hp] with s hs using hs.eq i (mem_univ _)
    exact h1.unique ((hasDerivAt_const t (1:ℝ)).congr_of_eventuallyEq h2)
  have he (y : VectorR n) (hy : Tangente y) :
      ∑ a, y a * ((v a - es_fuente n t a)/respuestaEscala n t a) = 0 := by
    have h1 : HasDerivAt (fun s => ∑ a, y a * lecturaM n a s)
        (∑ a, y a * ((v a - es_fuente n t a)/respuestaEscala n t a)) t :=
      HasDerivAt.sum (A := fun a s => y a * lecturaM n a s) fun a _ =>
        (es_derivLectura h0 a (hdif a)).const_mul (y a)
    have h2 : (fun s => ∑ a, y a * lecturaM n a s) =ᶠ[𝓝 t] fun _ => (0:ℝ) := by
      filter_upwards [hp] with s hs
      obtain ⟨w,hw⟩ := potencialEnT hs
      rw [← parNulo hy (fun i => w i - 1)]
      refine sum_congr rfl fun a _ => ?_
      have e : ReinasMascara.lectura (inc n (raiz n)) (fun i => w i - 1) a =
          ReinasMascara.lectura (inc n (raiz n)) w a - ((inc n (raiz n) a).card : ℝ) := by
        simp [ReinasMascara.lectura,sum_sub_distrib]
      rw [e,← hw]
      unfold lecturaM
      ring
    exact h1.unique ((hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq h2)
  have key := determinaP (es_respuestaPos h0) (es_proyector (by omega) hdet) hv he
  exact fun a => congrFun key a

/-! ## La inversa y el logaritmo del determinante a lo largo de una curva -/

variable {r : ℕ} {M : ℝ → Matrix (Fin r) (Fin r) ℝ}

/-- La matriz de derivadas. -/
def es_prima (M : ℝ → Matrix (Fin r) (Fin r) ℝ) (t : ℝ) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => deriv (fun s => M s i j) t

theorem es_inversaAnalitica (h : ∀ i j, AnalyticAt ℝ (fun t => M t i j) 0) (hd : (M 0).det ≠ 0)
    (i j : Fin r) : AnalyticAt ℝ (fun t => (M t)⁻¹ i j) 0 := by
  simp only [Matrix.inv_def,Matrix.smul_apply,smul_eq_mul,Ring.inverse_eq_inv,Matrix.adjugate_apply]
  refine ((regularDet h).inv hd).fun_mul (regularDet (M := fun t => (M t).updateRow j (Pi.single i 1)) ?_)
  intro a b
  by_cases he : a = j
  · subst he
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne he]
    exact h a b

theorem es_todasAnaliticas (h : ∀ i j, AnalyticAt ℝ (fun t => M t i j) 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, AnalyticAt ℝ (fun s => M s i j) t :=
  eventually_all.mpr fun i => eventually_all.mpr fun j => (h i j).eventually_analyticAt

theorem es_inversaDeriv (h : ∀ i j, AnalyticAt ℝ (fun t => M t i j) 0) (hd : (M 0).det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ i j, deriv (fun s => (M s)⁻¹ i j) t = -((M t)⁻¹ * es_prima M t * (M t)⁻¹) i j := by
  have hc : ∀ᶠ t : ℝ in 𝓝 0, (M t).det ≠ 0 := (regularDet h).continuousAt.eventually_ne hd
  filter_upwards [eventually_eventually_nhds.mpr hc,es_todasAnaliticas h,
    es_todasAnaliticas (M := fun t => (M t)⁻¹) (es_inversaAnalitica h hd)] with t hc ha hb
  have h0 := hc.self_of_nhds
  let D := es_prima (fun s => (M s)⁻¹) t
  have hp : es_prima M t * (M t)⁻¹ + M t * D = 0 := by
    ext i j
    have h1 := ReinasInserta.derivaProducto (A := M) (B := fun s => (M s)⁻¹) (C := es_prima M t) (D := D)
      (fun i j => (ha i j).differentiableAt.hasDerivAt) (fun i j => (hb i j).differentiableAt.hasDerivAt) i j
    have h2 : (fun s => (M s * (M s)⁻¹) i j) =ᶠ[𝓝 t] fun _ => (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
      filter_upwards [hc] with s hs
      rw [Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hs)]
    exact h1.unique ((hasDerivAt_const t _).congr_of_eventuallyEq h2)
  have hD : D = -((M t)⁻¹ * es_prima M t * (M t)⁻¹) := by
    have h3 := congrArg ((M t)⁻¹ * ·) hp
    simp only [Matrix.mul_add,Matrix.mul_zero,← Matrix.mul_assoc] at h3
    rw [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h0),Matrix.one_mul] at h3
    exact eq_neg_of_add_eq_zero_right h3
  exact fun i j => congrFun (congrFun hD i) j

theorem es_logDet (h : ∀ i j, AnalyticAt ℝ (fun t => M t i j) 0) (hd : (M 0).det ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 0, deriv (fun s => Real.log (M s).det) t = ((M t)⁻¹ * es_prima M t).trace := by
  have hc : ∀ᶠ t : ℝ in 𝓝 0, (M t).det ≠ 0 := (regularDet h).continuousAt.eventually_ne hd
  filter_upwards [hc,es_todasAnaliticas h] with t hc ha
  have h1 := ReinasInserta.jacobiColumnas (A := M) (B := es_prima M t)
    (fun i j => (ha i j).differentiableAt.hasDerivAt)
  rw [(h1.log hc).deriv,Matrix.inv_def,Matrix.smul_mul,Matrix.trace_smul,Ring.inverse_eq_inv,smul_eq_mul,
    div_eq_inv_mul]

end
end ReinasMalla
