import ReinasContinuacion.FisicoMeta
import RamaCompletaConElMismoExtremo
import R15ParaLaRamaCompleta
import EulerPuntualEnLasCuatroFamilias
import LeyDeImagenDesdePruebasBorel
import CavidadDeUnaFibraFisica
import BalanceDeLaRamaEnTodasLasRaices
import IdentidadesDeLaDensidadSeparada

/-!
# P1: perfil de masa uno por transferencia desde la biblioteca del artículo 2

* `perfilUno : LeyPerfilUno`. El perfil de masa uno de HC2 (`existe_rama_normalizada_del_articulo` en x = 0:
  `EulerFisica` de masa uno, `ControlEspacial` y normalización) cumple `EsPerfilUno`, con sus factores
  prolongados a la recta por el recorte a su intervalo (`recorte`).
* `leyPerfilUnico : LeyPerfilUnico` (el nombre `perfilUnico` ya existe en `ReinasEstabilidad`, abierto aquí).
  Todo perfil que cumple `EsPerfilUno` da, tras normalizar sus factores axiales, un tablero medido de masa
  uno con control espacial; el criterio de estabilidad de HC2 (`criterio_R15_entre_parametros`) con x = y = 0
  da las mismas vacancias.

Comprobación campo a campo, sin discrepancias: forma producto (`EulerFisica.real`); márgenes unidad
(`integral_euler_en_rectas`); vacancias de sus oblicuas, también en los extremos (`euler_oblicua_puntual`);
cotas (`ControlEspacial`, y u ≤ 1 por la ecuación oblicua); Lipschitz (`ControlEspacial` y el recorte).
Sólo se escriben lemas puente: cambio de variables en las integrales de fibra, construcción del tablero
medido y paso de una masa exterior nula a la igualdad de los campos.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open ArticuloA.Perfil ArticuloA.Historias
open scoped Classical NNReal
noncomputable section
set_option maxHeartbeats 3000000

/-- El recorte de HC2 a un intervalo es 1-Lipschitz. -/
theorem fpf_recorteLip (i : Fin 4) (x y : ℝ) : |recorte i x - recorte i y| ≤ |x - y| := by
  unfold recorte
  refine (abs_min_sub_min_le_max _ _ _ _).trans ?_
  rw [sub_self, abs_zero]
  refine max_le (abs_nonneg _) ?_
  have h := abs_max_sub_max_le_abs x y (extremoIzq i)
  rwa [max_comm x, max_comm y] at h

/-- Cambio de variables: si la densidad de f es b·pesoContinuo p en el cuadrado, las cuatro integrales de
fibra de `EsPerfilUno` son las de HC2 multiplicadas por b. -/
theorem fpf_integrales (f : PerfilUno) (p : FactoresContinuos) (b : ℝ)
    (h : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1, densidadUno f r c = b * pesoContinuo p r c) :
    (∀ r ∈ Set.Icc (0:ℝ) 1, ∫ c in (0:ℝ)..1, densidadUno f r c = b * integralFisica p 0 r) ∧
    (∀ c ∈ Set.Icc (0:ℝ) 1, ∫ r in (0:ℝ)..1, densidadUno f r c = b * integralFisica p 1 c) ∧
    (∀ d ∈ Set.Icc (-1:ℝ) 1, ∫ r in (max 0 d)..(min 1 (1 + d)), densidadUno f r (r - d) =
      b * integralFisica p 2 d) ∧
    ∀ a ∈ Set.Icc (0:ℝ) 2, ∫ r in (max 0 (a - 1))..(min 1 a), densidadUno f r (a - r) =
      b * integralFisica p 3 a := by
  refine ⟨fun r hr => ?_, fun c hc => ?_, fun d hd => ?_, fun a ha => ?_⟩
  · show _ = b * ∫ t in (0:ℝ)..1, pesoContinuo p r t
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun c hc => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hc
    exact h r hr c hc
  · show _ = b * ∫ t in (0:ℝ)..1, pesoContinuo p t c
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun r hr => ?_)
    rw [Set.uIcc_of_le zero_le_one] at hr
    exact h r hr c hc
  · show _ = b * ∫ t in (0:ℝ)..(1 - |d|), pesoContinuo p (max d 0 + t) (max (-d) 0 + t)
    have hd' : |d| ≤ 1 := abs_le.mpr ⟨hd.1, hd.2⟩
    have e1 : max 0 d = max d 0 + 0 := by rw [add_zero, max_comm]
    have e2 : min 1 (1 + d) = max d 0 + (1 - |d|) := by
      rcases le_total 0 d with h0 | h0
      · rw [max_eq_left h0, abs_of_nonneg h0, min_eq_left (by linarith)]; ring
      · rw [max_eq_right h0, abs_of_nonpos h0, min_eq_right (by linarith)]; ring
    rw [e1, e2, ← intervalIntegral.integral_comp_add_left (fun r => densidadUno f r (r - d)) (max d 0),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hc : max d 0 + t - d = max (-d) 0 + t := by
      rcases le_total 0 d with h0 | h0
      · rw [max_eq_left h0, max_eq_right (by linarith)]; ring
      · rw [max_eq_right h0, max_eq_left (by linarith)]; ring
    simp only [hc]
    apply h
    · rcases le_total 0 d with h0 | h0
      · rw [max_eq_left h0]; rw [abs_of_nonneg h0] at ht; constructor <;> linarith [ht.1, ht.2]
      · rw [max_eq_right h0]; rw [abs_of_nonpos h0] at ht; constructor <;> linarith [ht.1, ht.2]
    · rcases le_total 0 d with h0 | h0
      · rw [max_eq_right (by linarith)]; rw [abs_of_nonneg h0] at ht; constructor <;> linarith [ht.1, ht.2]
      · rw [max_eq_left (by linarith)]; rw [abs_of_nonpos h0] at ht; constructor <;> linarith [ht.1, ht.2]
  · show _ = b * ∫ t in (0:ℝ)..(1 - |a - 1|), pesoContinuo p (max (a - 1) 0 + t) (1 - (max (-(a - 1)) 0 + t))
    have ha' : |a - 1| ≤ 1 := abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩
    have e1 : max 0 (a - 1) = max (a - 1) 0 + 0 := by rw [add_zero, max_comm]
    have e2 : min 1 a = max (a - 1) 0 + (1 - |a - 1|) := by
      rcases le_total 1 a with h0 | h0
      · rw [max_eq_left (by linarith), abs_of_nonneg (by linarith), min_eq_left h0]; ring
      · rw [max_eq_right (by linarith), abs_of_nonpos (by linarith), min_eq_right h0]; ring
    rw [e1, e2, ← intervalIntegral.integral_comp_add_left (fun r => densidadUno f r (a - r)) (max (a - 1) 0),
      ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t ht => ?_)
    rw [Set.uIcc_of_le (by linarith)] at ht
    have hc : a - (max (a - 1) 0 + t) = 1 - (max (-(a - 1)) 0 + t) := by
      rcases le_total 1 a with h0 | h0
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    simp only [hc]
    apply h
    · rcases le_total 1 a with h0 | h0
      · rw [max_eq_left (by linarith)]; rw [abs_of_nonneg (by linarith)] at ht
        constructor <;> linarith [ht.1, ht.2]
      · rw [max_eq_right (by linarith)]; rw [abs_of_nonpos (by linarith)] at ht
        constructor <;> linarith [ht.1, ht.2]
    · rcases le_total 1 a with h0 | h0
      · rw [max_eq_right (by linarith)]; rw [abs_of_nonneg (by linarith)] at ht
        constructor <;> linarith [ht.1, ht.2]
      · rw [max_eq_left (by linarith)]; rw [abs_of_nonpos (by linarith)] at ht
        constructor <;> linarith [ht.1, ht.2]

/-- Las ecuaciones de Euler de HC2 en masa uno, punto a punto en las cuatro familias. -/
theorem fpf_eulerTodas {P : TableroMedido} {p : FactoresContinuos} {b κ M L : ℝ} (e : EulerFisica P p 0 b)
    (sp : ControlEspacial p κ M L) (lp : 0 ≤ L) :
    ∀ i : Fin 4, ∀ t ∈ rangoF i, b * integralFisica p i t = 1 - holguraLinea p 0 i t := by
  intro i
  fin_cases i
  · exact integral_euler_en_rectas e sp lp 0 (by decide)
  · exact integral_euler_en_rectas e sp lp 1 (by decide)
  · exact euler_oblicua_puntual e sp lp false
  · exact euler_oblicua_puntual e sp lp true

theorem fpf_holguraRecta (p : FactoresContinuos) (i : Fin 4) (h : i.val < 2) (t : ℝ) :
    holguraLinea p 0 i t = 0 := by
  simp [holguraLinea, h]

theorem fpf_holguraOblicua (p : FactoresContinuos) (i : Fin 4) (h : ¬ i.val < 2) (t : ℝ) :
    holguraLinea p 0 i t = factorF p i t := by
  simp [holguraLinea, h]

/-- El perfil de HC2 como `PerfilUno`: cada factor se prolonga a la recta por el recorte a su intervalo. -/
def fpf_perfilDe (p : FactoresContinuos) (b : ℝ) : PerfilUno where
  b₀ := b
  fila := fun y => (factorF p 0 (recorte 0 y) : ℝ)
  columna := fun y => (factorF p 1 (recorte 1 y) : ℝ)
  resta := fun y => (factorF p 2 (recorte 2 y) : ℝ)
  suma := fun y => (factorF p 3 (recorte 3 y) : ℝ)

theorem fpf_dentro {r c : ℝ} (hr : r ∈ Set.Icc (0:ℝ) 1) (hc : c ∈ Set.Icc (0:ℝ) 1) :
    r ∈ rangoF 0 ∧ c ∈ rangoF 1 ∧ r - c ∈ rangoF 2 ∧ r + c ∈ rangoF 3 := by
  refine ⟨hr, hc, ?_, ?_⟩
  · show r - c ∈ Set.Icc (-1:ℝ) 1
    constructor <;> linarith [hr.1, hr.2, hc.1, hc.2]
  · show r + c ∈ Set.Icc (0:ℝ) 2
    constructor <;> linarith [hr.1, hr.2, hc.1, hc.2]

theorem fpf_densidadDe (p : FactoresContinuos) (b : ℝ) :
    ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
      densidadUno (fpf_perfilDe p b) r c = b * pesoContinuo p r c := by
  intro r hr c hc
  obtain ⟨h0, h1, h2, h3⟩ := fpf_dentro hr hc
  simp only [densidadUno, fpf_perfilDe, recorte_fijo 0 h0, recorte_fijo 1 h1, recorte_fijo 2 h2,
    recorte_fijo 3 h3, pesoContinuo]
  simp only [factorF]
  ring

/-- Lipschitz en toda la recta: el factor lo es en su intervalo y el recorte es 1-Lipschitz. -/
theorem fpf_lipRecorte {p : FactoresContinuos} {κ M L : ℝ} (sp : ControlEspacial p κ M L) (lp : 0 ≤ L)
    (i : Fin 4) : LipschitzWith ⟨L, lp⟩ (fun y => (factorF p i (recorte i y) : ℝ)) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [Real.dist_eq, Real.dist_eq]
  refine ((regular_familia sp i).oscilacion _ (recorte_dentro i x) _ (recorte_dentro i y)).trans ?_
  exact mul_le_mul_of_nonneg_left (fpf_recorteLip i x y) lp

/-- El perfil de masa uno de HC2 cumple `EsPerfilUno`, campo a campo. -/
theorem fpf_esPerfil {P : TableroMedido} {p : FactoresContinuos} {b κ M L : ℝ} (e : EulerFisica P p 0 b)
    (sp : ControlEspacial p κ M L) (kp : 0 < κ) (lp : 0 ≤ L) : EsPerfilUno (fpf_perfilDe p b) := by
  have eu := fpf_eulerTodas e sp lp
  obtain ⟨intF, intC, intD, intA⟩ := fpf_integrales (fpf_perfilDe p b) p b (fpf_densidadDe p b)
  have obl : ∀ i : Fin 4, ¬ i.val < 2 → ∀ t ∈ rangoF i, (factorF p i t : ℝ) = 1 - b * integralFisica p i t :=
    fun i hi t ht => by rw [eu i t ht, fpf_holguraOblicua p i hi]; ring
  have uno : ∀ i : Fin 4, ¬ i.val < 2 → ∀ y, (factorF p i (recorte i y) : ℝ) ≤ 1 := by
    intro i hi y
    rw [obl i hi _ (recorte_dentro i y)]
    have := integral_fisica_no_negativa p i _ (recorte_dentro i y)
    nlinarith [e.coef]
  have mins : ∀ i y, κ ≤ (factorF p i (recorte i y) : ℝ) :=
    fun i y => (regular_familia sp i).minimo _ (recorte_dentro i y)
  refine ⟨⟨⟨L, lp⟩, fpf_lipRecorte sp lp 0, fpf_lipRecorte sp lp 1, fpf_lipRecorte sp lp 2,
      fpf_lipRecorte sp lp 3⟩, ⟨e.coef, κ, kp, fun y => ⟨mins 0 y, mins 1 y, mins 2 y, mins 3 y⟩⟩,
      fun y => ⟨uno 2 (by decide) y, uno 3 (by decide) y⟩, fun r hr => ?_, fun c hc => ?_,
      fun d hd => ?_, fun a ha => ?_⟩
  · rw [intF r hr, eu 0 r hr, fpf_holguraRecta p 0 (by decide)]; ring
  · rw [intC c hc, eu 1 c hc, fpf_holguraRecta p 1 (by decide)]; ring
  · rw [intD d hd]
    show (factorF p 2 (recorte 2 d) : ℝ) = _
    rw [recorte_fijo 2 (show d ∈ rangoF 2 from hd), obl 2 (by decide) d hd]
  · rw [intA a ha]
    show (factorF p 3 (recorte 3 a) : ℝ) = _
    rw [recorte_fijo 3 (show a ∈ rangoF 3 from ha), obl 3 (by decide) a ha]

/-- P1, existencia: el perfil de masa uno construido en la biblioteca del artículo 2. -/
theorem perfilUno : LeyPerfilUno := by
  obtain ⟨P, p, b, κ, M, L, kp, _, _, lp, _, eq, sp⟩ := existe_rama_normalizada_del_articulo
  have z : (0:ℝ) ∈ Set.Icc (0:ℝ) (1/2) := ⟨le_rfl, by norm_num⟩
  have e : EulerFisica (P 0) (p 0) 0 (b 0) := by simpa using eq 0 z
  exact ⟨_, fpf_esPerfil e (sp 0 z) kp lp⟩

/-! ## Unicidad -/

theorem fpf_regularMono {I : Set ℝ} {f : ℝ → ℝ≥0} {κ L κ' L' : ℝ} (h : RegularEn I f κ L) (hk : κ' ≤ κ)
    (hL : L ≤ L') : RegularEn I f κ' L' :=
  ⟨fun x hx => hk.trans (h.minimo x hx),
    fun x hx y hy => (h.oscilacion x hx y hy).trans (mul_le_mul_of_nonneg_right hL (abs_nonneg _))⟩

theorem fpf_controlMono {p : FactoresContinuos} {κ M L κ' M' L' : ℝ} (h : ControlEspacial p κ M L)
    (hk : κ' ≤ κ) (hM : M ≤ M') (hL : L ≤ L') : ControlEspacial p κ' M' L' :=
  ⟨fpf_regularMono h.R hk hL, fpf_regularMono h.C hk hL, fpf_regularMono h.D hk hL,
    fpf_regularMono h.A hk hL, fun z hz => (h.Rmax z hz).trans hM, fun z hz => (h.Cmax z hz).trans hM,
    fun z hz => (h.Dmax z hz).trans hM, fun z hz => (h.Amax z hz).trans hM⟩

theorem fpf_control {p : FactoresContinuos} {κ M L : ℝ} (hr : ∀ i, RegularEn (rangoF i) (factorF p i) κ L)
    (hm : ∀ i s, (factorF p i s : ℝ) ≤ M) : ControlEspacial p κ M L :=
  ⟨hr 0, hr 1, hr 2, hr 3, fun z _ => hm 0 z, fun z _ => hm 1 z, fun z _ => hm 2 z, fun z _ => hm 3 z⟩

theorem fpf_recorteCont (i : Fin 4) : Continuous (recorte i) :=
  continuous_const.min (continuous_const.max continuous_id)

/-- Tablero medido de masa uno a partir de factores acotados y medibles que cumplen las ecuaciones de Euler
punto a punto. La ley de imagen se comprueba con la adjunción del producto de HC2, tras escalar los factores
a [0,1]. -/
theorem fpf_tablero {p : FactoresContinuos} {b M : ℝ} (bp : 0 < b) (Mp : 0 < M)
    (acot : ∀ i s, (factorF p i s : ℝ) ≤ M) (med : ∀ i, Measurable (fun s => (factorF p i s : ℝ)))
    (eu : ∀ i : Fin 4, ∀ t ∈ rangoF i, b * integralFisica p i t = 1 - holguraLinea p 0 i t) :
    ∃ P : TableroMedido, EulerFisica P p 0 b := by
  haveI : MeasureTheory.IsProbabilityMeasure ArticuloA.Perfil.unidad :=
    ⟨by simp [ArticuloA.Perfil.unidad, Real.volume_Icc]⟩
  haveI : MeasureTheory.IsProbabilityMeasure cuadrado := by unfold cuadrado; infer_instance
  -- factores escalados a [0,1]
  let F : Fin 4 → ℝ → ℝ := fun i s => (factorF p i s : ℝ) / M
  have Fnn : ∀ i s, 0 ≤ F i s := fun i s => div_nonneg (NNReal.coe_nonneg _) Mp.le
  have Fcap : ∀ i s, |F i s| ≤ 1 := fun i s => by
    rw [abs_of_nonneg (Fnn i s), div_le_one Mp]; exact acot i s
  have Fm : ∀ i, Measurable (F i) := fun i => (med i).div_const M
  let q := deCamposMedibles F
  have qF : camposFisicos q = F := campo_de_campos_medibles Fnn
  have pesoq : ∀ r c, pesoContinuo q r c = pesoContinuo p r c / M ^ 4 := by
    intro r c
    have e0 : (q.fila r : ℝ) = (p.fila r : ℝ) / M := congrFun (congrFun qF 0) r
    have e1 : (q.columna c : ℝ) = (p.columna c : ℝ) / M := congrFun (congrFun qF 1) c
    have e2 : (q.diagonal (r - c) : ℝ) = (p.diagonal (r - c) : ℝ) / M := congrFun (congrFun qF 2) (r - c)
    have e3 : (q.anti (r + c) : ℝ) = (p.anti (r + c) : ℝ) / M := congrFun (congrFun qF 3) (r + c)
    simp only [pesoContinuo, e0, e1, e2, e3]
    ring
  have intq : ∀ i s, integralFisica q i s = integralFisica p i s / M ^ 4 := by
    intro i s
    fin_cases i
    · show ∫ t in (0:ℝ)..1, pesoContinuo q s t = (∫ t in (0:ℝ)..1, pesoContinuo p s t) / M ^ 4
      simp only [pesoq, intervalIntegral.integral_div]
    · show ∫ t in (0:ℝ)..1, pesoContinuo q t s = (∫ t in (0:ℝ)..1, pesoContinuo p t s) / M ^ 4
      simp only [pesoq, intervalIntegral.integral_div]
    · show integralDesplazada q s false = integralDesplazada p s false / M ^ 4
      simp only [integralDesplazada, pesoq, intervalIntegral.integral_div]
    · show integralDesplazada q (s - 1) true = integralDesplazada p (s - 1) true / M ^ 4
      simp only [integralDesplazada, pesoq, intervalIntegral.integral_div]
  -- densidad y ocupaciones
  have pnn : ∀ r c, 0 ≤ pesoContinuo p r c := fun r c => by unfold pesoContinuo; positivity
  have pcap : ∀ r c, pesoContinuo p r c ≤ M ^ 4 := by
    intro r c
    unfold pesoContinuo
    have a0 := acot 0 r; have a1 := acot 1 c; have a2 := acot 2 (r - c); have a3 := acot 3 (r + c)
    change (p.fila r : ℝ) ≤ M at a0; change (p.columna c : ℝ) ≤ M at a1
    change (p.diagonal (r - c) : ℝ) ≤ M at a2; change (p.anti (r + c) : ℝ) ≤ M at a3
    calc (p.fila r : ℝ) * p.columna c * p.diagonal (r - c) * p.anti (r + c) ≤ M * M * M * M := by
          gcongr
      _ = M ^ 4 := by ring
  have pm : Measurable (fun z : ℝ × ℝ => pesoContinuo p z.1 z.2) := by
    have h0 : Measurable (fun z : ℝ × ℝ => (factorF p 0 z.1 : ℝ)) := (med 0).comp measurable_fst
    have h1 : Measurable (fun z : ℝ × ℝ => (factorF p 1 z.2 : ℝ)) := (med 1).comp measurable_snd
    have h2 : Measurable (fun z : ℝ × ℝ => (factorF p 2 (z.1 - z.2) : ℝ)) :=
      (med 2).comp (measurable_fst.sub measurable_snd)
    have h3 : Measurable (fun z : ℝ × ℝ => (factorF p 3 (z.1 + z.2) : ℝ)) :=
      (med 3).comp (measurable_fst.add measurable_snd)
    exact ((h0.mul h1).mul h2).mul h3
  let ν : ℝ × ℝ → ℝ≥0 := fun z => (b * pesoContinuo p z.1 z.2).toNNReal
  let m : Fin 4 → ℝ → ℝ≥0 := fun i s => (1 - holguraLinea p 0 i s).toNNReal
  have V : ∀ z, (ν z : ℝ) = b * pesoContinuo p z.1 z.2 :=
    fun z => Real.coe_toNNReal _ (mul_nonneg bp.le (pnn _ _))
  have hnn : ∀ i s, 0 ≤ holguraLinea p 0 i s := fun i s => by
    unfold holguraLinea; split_ifs <;> simp
  have mle : ∀ i s, (m i s : ℝ) ≤ 1 := fun i s => by
    simp only [m, Real.coe_toNNReal']
    exact max_le (by linarith [hnn i s]) zero_le_one
  have mval : ∀ i, ∀ s ∈ rangoF i, (m i s : ℝ) = b * integralFisica p i s := fun i s hs => by
    simp only [m]
    rw [← eu i s hs]
    exact Real.coe_toNNReal _ (mul_nonneg bp.le (integral_fisica_no_negativa p i s hs))
  have hm : ∀ i, Measurable (fun s => holguraLinea p 0 i s) := fun i => by
    unfold holguraLinea; exact measurable_const.mul (med i)
  have nm : Measurable ν := (pm.const_mul b).real_toNNReal
  have mm : ∀ i, Measurable (m i) := fun i => (measurable_const.sub (hm i)).real_toNNReal
  have ni : MeasureTheory.Integrable (fun z => (ν z : ℝ)) cuadrado := by
    refine integral_acotada_dual nm.coe_nnreal_real (M := b * M ^ 4) (fun z => ?_)
    rw [abs_of_nonneg (NNReal.coe_nonneg _), V]
    exact mul_le_mul_of_nonneg_left (pcap _ _) bp.le
  have mi : ∀ i, MeasureTheory.Integrable (fun s => (m i s : ℝ)) (marginalRef i) := fun i =>
    integral_acotada_dual (mm i).coe_nnreal_real (M := 1)
      (fun s => by rw [abs_of_nonneg (NNReal.coe_nonneg _)]; exact mle i s)
  have adj : ∀ i (w : ℝ → ℝ), Measurable w → (∀ s, ‖w s‖ ≤ 1) →
      ∫ z, (ν z : ℝ) * w (coord i z) ∂cuadrado = ∫ s, (m i s : ℝ) * w s ∂marginalRef i := by
    intro i w wm wb
    have base : ∫ z, pesoContinuo q z.1 z.2 * w (coord i z) ∂cuadrado =
        ∫ s, F i s * cavidadFisica F i s * w s ∂marginalRef i :=
      adjuncion_del_producto_borel Fnn Fcap Fm i w wm wb
    have cav : ∀ s, F i s * cavidadFisica F i s = integralFisica p i s / M ^ 4 := by
      intro s
      have h := factor_de_la_familia_por_su_cavidad q i s
      rw [qF] at h
      exact h.symm.trans (intq i s)
    have M4 : (M ^ 4 : ℝ) ≠ 0 := pow_ne_zero 4 Mp.ne'
    calc ∫ z, (ν z : ℝ) * w (coord i z) ∂cuadrado
        = ∫ z, (b * M ^ 4) * (pesoContinuo q z.1 z.2 * w (coord i z)) ∂cuadrado := by
          congr 1; funext z; rw [V z, pesoq]; field_simp; ring
      _ = (b * M ^ 4) * ∫ s, F i s * cavidadFisica F i s * w s ∂marginalRef i := by
          rw [MeasureTheory.integral_const_mul, base]
      _ = ∫ s, (b * integralFisica p i s) * w s ∂marginalRef i := by
          rw [← MeasureTheory.integral_const_mul]; congr 1; funext s; rw [cav]; field_simp; ring
      _ = ∫ s, (m i s : ℝ) * w s ∂marginalRef i := by
          refine MeasureTheory.integral_congr_ae ?_
          filter_upwards [linea_en_dominio i] with s hs
          rw [mval i s hs]
  have law : LeyMarginal ν m := ley_marginal_desde_pruebas_borel nm mm ni mi adj
  let P : TableroMedido := ⟨ν, m, law, ni, fun i => Filter.Eventually.of_forall (fun s => mle i s)⟩
  refine ⟨P, ⟨bp, ?_, Filter.Eventually.of_forall V, fun i => ?_⟩⟩
  · have one : ∀ x, (m 0 x : ℝ) = 1 := fun x => by
      simp only [m, fpf_holguraRecta p 0 (by decide) x, sub_zero, Real.toNNReal_one, NNReal.coe_one]
    have mass := masa_de_cada_linea law 0
    have ref : marginalRef 0 = ArticuloA.Perfil.unidad :=
      MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc
    change masaDensidad ν = 1 - ((0:ℝ≥0):ℝ)
    simpa [one, ref] using mass.symm
  · filter_upwards [linea_en_dominio i] with s hs
    change 1 - (m i s : ℝ) = holguraLinea p 0 i s
    rw [mval i s hs, eu i s hs]; ring

/-- Campos de un perfil: los axiales divididos por su integral; todos prolongados por el recorte. -/
def fpf_campos (f : PerfilUno) (A B : ℝ) : Fin 4 → ℝ → ℝ
  | 0 => fun s => f.fila (recorte 0 s) / A
  | 1 => fun s => f.columna (recorte 1 s) / B
  | 2 => fun s => f.resta (recorte 2 s)
  | 3 => fun s => f.suma (recorte 3 s)

/-- Un perfil que cumple `EsPerfilUno` da datos de HC2 en masa uno: tablero medido, control espacial y
normalización, con las mismas vacancias oblicuas. -/
theorem fpf_datos (f : PerfilUno) (hf : EsPerfilUno f) :
    ∃ (P : TableroMedido) (q : FactoresContinuos) (b κ M L : ℝ), 0 < κ ∧ 0 ≤ L ∧
      EulerFisica P q 0 b ∧ ControlEspacial q κ M L ∧ NormalizacionR15 q ∧
      (∀ i, Continuous (camposFisicos q i)) ∧
      (∀ y ∈ Set.Icc (-1:ℝ) 1, camposFisicos q 2 y = f.resta y) ∧
      ∀ y ∈ Set.Icc (0:ℝ) 2, camposFisicos q 3 y = f.suma y := by
  obtain ⟨K, lF, lC, lR, lS⟩ := hf.lipschitz
  obtain ⟨b0, c, cp, low⟩ := hf.positivo
  have Kn : (0:ℝ) ≤ K := NNReal.coe_nonneg K
  set A := ∫ y in (0:ℝ)..1, f.fila y with hA
  set B := ∫ y in (0:ℝ)..1, f.columna y with hB
  have cA : c ≤ A := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ => c) zero_le_one
      intervalIntegrable_const (lF.continuous.intervalIntegrable 0 1) (fun y _ => (low y).1)
    simpa using h
  have cB : c ≤ B := by
    have h := intervalIntegral.integral_mono_on (μ := MeasureTheory.volume) (f := fun _ => c) zero_le_one
      intervalIntegrable_const (lC.continuous.intervalIntegrable 0 1) (fun y _ => (low y).2.1)
    simpa using h
  have Ap : 0 < A := cp.trans_le cA
  have Bp : 0 < B := cp.trans_le cB
  let F := fpf_campos f A B
  have Fnn : ∀ i s, 0 ≤ F i s := by
    intro i s
    fin_cases i
    · exact div_nonneg (cp.le.trans (low _).1) Ap.le
    · exact div_nonneg (cp.le.trans (low _).2.1) Bp.le
    · exact cp.le.trans (low _).2.2.1
    · exact cp.le.trans (low _).2.2.2
  -- cota inferior común
  have den : 0 < 1 + A + B := by linarith
  have Fmin : ∀ i s, c / (1 + A + B) ≤ F i s := by
    have kA : c / (1 + A + B) ≤ c / A := div_le_div_of_nonneg_left cp.le Ap (by linarith)
    have kB : c / (1 + A + B) ≤ c / B := div_le_div_of_nonneg_left cp.le Bp (by linarith)
    have k1 : c / (1 + A + B) ≤ c := div_le_self cp.le (by linarith)
    intro i s
    fin_cases i
    · exact kA.trans (div_le_div_of_nonneg_right (low _).1 Ap.le)
    · exact kB.trans (div_le_div_of_nonneg_right (low _).2.1 Bp.le)
    · exact k1.trans (low _).2.2.1
    · exact k1.trans (low _).2.2.2
  -- cota superior común
  have Ffila : ∀ s, f.fila (recorte 0 s) ≤ f.fila 0 + K := by
    intro s
    have h : recorte 0 s ∈ Set.Icc (0:ℝ) 1 := recorte_dentro 0 s
    have d := lF.dist_le_mul (recorte 0 s) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg h.1] at d
    have d2 := (le_abs_self _).trans d
    have d3 : (K:ℝ) * recorte 0 s ≤ K := mul_le_of_le_one_right Kn h.2
    linarith
  have Fcol : ∀ s, f.columna (recorte 1 s) ≤ f.columna 0 + K := by
    intro s
    have h : recorte 1 s ∈ Set.Icc (0:ℝ) 1 := recorte_dentro 1 s
    have d := lC.dist_le_mul (recorte 1 s) 0
    rw [Real.dist_eq, Real.dist_eq, sub_zero, abs_of_nonneg h.1] at d
    have d2 := (le_abs_self _).trans d
    have d3 : (K:ℝ) * recorte 1 s ≤ K := mul_le_of_le_one_right Kn h.2
    linarith
  have t1 : 0 ≤ (f.fila 0 + K) / A := div_nonneg (by linarith [(low 0).1]) Ap.le
  have t2 : 0 ≤ (f.columna 0 + K) / B := div_nonneg (by linarith [(low 0).2.1]) Bp.le
  have Fmax : ∀ i s, F i s ≤ (f.fila 0 + K) / A + (f.columna 0 + K) / B + 1 := by
    intro i s
    fin_cases i
    · exact (div_le_div_of_nonneg_right (Ffila s) Ap.le).trans (by linarith)
    · exact (div_le_div_of_nonneg_right (Fcol s) Bp.le).trans (by linarith)
    · exact (hf.vacUno (recorte 2 s)).1.trans (by linarith)
    · exact (hf.vacUno (recorte 3 s)).2.trans (by linarith)
  -- Lipschitz común
  have kA : 0 ≤ K / A := div_nonneg Kn Ap.le
  have kB : 0 ≤ K / B := div_nonneg Kn Bp.le
  have Flip : ∀ i x y, |F i x - F i y| ≤ (K / A + K / B + K) * |x - y| := by
    have axial : ∀ (g : ℝ → ℝ) (j : Fin 4) (D : ℝ), 0 < D → LipschitzWith K g → K / D ≤ K / A + K / B + K →
        ∀ x y, |g (recorte j x) / D - g (recorte j y) / D| ≤ (K / A + K / B + K) * |x - y| := by
      intro g j D Dp lg hD x y
      have d := lg.dist_le_mul (recorte j x) (recorte j y)
      rw [Real.dist_eq, Real.dist_eq] at d
      have e : g (recorte j x) / D - g (recorte j y) / D = (g (recorte j x) - g (recorte j y)) / D := by ring
      rw [e, abs_div, abs_of_pos Dp]
      calc |g (recorte j x) - g (recorte j y)| / D ≤ K * |x - y| / D :=
            div_le_div_of_nonneg_right (d.trans (mul_le_mul_of_nonneg_left (fpf_recorteLip j x y) Kn)) Dp.le
        _ = K / D * |x - y| := by ring
        _ ≤ (K / A + K / B + K) * |x - y| := mul_le_mul_of_nonneg_right hD (abs_nonneg _)
    intro i x y
    fin_cases i
    · exact axial f.fila 0 A Ap lF (by linarith) x y
    · exact axial f.columna 1 B Bp lC (by linarith) x y
    · have h := axial f.resta 2 1 one_pos lR (by rw [div_one]; linarith) x y
      simpa only [div_one] using h
    · have h := axial f.suma 3 1 one_pos lS (by rw [div_one]; linarith) x y
      simpa only [div_one] using h
  -- factores de HC2
  let q := deCamposMedibles F
  have qF : camposFisicos q = F := campo_de_campos_medibles Fnn
  have hq : ∀ i s, (factorF q i s : ℝ) = F i s := fun i s => congrFun (congrFun qF i) s
  have reg : ∀ i, RegularEn (rangoF i) (factorF q i) (c / (1 + A + B)) (K / A + K / B + K) := fun i =>
    ⟨fun x _ => by rw [hq i x]; exact Fmin i x, fun x _ y _ => by rw [hq i x, hq i y]; exact Flip i x y⟩
  have ctrl := fpf_control reg (fun i s => by rw [hq i s]; exact Fmax i s)
  have Fc : ∀ i, Continuous (F i) := by
    intro i
    fin_cases i
    · exact (lF.continuous.comp (fpf_recorteCont 0)).div_const A
    · exact (lC.continuous.comp (fpf_recorteCont 1)).div_const B
    · exact lR.continuous.comp (fpf_recorteCont 2)
    · exact lS.continuous.comp (fpf_recorteCont 3)
  have cont : ∀ i, Continuous (camposFisicos q i) := fun i => by rw [qF]; exact Fc i
  have med : ∀ i, Measurable (fun s => (factorF q i s : ℝ)) := fun i => by
    show Measurable (camposFisicos q i); rw [qF]; exact (Fc i).measurable
  -- ecuaciones de Euler punto a punto
  have dens : ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ c' ∈ Set.Icc (0:ℝ) 1,
      densidadUno f r c' = (f.b₀ * A * B) * pesoContinuo q r c' := by
    intro r hr c' hc
    obtain ⟨h0, h1, h2, h3⟩ := fpf_dentro hr hc
    have e : pesoContinuo q r c' = F 0 r * F 1 c' * F 2 (r - c') * F 3 (r + c') := by
      show (factorF q 0 r : ℝ) * factorF q 1 c' * factorF q 2 (r - c') * factorF q 3 (r + c') = _
      rw [hq 0, hq 1, hq 2, hq 3]
    rw [e]
    show _ = (f.b₀ * A * B) * (f.fila (recorte 0 r) / A * (f.columna (recorte 1 c') / B) *
      f.resta (recorte 2 (r - c')) * f.suma (recorte 3 (r + c')))
    rw [recorte_fijo 0 h0, recorte_fijo 1 h1, recorte_fijo 2 h2, recorte_fijo 3 h3]
    simp only [densidadUno]
    field_simp
    ring
  obtain ⟨intF, intC, intD, intA⟩ := fpf_integrales f q (f.b₀ * A * B) dens
  have e0 : ∀ t ∈ rangoF 0, (f.b₀ * A * B) * integralFisica q 0 t = 1 - holguraLinea q 0 0 t :=
    fun t ht => by rw [← intF t ht, hf.filas t ht, fpf_holguraRecta q 0 (by decide)]; ring
  have e1 : ∀ t ∈ rangoF 1, (f.b₀ * A * B) * integralFisica q 1 t = 1 - holguraLinea q 0 1 t :=
    fun t ht => by rw [← intC t ht, hf.columnas t ht, fpf_holguraRecta q 1 (by decide)]; ring
  have e2 : ∀ t ∈ rangoF 2, (f.b₀ * A * B) * integralFisica q 2 t = 1 - holguraLinea q 0 2 t := by
    intro t ht
    rw [← intD t ht, fpf_holguraOblicua q 2 (by decide), hq 2]
    show _ = 1 - f.resta (recorte 2 t)
    rw [recorte_fijo 2 ht, hf.vacResta t ht]; ring
  have e3 : ∀ t ∈ rangoF 3, (f.b₀ * A * B) * integralFisica q 3 t = 1 - holguraLinea q 0 3 t := by
    intro t ht
    rw [← intA t ht, fpf_holguraOblicua q 3 (by decide), hq 3]
    show _ = 1 - f.suma (recorte 3 t)
    rw [recorte_fijo 3 ht, hf.vacSuma t ht]; ring
  have eu : ∀ i : Fin 4, ∀ t ∈ rangoF i, (f.b₀ * A * B) * integralFisica q i t = 1 - holguraLinea q 0 i t := by
    intro i
    fin_cases i
    · exact e0
    · exact e1
    · exact e2
    · exact e3
  -- normalización de los factores axiales
  have nq : NormalizacionR15 q := by
    have uni : ∀ g : ℝ → ℝ, ∫ s, g s ∂ArticuloA.Perfil.unidad = ∫ s in (0:ℝ)..1, g s := fun g => by
      rw [intervalIntegral.integral_of_le zero_le_one]; exact MeasureTheory.integral_Icc_eq_integral_Ioc
    intro i hi
    rw [uni]
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · calc ∫ s in (0:ℝ)..1, campoR15 q 0 s = ∫ s in (0:ℝ)..1, f.fila s / A := by
            refine intervalIntegral.integral_congr (fun s hs => ?_)
            rw [Set.uIcc_of_le zero_le_one] at hs
            show (factorF q 0 (recorte 0 s) : ℝ) = f.fila s / A
            rw [hq 0]
            show f.fila (recorte 0 (recorte 0 s)) / A = f.fila s / A
            rw [recorte_fijo 0 (show s ∈ rangoF 0 from hs), recorte_fijo 0 (show s ∈ rangoF 0 from hs)]
        _ = 1 := by rw [intervalIntegral.integral_div, ← hA, div_self Ap.ne']
    · calc ∫ s in (0:ℝ)..1, campoR15 q 1 s = ∫ s in (0:ℝ)..1, f.columna s / B := by
            refine intervalIntegral.integral_congr (fun s hs => ?_)
            rw [Set.uIcc_of_le zero_le_one] at hs
            show (factorF q 1 (recorte 1 s) : ℝ) = f.columna s / B
            rw [hq 1]
            show f.columna (recorte 1 (recorte 1 s)) / B = f.columna s / B
            rw [recorte_fijo 1 (show s ∈ rangoF 1 from hs), recorte_fijo 1 (show s ∈ rangoF 1 from hs)]
        _ = 1 := by rw [intervalIntegral.integral_div, ← hB, div_self Bp.ne']
  -- tablero medido
  have bp : 0 < f.b₀ * A * B := mul_pos (mul_pos b0 Ap) Bp
  have Mp : 0 < (f.fila 0 + K) / A + (f.columna 0 + K) / B + 1 := by linarith
  obtain ⟨P, eP⟩ := fpf_tablero bp Mp (fun i s => by rw [hq i s]; exact Fmax i s) med eu
  refine ⟨P, q, f.b₀ * A * B, c / (1 + A + B), _, K / A + K / B + K, div_pos cp den, by linarith, eP, ctrl,
    nq, cont, fun y hy => ?_, fun y hy => ?_⟩
  · rw [qF]
    show f.resta (recorte 2 y) = f.resta y
    rw [recorte_fijo 2 (show y ∈ rangoF 2 from hy)]
  · rw [qF]
    show f.suma (recorte 3 y) = f.suma y
    rw [recorte_fijo 3 (show y ∈ rangoF 3 from hy)]

/-- Si la masa exterior de la diferencia es tan pequeña como se quiera, los campos continuos coinciden en
sus intervalos. -/
theorem fpf_igualesDesdeMasa {p q : FactoresContinuos} (cp : ∀ i, Continuous (camposFisicos p i))
    (cq : ∀ i, Continuous (camposFisicos q i))
    (h : ∀ η : ℝ, 0 < η →
      ∑ i, masaExterior (fun j s => |camposFisicos p j s - camposFisicos q j s|) i ≤ η) :
    ∀ i, ∀ s ∈ rangoF i, camposFisicos p i s = camposFisicos q i s := by
  intro i s hs
  let G : Fin 4 → ℝ → ℝ := fun j s => |camposFisicos p j s - camposFisicos q j s|
  have Gc : Continuous (G i) := ((cp i).sub (cq i)).abs
  have nn : ∀ j, 0 ≤ masaExterior G j := fun j =>
    intervalIntegral.integral_nonneg (extremosF j) (fun y _ => abs_nonneg _)
  have tot : ∑ j, masaExterior G j ≤ 0 := by
    by_contra hc
    push_neg at hc
    have := h _ (half_pos hc)
    linarith
  have zero : masaExterior G i = 0 :=
    le_antisymm ((Finset.single_le_sum (fun j _ => nn j) (Finset.mem_univ i)).trans tot) (nn i)
  have lt : extremoIzq i < extremoDer i := by fin_cases i <;> norm_num [extremoIzq, extremoDer]
  have ae := (intervalIntegral.integral_eq_zero_iff_of_nonneg_ae
    (Filter.Eventually.of_forall (fun y => show (0:ℝ) ≤ G i y from abs_nonneg _))
    (Gc.intervalIntegrable (extremoIzq i) (extremoDer i))).mp zero
  rw [Set.Ioc_eq_empty (not_lt.mpr lt.le), Set.union_empty,
    MeasureTheory.Measure.restrict_congr_set MeasureTheory.Ioc_ae_eq_Icc] at ae
  have eqOn := MeasureTheory.Measure.eqOn_Icc_of_ae_eq MeasureTheory.volume lt.ne ae Gc.continuousOn
    continuousOn_const
  have h0 : G i s = 0 := eqOn hs
  simpa only [G, abs_eq_zero, sub_eq_zero] using h0

/-- P1, unicidad: dos perfiles que cumplen `EsPerfilUno` tienen las mismas vacancias. Se aplica el criterio
de estabilidad de HC2 entre dos tableros de masa uno (x = y = 0). -/
theorem leyPerfilUnico : LeyPerfilUnico := by
  intro f g hf hg
  obtain ⟨P, p, b, κ₁, M₁, L₁, k1, l1, ep, sp, np, cp, rp, ap⟩ := fpf_datos f hf
  obtain ⟨Q, q, c, κ₂, M₂, L₂, k2, l2, eq, sq, nq, cq, rq, aq⟩ := fpf_datos g hg
  have kp : 0 < min (min κ₁ κ₂) 1 := lt_min (lt_min k1 k2) one_pos
  have sp' : ControlEspacial p (min (min κ₁ κ₂) 1) (max (max M₁ M₂) 1) (max L₁ L₂) :=
    fpf_controlMono sp ((min_le_left _ _).trans (min_le_left _ _)) ((le_max_left _ _).trans (le_max_left _ _))
      (le_max_left _ _)
  have sq' : ControlEspacial q (min (min κ₁ κ₂) 1) (max (max M₁ M₂) 1) (max L₁ L₂) :=
    fpf_controlMono sq ((min_le_left _ _).trans (min_le_right _ _))
      ((le_max_right M₁ M₂).trans (le_max_left _ _)) (le_max_right _ _)
  have small : ∀ η : ℝ, 0 < η →
      ∑ i, masaExterior (fun j s => |camposFisicos p j s - camposFisicos q j s|) i ≤ η := by
    intro η hη
    obtain ⟨d, dp, step⟩ := criterio_R15_entre_parametros kp (min_le_right _ _) (le_max_right _ _)
      (le_max_of_le_left l1) hη
    exact (step ep eq sp' sq' np nq (by norm_num) (by norm_num) (by simpa using dp)).2
  have igual := fpf_igualesDesdeMasa cp cq small
  refine ⟨fun y hy => ?_, fun y hy => ?_⟩
  · rw [← rp y hy, ← rq y hy]; exact igual 2 y hy
  · rw [← ap y hy, ← aq y hy]; exact igual 3 y hy

end
end ReinasFila.Fisico
