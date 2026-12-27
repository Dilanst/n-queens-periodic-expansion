import ReinasContinuacion.B3Meta
import ReinasContinuacion.FisicoMalla
import ReinasContinuacion.FisicoPuntos
import ReinasContinuacion.FisicoLineas
import ReinasContinuacion.FisicoCajas
import ReinasTrayecto.Soporte

/-!
# Perfil, semillas y sumas de Riemann

Pruebas de las leyes R1 a R7 y R7′ enunciadas en `B3Meta`.

* R1 `cotasPerfil`. Con P1 el perfil elegido cumple `EsPerfilUno`: el recorte de las vacancias no
  actúa, a = b₀c⁴ ≤ ν₁ y las cotas superiores salen de la compacidad de [0,1].
* R2 `leyVacEscala`. Álgebra de u/U(x), con u/U − u′/U′ = x(u − u′)/(U U′) y U ≥ u ≥ c.
* R3 `semillaProducto`. La semilla de un átomo es exp de la suma de `potRef` en sus líneas; en una
  casilla las dos mitades de log(b₀/(nx)) se juntan.
* R4 `coefGeneratriz`. Es `fdl_coefPoli` (`FisicoLineas`).
* R5 `referenciaIntegral`. Guardas de `Dfis` (`guardasFisicas`) y R4 bajo la integral, con
  `fdl_refMezcla` y `fdl_refObl`.
* R6 `riemannDiscrepancia`. Suma por fibras de I y desigualdad triangular.
* R7 `tramoIntegral`. Intervalos adyacentes de la partición y oscilación en cada uno.
* R7′ `cajaIntegral`. Las (m+1)⁴ cajas cubren el cubo unidad y se cortan en conjuntos de medida
  nula; la integral se parte caja a caja y se acota como en R7.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section

/-! ## R1. Cotas del perfil -/

/-- Con P1, el perfil elegido cumple las ecuaciones del perfil de masa uno. -/
theorem fr_esPerfil (hP : LeyPerfilUno) : EsPerfilUno perfilFisico := by
  have h : ∃ f, EsPerfilUno f := hP
  have e : perfilFisico = h.choose := by unfold perfilFisico; rw [dif_pos h]
  rw [e]
  exact h.choose_spec

/-- Con P1, el recorte no actúa en las vacancias de diferencia: c ≤ u_D ≤ 1 en toda la recta. -/
theorem fr_vacDifEq (hP : LeyPerfilUno) (y : ℝ) : vacDif y = perfilFisico.resta y := by
  obtain ⟨-, c, hc, hcy⟩ := (fr_esPerfil hP).positivo
  have h1 := (hcy y).2.2.1
  have h2 := ((fr_esPerfil hP).vacUno y).1
  unfold vacDif recorteUnidad
  rw [min_eq_right h2, max_eq_right (hc.le.trans h1)]

/-- Con P1, el recorte no actúa en las vacancias de suma. -/
theorem fr_vacSumEq (hP : LeyPerfilUno) (y : ℝ) : vacSum y = perfilFisico.suma y := by
  obtain ⟨-, c, hc, hcy⟩ := (fr_esPerfil hP).positivo
  have h1 := (hcy y).2.2.2
  have h2 := ((fr_esPerfil hP).vacUno y).2
  unfold vacSum recorteUnidad
  rw [min_eq_right h2, max_eq_right (hc.le.trans h1)]

/-- Con P1 hay una cota inferior común c ∈ (0,1] de r_R, r_C y las vacancias, que están en [c,1]. -/
theorem fr_cotaInferior (hP : LeyPerfilUno) : ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
    (∀ y, c ≤ perfilFisico.fila y ∧ c ≤ perfilFisico.columna y) ∧
    ∀ y, c ≤ vacDif y ∧ vacDif y ≤ 1 ∧ c ≤ vacSum y ∧ vacSum y ≤ 1 := by
  obtain ⟨-, c, hc, hcy⟩ := (fr_esPerfil hP).positivo
  have hv := (fr_esPerfil hP).vacUno
  refine ⟨c, hc, (hcy 0).2.2.1.trans (hv 0).1, fun y => ⟨(hcy y).1, (hcy y).2.1⟩, fun y => ?_⟩
  rw [fr_vacDifEq hP, fr_vacSumEq hP]
  exact ⟨(hcy y).2.2.1, (hv y).1, (hcy y).2.2.2, (hv y).2⟩

/-- Una función continua está acotada superiormente en [0,1]. -/
theorem fr_cotaIcc {f : ℝ → ℝ} (hf : Continuous f) : ∃ C : ℝ, ∀ y ∈ Set.Icc (0:ℝ) 1, f y ≤ C := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Set.Icc (0:ℝ) 1) hf.continuousOn
  refine ⟨C, fun y hy => ?_⟩
  have h := hC y hy
  rw [Real.norm_eq_abs] at h
  exact (le_abs_self _).trans h

/-- R1. Cotas y regularidad del perfil físico. A = máx(F, b₀F²), con F la cota de r_R y r_C en
[0,1]; la constante de Lipschitz es la de `EsPerfilUno`. -/
theorem cotasPerfil : LeyCotasPerfil := by
  intro hP
  have hE := fr_esPerfil hP
  have hb0 := hE.positivo.1
  obtain ⟨c, hc, hc1, hfc, hvac⟩ := fr_cotaInferior hP
  obtain ⟨K, hKf, hKc, hKd, hKs⟩ := hE.lipschitz
  obtain ⟨Cf, hCf⟩ := fr_cotaIcc hKf.continuous
  obtain ⟨Cc, hCc⟩ := fr_cotaIcc hKc.continuous
  set F := max Cf Cc with hF
  have hfF : ∀ y ∈ Set.Icc (0:ℝ) 1, perfilFisico.fila y ≤ F :=
    fun y hy => (hCf y hy).trans (le_max_left _ _)
  have hcF : ∀ y ∈ Set.Icc (0:ℝ) 1, perfilFisico.columna y ≤ F :=
    fun y hy => (hCc y hy).trans (le_max_right _ _)
  have h0 : (0:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have hcF0 : c ≤ F := (hfc 0).1.trans (hfF 0 h0)
  have hF0 : 0 < F := hc.trans_le hcF0
  have hc4 : perfilFisico.b₀ * c^4 ≤ perfilFisico.b₀ * F^2 := by
    have h1 : c^2 ≤ F^2 := by nlinarith
    have h2 : c^2 ≤ 1 := by nlinarith
    have h3 : c^4 ≤ F^2 := by
      calc c^4 = c^2 * c^2 := by ring
        _ ≤ F^2 * 1 := mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = F^2 := mul_one _
    exact mul_le_mul_of_nonneg_left h3 hb0.le
  refine ⟨perfilFisico.b₀ * c^4, max F (perfilFisico.b₀ * F^2), c, mul_pos hb0 (pow_pos hc 4),
    hc4.trans (le_max_right _ _), hc, hc1, hb0,
    fun y hy => ⟨(hfc y).1, (hfF y hy).trans (le_max_left _ _), (hfc y).2,
      (hcF y hy).trans (le_max_left _ _)⟩, hvac, fun r hr s hs => ?_, K, hKf, hKc, ?_, ?_⟩
  · have hf1 := (hfc r).1
    have hg1 := (hfc s).2
    have hd := hvac (r - s)
    have hs' := hvac (r + s)
    have hf0 : 0 ≤ perfilFisico.fila r := hc.le.trans hf1
    have hg0 : 0 ≤ perfilFisico.columna s := hc.le.trans hg1
    have hd0 : 0 ≤ vacDif (r - s) := hc.le.trans hd.1
    have hs0 : 0 ≤ vacSum (r + s) := hc.le.trans hs'.2.2.1
    unfold nuUno densidadUno
    rw [← fr_vacDifEq hP, ← fr_vacSumEq hP]
    constructor
    · have l1 : perfilFisico.b₀ * c ≤ perfilFisico.b₀ * perfilFisico.fila r :=
        mul_le_mul_of_nonneg_left hf1 hb0.le
      have l2 : perfilFisico.b₀ * c * c ≤ perfilFisico.b₀ * perfilFisico.fila r * perfilFisico.columna s :=
        mul_le_mul l1 hg1 hc.le (mul_nonneg hb0.le hf0)
      have l3 : perfilFisico.b₀ * c * c * c ≤
          perfilFisico.b₀ * perfilFisico.fila r * perfilFisico.columna s * vacDif (r - s) :=
        mul_le_mul l2 hd.1 hc.le (mul_nonneg (mul_nonneg hb0.le hf0) hg0)
      have l4 : perfilFisico.b₀ * c * c * c * c ≤ perfilFisico.b₀ * perfilFisico.fila r *
          perfilFisico.columna s * vacDif (r - s) * vacSum (r + s) :=
        mul_le_mul l3 hs'.2.2.1 hc.le (mul_nonneg (mul_nonneg (mul_nonneg hb0.le hf0) hg0) hd0)
      calc perfilFisico.b₀ * c^4 = perfilFisico.b₀ * c * c * c * c := by ring
        _ ≤ _ := l4
    · have u1 : perfilFisico.b₀ * perfilFisico.fila r ≤ perfilFisico.b₀ * F :=
        mul_le_mul_of_nonneg_left (hfF r hr) hb0.le
      have u2 : perfilFisico.b₀ * perfilFisico.fila r * perfilFisico.columna s ≤ perfilFisico.b₀ * F * F :=
        mul_le_mul u1 (hcF s hs) hg0 (mul_nonneg hb0.le hF0.le)
      have u3 : perfilFisico.b₀ * perfilFisico.fila r * perfilFisico.columna s * vacDif (r - s) ≤
          perfilFisico.b₀ * F * F * 1 :=
        mul_le_mul u2 hd.2.1 hd0 (mul_nonneg (mul_nonneg hb0.le hF0.le) hF0.le)
      have u4 : perfilFisico.b₀ * perfilFisico.fila r * perfilFisico.columna s * vacDif (r - s) *
          vacSum (r + s) ≤ perfilFisico.b₀ * F * F * 1 * 1 :=
        mul_le_mul u3 hs'.2.2.2 hs0 (mul_nonneg (mul_nonneg (mul_nonneg hb0.le hF0.le) hF0.le) zero_le_one)
      calc _ ≤ perfilFisico.b₀ * F * F * 1 * 1 := u4
        _ = perfilFisico.b₀ * F^2 := by ring
        _ ≤ _ := le_max_right _ _
  · have e : vacDif = perfilFisico.resta := funext (fr_vacDifEq hP)
    rw [e]
    exact hKd
  · have e : vacSum = perfilFisico.suma := funext (fr_vacSumEq hP)
    rw [e]
    exact hKs

/-! ## R2. Vacancia escalada -/

/-- R2. Álgebra de la vacancia escalada u/U(x), con U = u + x(1 − u) ∈ [u, 1]. -/
theorem leyVacEscala : LeyVacEscala := by
  intro c u u' x hc hcu hu1 hcu' hu1' hx0 hx1
  have hu0 : 0 < u := hc.trans_le hcu
  have hu0' : 0 < u' := hc.trans_le hcu'
  have hU1 : u ≤ u + x * (1 - u) := le_add_of_nonneg_right (mul_nonneg hx0 (sub_nonneg.mpr hu1))
  have hU2 : u + x * (1 - u) ≤ 1 := by nlinarith
  have hU1' : u' ≤ u' + x * (1 - u') := le_add_of_nonneg_right (mul_nonneg hx0 (sub_nonneg.mpr hu1'))
  have hUp : 0 < u + x * (1 - u) := hu0.trans_le hU1
  have hUp' : 0 < u' + x * (1 - u') := hu0'.trans_le hU1'
  unfold vacEscala
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [le_div_iff₀ hUp]
    nlinarith
  · rw [div_le_one hUp]
    exact hU1
  · exact div_mul_cancel₀ u hUp.ne'
  · rw [div_sub_div _ _ hUp.ne' hUp'.ne']
    have hnum : u * (u' + x * (1 - u')) - (u + x * (1 - u)) * u' = x * (u - u') := by ring
    rw [hnum, abs_div, abs_mul, abs_of_nonneg hx0, abs_of_pos (mul_pos hUp hUp'),
      div_le_div_iff₀ (mul_pos hUp hUp') (pow_pos hc 2)]
    have hcc : c^2 ≤ (u + x * (1 - u)) * (u' + x * (1 - u')) := by
      rw [sq]
      exact mul_le_mul (hcu.trans hU1) (hcu'.trans hU1') hc.le hUp.le
    have hx1' : x * |u - u'| ≤ |u - u'| := mul_le_of_le_one_left (abs_nonneg _) hx1
    calc x * |u - u'| * c^2 ≤ |u - u'| * c^2 := mul_le_mul_of_nonneg_right hx1' (by positivity)
      _ ≤ |u - u'| * ((u + x * (1 - u)) * (u' + x * (1 - u'))) :=
        mul_le_mul_of_nonneg_left hcc (abs_nonneg _)

/-! ## R3. Semillas en forma producto -/

/-- Con P1, la vacancia de referencia u/U(x) de cualquier línea es positiva para x ≥ 0. -/
theorem fr_vacRefPos (hP : LeyPerfilUno) {n j : ℕ} {x : ℝ} (hx : 0 ≤ x) : 0 < vacRef n j x := by
  obtain ⟨c, hc, -, -, hv⟩ := fr_cotaInferior hP
  have hl : c ≤ vacLinea n j ∧ vacLinea n j ≤ 1 := by
    unfold vacLinea
    split_ifs
    · exact ⟨(hv _).1, (hv _).2.1⟩
    · exact ⟨(hv _).2.2.1, (hv _).2.2.2⟩
  have hl0 : 0 < vacLinea n j := hc.trans_le hl.1
  unfold vacRef
  exact div_pos hl0 (add_pos_of_pos_of_nonneg hl0 (mul_nonneg hx (sub_nonneg.mpr hl.2)))

/-- La semilla de un átomo es la exponencial de la suma de `potRef` sobre sus líneas. -/
theorem fr_semillaAtomo {n : ℕ} {L : Finset ℕ} (x : ℝ) {S : Finset ℕ} (hS : S ∈ atomos n L) :
    semillaPeso n L x S = Real.exp (∑ l ∈ S, potRef n x l) := by
  obtain ⟨a, rfl⟩ := enum_ex hS
  unfold semillaPeso
  rw [fp_pesoEnumera]
  unfold semillaRef ReinasMascara.lectura
  rw [← original n L a, sum_image (fun _ _ _ _ h => enum_iny _ h)]

/-- R3. Las semillas son el producto del perfil: en la casilla (i, c) las dos mitades de
log(b₀/(nx)) de su fila y su columna dan b₀/(nx); en la vacante {j}, exp∘log de u/U(x). -/
theorem semillaProducto : LeySemillaProducto := by
  intro hP n L x hn hx
  obtain ⟨c, hc, -, hfc, -⟩ := fr_cotaInferior hP
  have hb0 := (fr_esPerfil hP).positivo.1
  have hnx : (0:ℝ) < (n:ℝ) * x := mul_pos (by exact_mod_cast hn) hx
  have hB : 0 < perfilFisico.b₀ / ((n:ℝ) * x) := div_pos hb0 hnx
  constructor
  · intro i k hsub
    rw [fr_semillaAtomo x ((ReinasTrayecto.celda i k).mpr hsub)]
    have hi := i.isLt
    have hk := k.isLt
    have hd := (ReinasEnergia.idD i k).isLt
    have ha := (ReinasEnergia.idA i k).isLt
    have n1 : i.val ∉ ({n + k.val, 2*n + (ReinasEnergia.idD i k).val,
        4*n + (ReinasEnergia.idA i k).val} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; omega
    have n2 : n + k.val ∉ ({2*n + (ReinasEnergia.idD i k).val,
        4*n + (ReinasEnergia.idA i k).val} : Finset ℕ) := by
      simp only [mem_insert, mem_singleton]; omega
    have n3 : 2*n + (ReinasEnergia.idD i k).val ∉ ({4*n + (ReinasEnergia.idA i k).val} : Finset ℕ) := by
      simp only [mem_singleton]; omega
    unfold cuatro
    rw [sum_insert n1, sum_insert n2, sum_insert n3, sum_singleton]
    have p1 : potRef n x i.val = Real.log (perfilFisico.b₀ / ((n:ℝ) * x)) / 2 +
        Real.log (perfilFisico.fila (centroCasilla n i.val)) := by
      unfold potRef; rw [if_pos hi]
    have q1 : ¬ n + k.val < n := by omega
    have q2 : n + k.val < 2*n := by omega
    have q3 : ¬ 2*n + (ReinasEnergia.idD i k).val < n := by omega
    have q4 : ¬ 2*n + (ReinasEnergia.idD i k).val < 2*n := by omega
    have q5 : ¬ 4*n + (ReinasEnergia.idA i k).val < n := by omega
    have q6 : ¬ 4*n + (ReinasEnergia.idA i k).val < 2*n := by omega
    have p2 : potRef n x (n + k.val) = Real.log (perfilFisico.b₀ / ((n:ℝ) * x)) / 2 +
        Real.log (perfilFisico.columna (centroCasilla n k.val)) := by
      unfold potRef; rw [if_neg q1, if_pos q2, Nat.add_sub_cancel_left]
    have p3 : potRef n x (2*n + (ReinasEnergia.idD i k).val) =
        Real.log (vacRef n (2*n + (ReinasEnergia.idD i k).val) x) := by
      unfold potRef; rw [if_neg q3, if_neg q4]
    have p4 : potRef n x (4*n + (ReinasEnergia.idA i k).val) =
        Real.log (vacRef n (4*n + (ReinasEnergia.idA i k).val) x) := by
      unfold potRef; rw [if_neg q5, if_neg q6]
    rw [p1, p2, p3, p4]
    have hf := hc.trans_le (hfc (centroCasilla n i.val)).1
    have hco := hc.trans_le (hfc (centroCasilla n k.val)).2
    have hv1 := fr_vacRefPos hP (n := n) (j := 2*n + (ReinasEnergia.idD i k).val) hx.le
    have hv2 := fr_vacRefPos hP (n := n) (j := 4*n + (ReinasEnergia.idA i k).val) hx.le
    simp only [Real.exp_add, Real.exp_log hf, Real.exp_log hco, Real.exp_log hv1, Real.exp_log hv2]
    set E := Real.exp (Real.log (perfilFisico.b₀ / ((n:ℝ) * x)) / 2) with hE
    have hBB : E * E = perfilFisico.b₀ / ((n:ℝ) * x) := by
      rw [hE, ← Real.exp_add, add_halves, Real.exp_log hB]
    have hsc : semillaCasilla n x i k = E * E * perfilFisico.fila (centroCasilla n i.val) *
        perfilFisico.columna (centroCasilla n k.val) * vacRef n (2*n + (ReinasEnergia.idD i k).val) x *
        vacRef n (4*n + (ReinasEnergia.idA i k).val) x := by
      unfold semillaCasilla; rw [hBB]
    rw [hsc]
    ring
  · intro j hj hj2 hj6
    have hS : ({j} : Finset ℕ) ∈ atomos n L :=
      memAtomo.mpr ⟨singleton_subset_iff.mpr hj, .inr ⟨j, hj2, hj6, rfl⟩⟩
    have q1 : ¬ j < n := by omega
    have q2 : ¬ j < 2*n := by omega
    rw [fr_semillaAtomo x hS, sum_singleton]
    unfold potRef
    rw [if_neg q1, if_neg q2, Real.exp_log (fr_vacRefPos hP hx.le)]

/-! ## R4. Función generatriz -/

/-- R4. Función generatriz de `coefMonomios`: es `fdl_coefPoli`. -/
theorem coefGeneratriz : LeyCoefGeneratriz :=
  fun a d s u x h => fdl_coefPoli a d s u x h

/-! ## R5. Referencias como integrales -/

/-- R5. Las referencias de `Dfis` a fracción x son integrales de x U_D U_A (ejes),
x⁴ ∏ U_D U_A (cajas) y x² U_opp (objetivos de las oblicuas). -/
theorem referenciaIntegral : LeyReferenciaIntegral := by
  intro m n x
  have hg := fun j => (guardasFisicas m n).2.2.1 j
  refine ⟨fun j hj k => ?_, fun j hj1 hj2 k => ?_, fun T u => ?_, fun j k => ?_⟩
  · unfold referencia
    rw [hg j]
    exact fdl_refMezcla (A := fun c => centroCasilla n j - c) (B := fun c => centroCasilla n j + c)
      (continuous_const.sub continuous_id) (continuous_const.add continuous_id)
      (pesoAxial m n j k) (fun d => by unfold pesoAxial; rw [if_pos hj]) x
  · have hjn : ¬ j < n := by omega
    unfold referencia
    rw [hg j]
    exact fdl_refMezcla (A := fun c => c - centroCasilla n (j - n))
      (B := fun c => c + centroCasilla n (j - n))
      (continuous_id.sub continuous_const) (continuous_id.add continuous_const)
      (pesoAxial m n j k) (fun d => by unfold pesoAxial; rw [if_neg hjn, if_pos hj2]) x
  · have hT : 4 + (factoresVertice T).card ≤ 12 := by have := fdc_cardFactores T; omega
    unfold referencia
    rw [(guardasFisicas m n).2.1 T]
    calc ∑ k : Fin (12+1), pesoCaja m T u k * x^k.val
        = ∫ y in Set.Icc (cajaInf m u) (cajaSup m u),
            ∑ k : Fin (12+1), coefMonomios 4 (factoresVertice T) (vacVertice y) k.val * x^k.val := by
          rw [MeasureTheory.integral_finset_sum]
          · refine sum_congr rfl fun k _ => ?_
            rw [MeasureTheory.integral_mul_const]
            rfl
          · intro k _
            exact ((fdc_contCoefCaja T k.val).mul continuous_const).integrableOn_Icc
      _ = _ := by
          congr 1
          funext y
          exact fdl_coefPoli 4 12 _ _ x hT
  · rw [fdl_refObl (m := m) (n := n) (j := j) k x, ← intervalIntegral.integral_const_mul]
    congr 1
    funext r
    unfold fdl_P fdl_U
    ring

/-! ## R6. Suma de Riemann con la discrepancia de recuentos -/

/-- R6. Σ_S f = Σ_S F∘I + Σ_S (f − F∘I), y Σ_S F∘I = N Σ_k F_k · recuento_k / N. -/
theorem riemannDiscrepancia : LeyRiemannDiscrepancia := by
  intro ι κ _ _ S I N f F ref B ω hN hB hf
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hfib : ∑ s ∈ S, F (I s) = (N:ℝ) * ∑ k, F k * observaOblicua S I N k := by
    rw [← sum_fiberwise' S I F, mul_sum]
    refine sum_congr rfl fun k _ => ?_
    rw [sum_const, nsmul_eq_mul]
    unfold observaOblicua
    field_simp
    ring
  have h1 : |∑ s ∈ S, f s - ∑ s ∈ S, F (I s)| ≤ ω * S.card := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ s ∈ S, |f s - F (I s)| ≤ ∑ _s ∈ S, ω := sum_le_sum hf
      _ = ω * S.card := by rw [sum_const, nsmul_eq_mul, mul_comm]
  have h2 : |∑ s ∈ S, F (I s) - (N:ℝ) * ∑ k, F k * ref k| ≤ (N:ℝ) * B * errorPart S I N ref := by
    rw [hfib, ← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_pos hNr, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hNr.le
    unfold errorPart
    rw [mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_right (hB k) (abs_nonneg _)
  calc |∑ s ∈ S, f s - (N:ℝ) * ∑ k, F k * ref k|
      = |(∑ s ∈ S, f s - ∑ s ∈ S, F (I s)) + (∑ s ∈ S, F (I s) - (N:ℝ) * ∑ k, F k * ref k)| := by
        congr 1; ring
    _ ≤ |∑ s ∈ S, f s - ∑ s ∈ S, F (I s)| + |∑ s ∈ S, F (I s) - (N:ℝ) * ∑ k, F k * ref k| :=
        abs_add _ _
    _ ≤ ω * S.card + (N:ℝ) * B * errorPart S I N ref := add_le_add h1 h2
    _ = _ := by ring

/-! ## R7. Sumas por intervalos frente a la integral -/

/-- El primer extremo de la partición es 0. -/
theorem fr_extremoCero (m : ℕ) : extremo m 0 = 0 := by simp [extremo]

/-- El último extremo de la partición es 1. -/
theorem fr_extremoUno (m : ℕ) : extremo m (m+1) = 1 := by
  unfold extremo
  rw [Nat.cast_succ]
  exact div_self (by positivity)

/-- Los extremos crecen con el índice. -/
theorem fr_extremoMono (m : ℕ) {k k' : ℕ} (h : k ≤ k') : extremo m k ≤ extremo m k' := by
  unfold extremo
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

/-- Cada intervalo de la partición está en [0,1]. -/
theorem fr_extremoTramo (m : ℕ) (k : Fin (m+1)) : 0 ≤ extremo m k.val ∧ extremo m (k.val+1) ≤ 1 :=
  ⟨fm_extremoPos m _, (fr_extremoMono m (by omega : k.val + 1 ≤ m + 1)).trans (fr_extremoUno m).le⟩

/-- R7. Sumas por intervalos frente a la integral: se parte [0,1] en los m+1 intervalos y en cada uno
|Fk − F| ≤ ω. -/
theorem tramoIntegral : LeyTramoIntegral := by
  intro m F g Fk ω hF hg hosc
  have hle : ∀ k : ℕ, extremo m k ≤ extremo m (k+1) := fun k => fr_extremoMono m (Nat.le_succ k)
  have hsub : ∀ k < m + 1, Set.uIcc (extremo m k) (extremo m (k+1)) ⊆ Set.uIcc 0 1 := by
    intro k hk
    have h1 := fr_extremoTramo m ⟨k, hk⟩
    rw [Set.uIcc_of_le (hle k), Set.uIcc_of_le zero_le_one]
    exact Set.Icc_subset_Icc h1.1 h1.2
  have hgk : ∀ k < m + 1, IntervalIntegrable g MeasureTheory.volume (extremo m k) (extremo m (k+1)) :=
    fun k hk => hg.mono_set (hsub k hk)
  have hFg : ∀ k < m + 1, IntervalIntegrable (fun y => F y * g y) MeasureTheory.volume
      (extremo m k) (extremo m (k+1)) := fun k hk => (hgk k hk).continuousOn_mul hF.continuousOn
  have hga : ∀ k < m + 1, IntervalIntegrable (fun y => |g y|) MeasureTheory.volume
      (extremo m k) (extremo m (k+1)) := fun k hk => (hgk k hk).abs
  have s1 := intervalIntegral.sum_integral_adjacent_intervals hFg
  have s2 := intervalIntegral.sum_integral_adjacent_intervals hga
  rw [fr_extremoCero, fr_extremoUno, Finset.sum_range] at s1 s2
  rw [← s1, ← s2, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
  have hk := hgk k.val k.isLt
  have hFk := hFg k.val k.isLt
  have e : Fk k * (∫ y in extremo m k.val..extremo m (k.val+1), g y) -
      ∫ y in extremo m k.val..extremo m (k.val+1), F y * g y =
      ∫ y in extremo m k.val..extremo m (k.val+1), (Fk k - F y) * g y := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub (hk.const_mul _) hFk]
    congr 1
    funext y
    ring
  have hi1 : IntervalIntegrable (fun y => |(Fk k - F y) * g y|) MeasureTheory.volume
      (extremo m k.val) (extremo m (k.val+1)) := by
    have e2 : (fun y => |(Fk k - F y) * g y|) = fun y => |Fk k * g y - F y * g y| := by
      funext y; congr 1; ring
    rw [e2]
    exact ((hk.const_mul (Fk k)).sub hFk).abs
  rw [e, ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.abs_integral_le_integral_abs (hle k.val)).trans ?_
  refine intervalIntegral.integral_mono_on (hle k.val) hi1 ((hga k.val k.isLt).const_mul ω)
    fun y hy => ?_
  rw [abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hosc k y hy) (abs_nonneg _)

/-! ## R7′. Sumas por cajas frente a la integral -/

/-- Índices de la caja u en las coordenadas (r₀, r₁, c₀, c₁). -/
def fr_indice {m : ℕ} (u : Caja (m+1)) : Fin 4 → Fin (m+1) :=
  ![u.1 false, u.1 true, u.2 false, u.2 true]

/-- Esquina inferior de la caja u, coordenada a coordenada. -/
theorem fr_cajaInf (m : ℕ) (u : Caja (m+1)) (i : Fin 4) :
    cajaInf m u i = extremo m (fr_indice u i).val := by
  fin_cases i <;> simp [cajaInf, fr_indice]

/-- Esquina superior de la caja u, coordenada a coordenada. -/
theorem fr_cajaSup (m : ℕ) (u : Caja (m+1)) (i : Fin 4) :
    cajaSup m u i = extremo m ((fr_indice u i).val + 1) := by
  fin_cases i <;> simp [cajaSup, fr_indice]

/-- Una caja queda determinada por sus cuatro índices. -/
theorem fr_indiceIny (m : ℕ) : Function.Injective (fr_indice (m := m)) := by
  rintro ⟨u1, u2⟩ ⟨v1, v2⟩ h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  have h3 := congrFun h 3
  simp only [fr_indice, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.tail_cons] at h0 h1 h2 h3
  simp only [Prod.mk.injEq]
  constructor <;> funext b <;> cases b <;> assumption

/-- Todo punto de [0,1] está en algún intervalo cerrado de la partición. -/
theorem fr_tramoCerrado (m : ℕ) {y : ℝ} (h0 : 0 ≤ y) (h1 : y ≤ 1) :
    ∃ k : Fin (m+1), extremo m k.val ≤ y ∧ y ≤ extremo m (k.val + 1) := by
  rcases h1.lt_or_eq with h1 | h1
  · refine ⟨tramoDe m y, ?_⟩
    have := (fm_tramoDe h0 h1 (tramoDe m y)).mp rfl
    exact ⟨this.1, this.2.le⟩
  · refine ⟨Fin.last m, ?_, ?_⟩
    · rw [h1]
      exact (fr_extremoMono m (Nat.le_succ m)).trans (fr_extremoUno m).le
    · rw [h1, Fin.val_last, fr_extremoUno]

/-- Las cajas cubren exactamente el cubo unidad. -/
theorem fr_unionCajas (m : ℕ) :
    (⋃ u : Caja (m+1), Set.Icc (cajaInf m u) (cajaSup m u)) = Set.Icc (0 : Fin 4 → ℝ) 1 := by
  ext y
  simp only [Set.mem_iUnion, Set.mem_Icc]
  constructor
  · rintro ⟨u, h1, h2⟩
    constructor
    · intro i
      have := h1 i
      rw [fr_cajaInf] at this
      exact (fm_extremoPos m _).trans this
    · intro i
      have := h2 i
      rw [fr_cajaSup] at this
      exact this.trans (fr_extremoTramo m _).2
  · rintro ⟨h0, h1⟩
    choose k hk using fun i : Fin 4 => fr_tramoCerrado m (h0 i) (h1 i)
    obtain ⟨u, hu⟩ : ∃ u : Caja (m+1), ∀ i, fr_indice u i = k i :=
      ⟨(fun b => if b then k 1 else k 0, fun b => if b then k 3 else k 2), fun i => by
        fin_cases i <;> rfl⟩
    refine ⟨u, fun i => ?_, fun i => ?_⟩
    · rw [fr_cajaInf, hu]
      exact (hk i).1
    · rw [fr_cajaSup, hu]
      exact (hk i).2

/-- Dos cajas distintas se cortan en un conjunto de medida nula: en una coordenada sus intervalos
sólo comparten, a lo sumo, un extremo. -/
theorem fr_cajasCasiDisjuntas (m : ℕ) : Pairwise fun u v : Caja (m+1) =>
    MeasureTheory.AEDisjoint MeasureTheory.volume (Set.Icc (cajaInf m u) (cajaSup m u))
      (Set.Icc (cajaInf m v) (cajaSup m v)) := by
  intro u v huv
  have hne : ∃ i, fr_indice u i ≠ fr_indice v i := by
    by_contra hne
    push_neg at hne
    exact huv (fr_indiceIny m (funext hne))
  obtain ⟨i, hi⟩ := hne
  show MeasureTheory.volume
    (Set.Icc (cajaInf m u) (cajaSup m u) ∩ Set.Icc (cajaInf m v) (cajaSup m v)) = 0
  rw [Set.Icc_inter_Icc, Real.volume_Icc_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [ENNReal.ofReal_eq_zero]
  simp only [Pi.inf_apply, Pi.sup_apply]
  have hv : (fr_indice u i).val ≠ (fr_indice v i).val := fun h => hi (Fin.ext h)
  rcases lt_or_gt_of_ne hv with h | h
  · have e1 : cajaSup m u i ≤ cajaInf m v i := by
      rw [fr_cajaSup, fr_cajaInf]
      exact fr_extremoMono m (by omega)
    have e2 := inf_le_left (a := cajaSup m u i) (b := cajaSup m v i)
    have e3 := le_sup_right (a := cajaInf m u i) (b := cajaInf m v i)
    linarith
  · have e1 : cajaSup m v i ≤ cajaInf m u i := by
      rw [fr_cajaSup, fr_cajaInf]
      exact fr_extremoMono m (by omega)
    have e2 := inf_le_right (a := cajaSup m u i) (b := cajaSup m v i)
    have e3 := le_sup_left (a := cajaInf m u i) (b := cajaInf m v i)
    linarith

/-- La integral en el cubo unidad es la suma de las integrales en las cajas. -/
theorem fr_integralCajas (m : ℕ) {h : (Fin 4 → ℝ) → ℝ}
    (hh : MeasureTheory.IntegrableOn h (Set.Icc (0 : Fin 4 → ℝ) 1)) :
    ∫ y in Set.Icc (0 : Fin 4 → ℝ) 1, h y =
      ∑ u : Caja (m+1), ∫ y in Set.Icc (cajaInf m u) (cajaSup m u), h y := by
  have hU : MeasureTheory.IntegrableOn h (⋃ u : Caja (m+1), Set.Icc (cajaInf m u) (cajaSup m u)) := by
    rw [fr_unionCajas m]
    exact hh
  rw [← fr_unionCajas m, MeasureTheory.integral_iUnion_ae
    (s := fun u : Caja (m+1) => Set.Icc (cajaInf m u) (cajaSup m u))
    (fun u => measurableSet_Icc.nullMeasurableSet) (fr_cajasCasiDisjuntas m) hU, tsum_fintype]

/-- R7′. Sumas por las (m+1)⁴ cajas frente a la integral en el cubo unidad. -/
theorem cajaIntegral : LeyCajaIntegral := by
  intro m F g Fu ω hF hg hosc
  have hsub : ∀ u : Caja (m+1), Set.Icc (cajaInf m u) (cajaSup m u) ⊆ Set.Icc (0 : Fin 4 → ℝ) 1 :=
    fun u => by
      rw [← fr_unionCajas m]
      exact Set.subset_iUnion (fun u => Set.Icc (cajaInf m u) (cajaSup m u)) u
  have hFg : MeasureTheory.IntegrableOn (fun y => F y * g y) (Set.Icc (0 : Fin 4 → ℝ) 1) :=
    hg.continuousOn_mul hF.continuousOn isCompact_Icc
  have hga : MeasureTheory.IntegrableOn (fun y => |g y|) (Set.Icc (0 : Fin 4 → ℝ) 1) := hg.abs
  rw [fr_integralCajas m hFg, fr_integralCajas m hga, ← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => ?_)
  have hgu := hg.mono_set (hsub u)
  have hFgu := hFg.mono_set (hsub u)
  have e : Fu u * (∫ y in Set.Icc (cajaInf m u) (cajaSup m u), g y) -
      ∫ y in Set.Icc (cajaInf m u) (cajaSup m u), F y * g y =
      ∫ y in Set.Icc (cajaInf m u) (cajaSup m u), (Fu u - F y) * g y := by
    rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_sub (hgu.const_mul _) hFgu]
    congr 1
    funext y
    ring
  rw [e, ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.abs_integral_le_integral_abs.trans ?_
  have hi1 : MeasureTheory.IntegrableOn (fun y => |(Fu u - F y) * g y|)
      (Set.Icc (cajaInf m u) (cajaSup m u)) := by
    have e2 : (fun y => |(Fu u - F y) * g y|) = fun y => |Fu u * g y - F y * g y| := by
      funext y; congr 1; ring
    rw [e2]
    exact ((hgu.const_mul (Fu u)).sub hFgu).abs
  refine MeasureTheory.setIntegral_mono_on hi1 (hgu.abs.const_mul ω) measurableSet_Icc fun y hy => ?_
  rw [abs_mul, abs_sub_comm]
  exact mul_le_mul_of_nonneg_right (hosc u y hy) (abs_nonneg _)

end
end ReinasFila.Fisico
