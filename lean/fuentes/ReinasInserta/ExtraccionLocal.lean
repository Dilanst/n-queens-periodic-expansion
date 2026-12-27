import ReinasInserta.Extraccion
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Partición de la máscara y desarrollo truncado de cada error

Las cubiertas se escriben en las líneas originales, para que quitar una
casilla preserve literalmente los pesos de cada átomo superviviente.
-/

namespace ReinasInserta
open Filter Topology Finset Metric
open ReinasOperador
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {L e : Finset ℕ} {U X : Finset (Finset ℕ)}

/-- Se admiten conjuntamente torres, átomos de cuatro líneas y vacantes. -/
def fibrasFila (U : Finset (Finset ℕ)) (L : Finset ℕ) := U.filter (· ⊆ L)

/-- Cubiertas exactas con los nombres físicos de los átomos. -/
def familiaFila (U : Finset (Finset ℕ)) (L : Finset ℕ) : Finset (Finset (Finset ℕ)) :=
  (fibrasFila U L).powerset.filter fun X => ∀ j ∈ L, ∃! e, e ∈ X ∧ j ∈ e

theorem enFamilia : X ∈ familiaFila U L ↔
    X ⊆ fibrasFila U L ∧ ∀ j ∈ L, ∃! e, e ∈ X ∧ j ∈ e := by
  rw [familiaFila,mem_filter,mem_powerset]

/-- Valor exacto de la partición con pesos complejos. -/
def Zfila (U : Finset (Finset ℕ)) (L : Finset ℕ) (w : Finset ℕ → ℂ) : ℂ :=
  ∑ X ∈ familiaFila U L, ∏ e ∈ X, w e

theorem retiraFamilia (hX : X ∈ familiaFila U L) (he : e ∈ X) :
    X.erase e ∈ familiaFila U (L \ e) := by
  obtain ⟨hs,hu⟩ := enFamilia.mp hX
  refine enFamilia.mpr ⟨?_,?_⟩
  · intro a ha
    obtain ⟨hne,ha'⟩ := mem_erase.mp ha
    obtain ⟨hTipo,hL⟩ := mem_filter.mp (hs ha')
    refine mem_filter.mpr ⟨hTipo,?_⟩
    intro j hj
    exact mem_sdiff.mpr ⟨hL hj,fun h => hne ((hu j (hL hj)).unique ⟨ha',hj⟩ ⟨he,h⟩)⟩
  intro j hj
  obtain ⟨hj',hne⟩ := mem_sdiff.mp hj
  obtain ⟨a,⟨ha,hj''⟩,hu'⟩ := hu j hj'
  refine ⟨a,⟨mem_erase.mpr ⟨?_,ha⟩,hj''⟩,?_⟩
  · rintro rfl
    exact hne hj''
  exact fun b hb => hu' b ⟨(mem_erase.mp hb.1).2,hb.2⟩

theorem agregaFamilia (hX : X ∈ familiaFila U (L \ e)) (he : e ∈ fibrasFila U L) :
    insert e X ∈ familiaFila U L := by
  obtain ⟨hs,hu⟩ := enFamilia.mp hX
  refine enFamilia.mpr ⟨?_,?_⟩
  · intro a ha
    rcases mem_insert.mp ha with rfl|ha'
    · exact he
    obtain ⟨haU,haL⟩ := mem_filter.mp (hs ha')
    exact mem_filter.mpr ⟨haU,haL.trans sdiff_subset⟩
  intro j hj
  by_cases h : j ∈ e
  · refine ⟨e,⟨mem_insert_self _ _,h⟩,?_⟩
    rintro a ⟨ha,hja⟩
    rcases mem_insert.mp ha with h'|ha'
    · exact h'
    exact ((mem_sdiff.mp ((mem_filter.mp (hs ha')).2 hja)).2 h).elim
  obtain ⟨a,⟨ha,hja⟩,hu'⟩ := hu j (mem_sdiff.mpr ⟨hj,h⟩)
  refine ⟨a,⟨mem_insert_of_mem ha,hja⟩,?_⟩
  rintro b ⟨hb,hjb⟩
  rcases mem_insert.mp hb with rfl|hb'
  · exact (h hjb).elim
  exact hu' b ⟨hb',hjb⟩


/-- El factor de e se extrae sin dividir por su peso, incluso cuando vale cero. -/
theorem separaAtomo {j : ℕ} (he : e ∈ fibrasFila U L) (hj : j ∈ e)
    (w : Finset ℕ → ℂ) :
    (∑ X ∈ familiaFila U L with e ∈ X, ∏ a ∈ X, w a) = w e * Zfila U (L \ e) w := by
  have hne (Y) (hY : Y ∈ familiaFila U (L \ e)) : e ∉ Y := by
    intro h
    exact (mem_sdiff.mp ((mem_filter.mp ((enFamilia.mp hY).1 h)).2 hj)).2 hj
  rw [Zfila,mul_sum]
  refine sum_bij' (fun X _ => X.erase e) (fun Y _ => insert e Y) ?_ ?_ ?_ ?_ ?_
  · exact fun X hX => retiraFamilia (mem_filter.mp hX).1 (mem_filter.mp hX).2
  · exact fun Y hY => mem_filter.mpr ⟨agregaFamilia hY he,mem_insert_self _ _⟩
  · exact fun X hX => insert_erase (mem_filter.mp hX).2
  · exact fun Y hY => erase_insert (hne Y hY)
  exact fun X hX => (mul_prod_erase _ w (mem_filter.mp hX).2).symm

def ramaFila (U : Finset (Finset ℕ)) (L : Finset ℕ) (j : ℕ) :=
  (fibrasFila U L).filter (fun e => j ∈ e)

/-- Identidad de particiones de cualquier máscara, con la misma familia de
pesos en todos los hijos y sin restricciones sobre sus ceros. -/
theorem extraeParticion {j : ℕ} (hj : j ∈ L) (U : Finset (Finset ℕ)) (w : Finset ℕ → ℂ) :
    Zfila U L w = ∑ e ∈ ramaFila U L j, w e * Zfila U (L \ e) w := by
  have hs (e) (he : e ∈ ramaFila U L j) :
      w e * Zfila U (L \ e) w =
      ∑ X ∈ familiaFila U L, if e ∈ X then ∏ a ∈ X, w a else 0 := by
    rw [← sum_filter]
    exact (separaAtomo (mem_filter.mp he).1 (mem_filter.mp he).2 w).symm
  rw [sum_congr rfl hs,sum_comm,Zfila]
  refine sum_congr rfl ?_
  intro X hX
  obtain ⟨hX',hu⟩ := enFamilia.mp hX
  obtain ⟨e,⟨he,hje⟩,he'⟩ := hu j hj
  have hem : e ∈ ramaFila U L j := mem_filter.mpr ⟨hX' he,hje⟩
  rw [sum_eq_single_of_mem e hem,if_pos he]
  intro a ha hne
  exact if_neg (fun h => hne (he' a ⟨h,(mem_filter.mp ha).2⟩))

variable {A s r B δ : ℝ} {J N n : ℕ}

/-- a = 0 representa el coeficiente de grado uno. El fondo común del
padre o de la hija ya cancela el grado cero de su propio error. -/
def polError (N : ℕ) (c : ℕ → ℂ) (z : ℂ) : ℂ :=
  ∑ a ∈ range N, c a * z^(a+1)

theorem errorDeRecorte {Z P : ℂ → ℂ} {c : ℕ → ℂ}
    (hr : 0 < r) (hA : 0 ≤ A) (hs : 1 ≤ s)
    (hN : (2*(N:ℝ))^2 ≤ s) (hm : 2*A*(costeMax N J:ℝ)^51 ≤ s)
    (hc : Recorte N J A s (fun a => ‖c a‖ * (2*r)^(a+1)))
    (he : DivisibleOrigen (N+1)
      (fun z => Complex.exp (P z + polError N c z) - Z z))
    (hδ : costeIns A J / s^(J+1) ≤ δ) :
    ErrorLocal Z P (polError N c) r δ N := by
  refine ⟨?_,?_,he⟩
  · unfold polError
    fun_prop
  intro z hz
  rw [mem_closedBall,dist_zero_right] at hz
  apply (norm_sum_le _ _).trans
  apply le_trans _ ((insercionLocal hA hs hN hm hc).trans hδ)
  refine sum_le_sum fun a _ => ?_
  rw [norm_mul,norm_pow,abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hz _) (norm_nonneg _)

/-- Orden de la primera estimación local, uniforme en la máscara. -/
def ordenInsercion (J n : ℕ) : ℕ := ⌈((J:ℝ)+2)*Real.log n/Real.log 2⌉₊

theorem colaOrdenInsercion (J : ℕ) (hn : 0 < n) :
    (1/2:ℝ)^(ordenInsercion J n + 1) ≤ 1 / (n:ℝ)^(J+2) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : ((J:ℝ)+2)*Real.log n ≤ (ordenInsercion J n:ℝ) * Real.log 2 :=
    (div_le_iff₀ h2).mp (Nat.le_ceil _)
  rw [div_pow,one_pow]
  refine one_div_le_one_div_of_le (by positivity) ?_
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
  push_cast
  linarith

theorem colaAdmisible {d : ℝ} (hn : 0 < n) (hd : 1 ≤ d) :
    (1/2:ℝ)^(ordenInsercion J n + 1) ≤ d / (n:ℝ)^(J+1) := by
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  apply (colaOrdenInsercion J hn).trans
  refine div_le_div₀ (zero_le_one.trans hd) hd (by positivity) ?_
  exact pow_le_pow_right₀ hn' (by omega)


theorem potenciaLogFila {b : ℝ} (hb : 0 < b) (d : ℕ) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (Real.log n)^d ≤ b*(n:ℝ) := by
  have h := (isLittleO_log_rpow_rpow_atTop (d:ℝ) (by norm_num : (0:ℝ)<1)).const_mul_left C
  filter_upwards [(tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (h.def hb)] with n hn
  simp only [Real.rpow_natCast,Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast] at hn
  exact (le_abs_self _).trans hn

/-- El umbral se fija después de J y antes de la elección de máscara.
Para los hijos puede disminuirse b una vez, independientemente de J. -/
theorem umbralOrdenInsercion {b A : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, b*(n:ℝ) ≤ s →
      1 ≤ s ∧ (2*(ordenInsercion J n:ℝ))^2 ≤ s ∧
        2*A*(costeMax (ordenInsercion J n) J:ℝ)^51 ≤ s := by
  let C : ℝ := ((J:ℝ)+2) / Real.log 2 + 1
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hn : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [(hn.const_mul_atTop hb).eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp hn).eventually_ge_atTop 1,
    potenciaLogFila hb 2 ((2*C)^2),
    potenciaLogFila hb 51 (2*A*(7*C + 15*J + 6)^51)] with n hn₁ hn₂ hp hq
  intro s hs
  change 1 ≤ Real.log n at hn₂
  have hl : 0 ≤ Real.log n := by linarith
  have ho : (ordenInsercion J n:ℝ) ≤ C * Real.log n := by
    unfold ordenInsercion C
    apply (Nat.ceil_lt_add_one (by positivity)).le.trans
    rw [add_mul (((J:ℝ)+2)/Real.log 2) 1,one_mul,div_mul_eq_mul_div]
    exact add_le_add le_rfl hn₂
  refine ⟨hn₁.trans hs,?_,?_⟩
  · rw [← mul_pow,mul_assoc] at hp
    exact (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 2)) 2).trans (hp.trans hs)
  have hx : (costeMax (ordenInsercion J n) J:ℝ) ≤ (7*C + 15*J + 6)*Real.log n := by
    unfold costeMax
    push_cast
    linarith only [ho,hn₂,mul_le_mul_of_nonneg_left hn₂ (Nat.cast_nonneg J : (0:ℝ) ≤ J)]
  rw [mul_assoc (2*A),← mul_pow] at hq
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx 51)
    (by positivity)).trans (hq.trans hs)

/-- Pasar de una concordancia local para el logaritmo a la partición
no requiere una elección de rama común para los distintos hijos. -/
theorem concordanciaExp {F G Z : ℂ → ℂ} {d : ℕ} (hf : DifferentiableAt ℂ F 0)
    (hg : DifferentiableAt ℂ G 0) (hz : ∀ᶠ z in 𝓝 (0:ℂ), Complex.exp (G z) = Z z)
    (h : DivisibleOrigen d (fun z => F z - G z)) :
    DivisibleOrigen d (fun z => Complex.exp (F z) - Z z) := by
  obtain ⟨q,hq,he⟩ := h
  have hd : Differentiable ℂ (dslope Complex.exp 0) := by
    rw [← differentiableOn_univ,Complex.differentiableOn_dslope (Filter.univ_mem)]
    exact Complex.differentiable_exp.differentiableOn
  refine ⟨fun z => q z * dslope Complex.exp 0 (F z - G z) * Complex.exp (G z),
    (hq.mul ((hd _).comp 0 (hf.sub hg))).mul hg.cexp,?_⟩
  filter_upwards [he,hz] with z he' hz'
  have hds := sub_smul_dslope Complex.exp 0 (F z - G z)
  rw [sub_zero,smul_eq_mul,Complex.exp_zero] at hds
  rw [← hz',← mul_assoc,← mul_assoc,← he',hds,sub_mul,one_mul,
    ← Complex.exp_add,sub_add_cancel]


/-- Es suficiente que cada máscara tenga su propia escala s y su propia
rama logarítmica cerca de cero. El radio y la constante A son comunes. -/
def RecorteMascara (Z P : ℂ → ℂ) (r b A : ℝ) (J n : ℕ) : Prop :=
  ∃ (s : ℝ) (c : ℕ → ℂ) (G : ℂ → ℂ), b*(n:ℝ) ≤ s ∧
    DifferentiableAt ℂ G 0 ∧ (∀ᶠ z in 𝓝 (0:ℂ), Complex.exp (G z) = Z z) ∧
    DivisibleOrigen (ordenInsercion J n+1)
      (fun z => P z + polError (ordenInsercion J n) c z - G z) ∧
    Recorte (ordenInsercion J n) J A s (fun a => ‖c a‖ * (2*r)^(a+1))

def constanteRecorte (b A : ℝ) (J : ℕ) : ℝ :=
  max 1 (costeIns A J / b^(J+1))

theorem realizaRecorte {b : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (Z P : ℂ → ℂ) (r : ℝ), 0 < r → DifferentiableAt ℂ P 0 →
      RecorteMascara Z P r b A J n →
      ∃ R : ℂ → ℂ, ErrorLocal Z P R r (constanteRecorte b A J / (n:ℝ)^(J+1))
        (ordenInsercion J n) := by
  filter_upwards [umbralOrdenInsercion hb hA J,eventually_gt_atTop 0] with n hn hn'
  rintro Z P r hr hp ⟨s,c,G,hs,hg,hz,he,hc⟩
  obtain ⟨hs',ho,hm⟩ := hn s hs
  have hf : DifferentiableAt ℂ (polError (ordenInsercion J n) c) 0 := by
    unfold polError
    fun_prop
  refine ⟨_,errorDeRecorte hr hA hs' ho hm hc (concordanciaExp (hp.add hf) hg hz he) ?_⟩
  have h₀ : 0 ≤ costeIns A J := by unfold costeIns; positivity
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  apply (div_le_div_of_nonneg_left h₀ (by positivity)
    (pow_le_pow_left₀ (by positivity) hs (J+1))).trans
  rw [mul_pow,← div_div]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

def pesoMascara (L : Finset ℕ) (w P : Finset ℕ → ℂ → ℂ) (e : Finset ℕ) (z : ℂ) : ℂ :=
  w e z * Complex.exp (P (L \ e) z - P L z)

/-- Operador de partición con pesos holomorfos. -/
def particionMascara (U : Finset (Finset ℕ)) (w : Finset ℕ → ℂ → ℂ) (L : Finset ℕ)
    (z : ℂ) : ℂ := Zfila U L (fun e => w e z)

/-- Aplicación conjunta a la máscara padre y a todas las hijas. A partir
de un único umbral, se satisfacen las dos condiciones del disco corto. -/
theorem discoDeMascaras {b : ℝ} (hb : 0 < b) (hA : 0 ≤ A) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (U : Finset (Finset ℕ)) (L : Finset ℕ) (j : ℕ)
      (w P : Finset ℕ → ℂ → ℂ) (r M C : ℝ), j ∈ L → 0 < r →
      DifferentiableOn ℂ (P L) (closedBall 0 (2*r)) →
      RecorteMascara (particionMascara U w L) (P L) r b A J n →
      (∀ e ∈ ramaFila U L j, DifferentiableOn ℂ (w e) (closedBall 0 (2*r)) ∧
        DifferentiableOn ℂ (P (L \ e)) (closedBall 0 (2*r)) ∧
        RecorteMascara (particionMascara U w (L \ e)) (P (L \ e)) r b A J n) →
      (∀ z ∈ closedBall (0:ℂ) (2*r), (∑ e ∈ ramaFila U L j, ‖w e z‖) ≤ M ∧
        ∀ e ∈ ramaFila U L j, (P (L \ e) z - P L z).re ≤ C) →
      let δ := constanteRecorte b A J / (n:ℝ)^(J+1)
      DatosDisco (ramaFila U L j) (pesoMascara L w P) r (M * Real.exp C) δ
        (ordenInsercion J n) ∧ δ ≤ 1 ∧ (1/2:ℝ)^(ordenInsercion J n + 1) ≤ δ := by
  have hconst : 1 ≤ constanteRecorte b A J := le_max_left _ _
  filter_upwards [realizaRecorte hb hA J,eventually_gt_atTop 0,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually_ge_atTop (constanteRecorte b A J)]
    with n hn hn' hn₁
  intro U L j w P r M C hj hr hP hZ hY hw
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  have hδ := colaAdmisible (J:=J) hn' hconst
  refine ⟨?_,(div_le_one (by positivity)).mpr ?_,hδ⟩
  · have h₀ : closedBall (0:ℂ) (2*r) ∈ 𝓝 (0:ℂ) := closedBall_mem_nhds _ (by positivity)
    have hp := hP.differentiableAt h₀
    obtain ⟨R,hR⟩ := hn _ _ r hr hp hZ
    choose! T hT using fun e he => hn _ _ r hr
      ((hY e he).2.1.differentiableAt h₀) (hY e he).2.2
    refine ⟨hr,(by positivity : 0 ≤ (1/2:ℝ)^(ordenInsercion J n + 1)).trans hδ,?_,?_,
      w,particionMascara U w L,(fun e => particionMascara U w (L \ e)),
      P L,(fun e => P (L \ e)),R,T,?_,hp,hR,?_⟩
    · exact fun e he => (hY e he).1.mul (((hY e he).2.1.sub hP).cexp)
    · intro z hz
      apply le_trans _ (mul_le_mul_of_nonneg_right (hw z hz).1 (Real.exp_pos C).le)
      rw [sum_mul]
      refine sum_le_sum fun e he => ?_
      rw [pesoMascara,norm_mul,Complex.norm_exp]
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((hw z hz).2 e he)) (norm_nonneg _)
    · exact Eventually.of_forall fun z => extraeParticion hj U (fun e => w e z)
    exact fun e he => ⟨(hY e he).1.differentiableAt h₀,Eventually.of_forall (fun _ => rfl),hT e he⟩
  · exact hn₁.trans (le_self_pow₀ (hconst.trans hn₁) (Nat.succ_ne_zero _))

end
end ReinasInserta
