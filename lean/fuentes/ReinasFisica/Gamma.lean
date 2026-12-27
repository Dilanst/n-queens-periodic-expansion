import ReinasRetorno
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Aproximación gamma de los menores. Se toma el logaritmo de la razón
del aproximante y el ancla, de modo que el argumento de la rama queda
en el disco de centro uno y radio un medio. El error en la permanente
real se compara con el módulo del aproximante. -/
namespace ReinasFisica.Gamma
open Finset Metric MeasureTheory ReinasRecorte ReinasComponentes.Llegada
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {H L : E → ℂ} {r C ε : ℝ} {x : E} {s : ℕ} {D : Fin s → Fin s → ℝ}

structure Carta (H L : E → ℂ) (r C : ℝ) : Prop where
  aproximante : AnalyticOnNhd ℂ H (ball 0 r)
  ancla : AnalyticOnNhd ℂ L (ball 0 r)
  techo : ∀ x ∈ ball (0:E) r, ‖L x‖ ≤ C
  cerca : ∀ x ∈ ball (0:E) r, ‖H x - Complex.exp (L x)‖ * Real.exp C ≤ 1/2

def campo (H L : E → ℂ) (x : E) :=
  L x + Complex.log (H x * Complex.exp (-L x))

theorem reduce (h : Carta H L r C) (hx : x ∈ ball (0:E) r) :
    ‖Complex.exp (-L x)‖ ≤ Real.exp C := by
  rw [Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (by rw [norm_neg]; exact h.techo x hx))

theorem disco (h : Carta H L r C) (hx : x ∈ ball (0:E) r) :
    ‖H x * Complex.exp (-L x) - 1‖ ≤ 1/2 := by
  have he : (H x - Complex.exp (L x)) * Complex.exp (-L x) =
      H x * Complex.exp (-L x) - 1 := by
    rw [sub_mul,← Complex.exp_add,add_neg_cancel,Complex.exp_zero]
  rw [← he,norm_mul]
  exact (mul_le_mul_of_nonneg_left (reduce h hx) (norm_nonneg _)).trans (h.cerca x hx)

theorem rama (h : Carta H L r C) (hx : x ∈ ball (0:E) r) :
    H x * Complex.exp (-L x) ∈ Complex.slitPlane := by
  have he := Complex.mem_slitPlane_of_norm_lt_one
    ((disco h hx).trans_lt (by norm_num : (1:ℝ)/2 < 1))
  rw [show (1:ℂ) + (H x * Complex.exp (-L x) - 1) =
    H x * Complex.exp (-L x) by ring] at he
  exact he

theorem analitica (h : Carta H L r C) :
    AnalyticOnNhd ℂ (campo H L) (ball 0 r) := by
  intro x hx
  exact (h.ancla x hx).add
    (((h.aproximante x hx).mul (h.ancla x hx).neg.cexp').clog (rama h hx))

theorem cota (h : Carta H L r C) (hx : x ∈ ball (0:E) r) :
    ‖campo H L x‖ ≤ C + 1 := by
  refine (norm_add_le _ _).trans (add_le_add (h.techo x hx) ?_)
  have hu : ‖1 - H x * Complex.exp (-L x)‖ ≤ 1/2 := by
    rw [norm_sub_rev]
    exact disco h hx
  have hb := ReinasDiscos.Ancla.cotaLogModo hu (by norm_num)
  rw [sub_sub_cancel] at hb
  norm_num at hb
  linarith only [hu,hb]

theorem recupera (h : Carta H L r C) (hx : x ∈ ball (0:E) r) :
    Complex.exp (campo H L x) = H x := by
  have hn := (Complex.mem_slitPlane_iff_arg.mp (rama h hx)).2
  rw [campo,Complex.exp_add,Complex.exp_log hn,mul_left_comm,← Complex.exp_add,
    add_neg_cancel,Complex.exp_zero,mul_one]

theorem inferior (h : Carta H L r C) (hx : x ∈ ball (0:E) r) :
    1 ≤ ‖H x‖ * (2 * Real.exp C) := by
  have he := norm_sub_norm_le (1:ℂ) (H x * Complex.exp (-L x))
  rw [norm_one,norm_sub_rev,norm_mul] at he
  have ht := mul_le_mul_of_nonneg_left (reduce h hx) (norm_nonneg (H x))
  linarith only [he,ht,disco h hx]

theorem superior (h : Carta H L r C) (hx : x ∈ ball (0:E) r) :
    ‖H x‖ ≤ Real.exp (C+1) := by
  rw [← recupera h hx,Complex.norm_exp]
  exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (cota h hx))

theorem noNeg (hD : ∀ i j, 0 ≤ D i j) : 0 ≤ Hhoja D := by
  have hp : 0 ≤ perHoja D :=
    sum_nonneg fun σ _ => prod_nonneg fun i _ => hD i (σ i)
  unfold Hhoja
  positivity

/-- La desigualdad triangular inversa permite usar directamente el
módulo en las caras físicas, sin imponer que H sea real fuera de ellas. -/
theorem relativo (h : Carta H L r C) (hx : x ∈ ball (0:E) r) (ha : 0 ≤ Hhoja D)
    (he : ‖(Hhoja D : ℂ) - H x‖ * (2 * Real.exp C) ≤ ε) :
    ∃ y : ℝ, |y| ≤ ε ∧ Hhoja D = Real.exp (campo H L x).re * (1+y) := by
  have e : Real.exp (campo H L x).re = ‖H x‖ := by
    rw [← Complex.norm_exp,recupera h hx]
  have hp : 0 < ‖H x‖ := by rw [← e]; exact Real.exp_pos _
  have ht := abs_norm_sub_norm_le (Hhoja D : ℂ) (H x)
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ha] at ht
  refine ⟨(Hhoja D - ‖H x‖) / ‖H x‖,?_,?_⟩
  · rw [abs_div,abs_of_pos hp,div_le_iff₀ hp]
    calc
      _ ≤ |Hhoja D - ‖H x‖| * (‖H x‖ * (2 * Real.exp C)) :=
        le_mul_of_one_le_right (abs_nonneg _) (inferior h hx)
      _ = |Hhoja D - ‖H x‖| * (2 * Real.exp C) * ‖H x‖ := by ring
      _ ≤ ε * ‖H x‖ := mul_le_mul_of_nonneg_right
        ((mul_le_mul_of_nonneg_right ht (by positivity)).trans he) hp.le
  rw [e]
  field_simp

section Ventana

variable {W : Set ℝ} {δ η τ : ℝ} {S : ℝ → ℂ} {v : ℂ}

theorem exacta (hs : 0 < s) (D : Fin s → Fin s → ℝ) :
    (Hhoja D : ℂ) = ∫ t : ℝ in Set.Ioi 0, integrando D 1 t := by
  have he := (discoUno hs D).symm.trans (gammaCompleja hs D 1)
  exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') he

def peso (s : ℕ) (S : ℝ → ℂ) (t : ℝ) := (densidad s t : ℂ) * S t

theorem centro (hw : MeasurableSet W) (hw' : W ⊆ Set.Ioi 0)
    (hd : 0 ≤ δ) (hi : IntegrableOn (peso s S) W)
    (hc : ∀ t ∈ W, ‖parcialesZ D ((s:ℝ)/t : ℝ) - S t‖ ≤ δ) :
    ‖(∫ t in W, integrando D 1 t) - ∫ t in W, peso s S t‖ ≤ δ := by
  have hf := (integrableDisco D 1).mono_set hw'
  have hg := (densidadUno s).1.mono_set hw'
  rw [← integral_sub hf hi]
  refine (norm_integral_le_integral_norm _).trans
    ((setIntegral_mono_on (Integrable.norm (Integrable.sub hf hi)) (Integrable.mul_const hg δ)
      hw ?_).trans ?_)
  · intro t ht
    have ht' : 0 < t := hw' ht
    have hnn : 0 ≤ densidad s t := by unfold densidad; positivity
    have he : integrando D 1 t = (densidad s t : ℂ) * parcialesZ D ((s:ℝ)/t : ℝ) := by
      unfold integrando parcialesZ
      rw [mul_sum]
      refine sum_congr rfl fun U _ => ?_
      push_cast
      ring
    change ‖integrando D 1 t - peso s S t‖ ≤ densidad s t * δ
    rw [he,peso,← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (hc t ht) hnn
  rw [integral_mul_const]
  have hnn : 0 ≤ (∫ t in Set.Ioi 0 \ W, densidad s t) := by
    apply setIntegral_nonneg (measurableSet_Ioi.diff hw)
    intro t ht
    have ht' : 0 < t := ht.1
    unfold densidad
    positivity
  rw [integral_diff hw (densidadUno s).1 hw',(densidadUno s).2] at hnn
  exact mul_le_of_le_one_left hd (sub_nonneg.mp hnn)

/-- Se distingue el error dentro de la ventana, la cola de la integral
del polinomio y el coste de condicionar la densidad gamma. -/
theorem ventana (hs : 0 < s) (hw : MeasurableSet W) (hw' : W ⊆ Set.Ioi 0)
    (hd : 0 ≤ δ) (hi : IntegrableOn (peso s S) W)
    (hc : ∀ t ∈ W, ‖parcialesZ D ((s:ℝ)/t : ℝ) - S t‖ ≤ δ)
    (hm : (∫ t in W, peso s S t) = ((∫ t in W, densidad s t : ℝ) : ℂ) * v)
    (hp : (∫ t in Set.Ioi 0 \ W, ‖integrando D 1 t‖) ≤ η)
    (ht : (∫ t in Set.Ioi 0 \ W, densidad s t) ≤ τ) :
    ‖(Hhoja D : ℂ) - v‖ ≤ δ + η + τ * ‖v‖ := by
  let w := ∫ t in Set.Ioi 0 \ W, densidad s t
  have hw0 : 0 ≤ w := by
    apply setIntegral_nonneg (measurableSet_Ioi.diff hw)
    intro t ht'
    have ht'' : 0 < t := ht'.1
    unfold densidad
    positivity
  have hw1 : w = 1 - ∫ t in W, densidad s t := by
    unfold w
    rw [integral_diff hw (densidadUno s).1 hw',(densidadUno s).2]
  have he : (Hhoja D : ℂ) - v =
      ((∫ t in W, integrando D 1 t) - ∫ t in W, peso s S t) +
      (∫ t in Set.Ioi 0 \ W, integrando D 1 t) - (w:ℂ) * v := by
    rw [hm,hw1,integral_diff hw (integrableDisco D 1) hw',exacta hs D,
      Complex.ofReal_sub,Complex.ofReal_one]
    ring
  rw [he]
  refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans
    (add_le_add (centro hw hw' hd hi hc) ((norm_integral_le_integral_norm _).trans hp))) ?_)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hw0]
  exact mul_le_mul_of_nonneg_right ht (norm_nonneg _)

theorem desdeVentana (h : Carta H L r C) (hx : x ∈ ball (0:E) r)
    (ha : 0 ≤ Hhoja D) (hs : 0 < s) (hw : MeasurableSet W) (hw' : W ⊆ Set.Ioi 0)
    (hd : 0 ≤ δ) (hi : IntegrableOn (peso s S) W)
    (hc : ∀ t ∈ W, ‖parcialesZ D ((s:ℝ)/t : ℝ) - S t‖ ≤ δ)
    (hm : (∫ t in W, peso s S t) = ((∫ t in W, densidad s t : ℝ) : ℂ) * H x)
    (hp : (∫ t in Set.Ioi 0 \ W, ‖integrando D 1 t‖) ≤ η)
    (ht : (∫ t in Set.Ioi 0 \ W, densidad s t) ≤ τ) (ht' : 0 ≤ τ)
    (he : (δ + η + τ * Real.exp (C+1)) * (2 * Real.exp C) ≤ ε) :
    ∃ y : ℝ, |y| ≤ ε ∧ Hhoja D = Real.exp (campo H L x).re * (1+y) := by
  apply relativo h hx ha
  refine (mul_le_mul_of_nonneg_right ((ventana hs hw hw' hd hi hc hm hp ht).trans ?_)
    (by positivity)).trans he
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (superior h hx) ht')

end Ventana

section Colas

variable {a b : ℝ}

def intervalo (s : ℕ) (a b : ℝ) := Set.Icc ((s:ℝ)/a) ((s:ℝ)/b)
def tasa (a : ℝ) := Real.log a - (a-1)*a⁻¹
def cola (s : ℕ) (a b : ℝ) := Real.exp (-(min (tasa a) (tasa b) * s)) * (a⁻¹ + b⁻¹)

theorem intervaloPos (hs : 0 < s) (ha : 0 < a) : intervalo s a b ⊆ Set.Ioi 0 :=
  fun _ ht => lt_of_lt_of_le (by positivity : 0 < (s:ℝ)/a) ht.1

theorem tasaPos (ha : 0 < a) (hne : a ≠ 1) : 0 < tasa a := by
  have h := Real.log_lt_sub_one_of_pos (inv_pos.mpr ha)
    (fun hh => hne (inv_eq_one.mp hh))
  rw [Real.log_inv] at h
  unfold tasa
  rw [sub_mul,mul_inv_cancel₀ ha.ne',one_mul]
  linarith only [h]

theorem exterior (ha : 1 < a) (hb' : b < 1) {t : ℝ}
    (ht : t ∉ intervalo s a b) :
    (a-1)*t - (s:ℝ)*Real.log a ≤ -(min (tasa a) (tasa b) * s) ∨
    (b-1)*t - (s:ℝ)*Real.log b ≤ -(min (tasa a) (tasa b) * s) := by
  have hmin (c : ℝ) (h : min (tasa a) (tasa b) ≤ tasa c) :
      (c-1)*((s:ℝ)/c) - s*Real.log c ≤ -(min (tasa a) (tasa b) * s) := by
    have hl := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg s : 0 ≤ (s:ℝ))
    unfold tasa at *
    rw [div_eq_mul_inv]
    linarith only [hl]
  by_cases hl : (s:ℝ)/a ≤ t
  · have hr := le_of_not_ge (fun h : t ≤ (s:ℝ)/b => ht ⟨hl,h⟩)
    right
    linarith only [hmin b (min_le_right _ _),
      mul_le_mul_of_nonpos_left hr (sub_nonpos.mpr hb'.le)]
  left
  linarith only [hmin a (min_le_left _ _),
    mul_le_mul_of_nonneg_left (le_of_not_ge hl) (sub_nonneg.mpr ha.le)]

/-- La misma dilatación controla las colas de la masa y del polinomio
sin tomar valores absolutos de los coeficientes por separado. -/
theorem dilata (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (F : ℝ → ℝ → ℝ) (hpos : ∀ z, 0 < z → ∀ t, 0 < t → 0 ≤ F z t)
    (hi : ∀ z, 0 < z → IntegrableOn (F z) (Set.Ioi 0))
    (hd : ∀ z, 0 < z → ∀ t, 0 < t →
      F 1 t = Real.exp ((z-1)*t - (s:ℝ)*Real.log z) * F z (z*t))
    (B : ℝ) (hA : (∫ t in Set.Ioi 0, F a t) ≤ B) (hB : (∫ t in Set.Ioi 0, F b t) ≤ B) :
    (∫ t in Set.Ioi 0 \ intervalo s a b, F 1 t) ≤ cola s a b * B := by
  have ha' := zero_lt_one.trans ha
  let e := Real.exp (-(min (tasa a) (tasa b) * s))
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hi' (z) (hz : 0 < z) : IntegrableOn (fun t => F z (z*t)) (Set.Ioi 0) := by
    rw [integrableOn_Ioi_comp_mul_left_iff (F z) 0 hz,mul_zero]
    exact hi z hz
  let G := fun t => e * (F a (a*t) + F b (b*t))
  have hg : IntegrableOn G (Set.Ioi 0) :=
    Integrable.const_mul ((hi' a ha').add (hi' b hb)) e
  have hG (t : ℝ) (ht : 0 < t) : 0 ≤ G t :=
    mul_nonneg he (add_nonneg (hpos a ha' _ (mul_pos ha' ht)) (hpos b hb _ (mul_pos hb ht)))
  have hW : MeasurableSet (Set.Ioi 0 \ intervalo s a b) :=
    measurableSet_Ioi.diff measurableSet_Icc
  refine (setIntegral_mono_on ((hi 1 one_pos).mono_set Set.diff_subset)
    (hg.mono_set Set.diff_subset) hW ?_).trans
      ((setIntegral_mono_set hg ?_ ?_).trans ?_)
  · intro t ht
    have ht' : 0 < t := ht.1
    unfold G
    rw [mul_add]
    have h₁ := hpos a ha' _ (mul_pos ha' ht')
    have h₂ := hpos b hb _ (mul_pos hb ht')
    rcases exterior ha hb' ht.2 with h | h
    · rw [hd a ha' t ht']
      exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr h) h₁) (mul_nonneg he h₂)
    rw [hd b hb t ht']
    exact le_add_of_nonneg_of_le (mul_nonneg he h₁)
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr h) h₂)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hG t ht
  · exact Filter.Eventually.of_forall fun _ ht => ht.1
  unfold G
  rw [integral_const_mul,integral_add (hi' a ha') (hi' b hb),
    integral_comp_mul_left_Ioi (F a) 0 ha',integral_comp_mul_left_Ioi (F b) 0 hb,
    mul_zero,mul_zero,smul_eq_mul,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr ha'.le))
    (mul_le_mul_of_nonneg_left hB (inv_nonneg.mpr hb.le))) he).trans_eq ?_
  unfold e cola
  ring

theorem colaMasa (s : ℕ) (ha : 1 < a) (hb : 0 < b) (hb' : b < 1) :
    (∫ t in Set.Ioi 0 \ intervalo s a b, densidad s t) ≤ cola s a b := by
  have he := dilata (s:=s) ha hb hb' (fun _ => densidad s)
    (fun _ _ t ht => by unfold densidad; positivity)
    (fun _ _ => (densidadUno s).1) (fun _ hz t _ => cambiaDensidad s hz t)
    1 (densidadUno s).2.le (densidadUno s).2.le
  rwa [mul_one] at he

open ReinasDoble.Borde ReinasDiscos.Ancla

theorem colaPolinomio {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K ρ : ℝ} (ha : 1 < a) (hb : 0 < b) (hb' : b < 1) (hg : a*ρ < 1)
    (hd : Clase D K ρ) (f : Campos D μ) :
    (∫ t in Set.Ioi 0 \ intervalo s a b, ‖integrando D 1 t‖) ≤
      cola s a b * Real.exp (coste K ρ a * Real.sqrt s) := by
  have ha' := zero_lt_one.trans ha
  have he := dilata (s:=s) ha hb hb' (fun z t => ‖integrando D z t‖)
    (fun _ _ _ _ => norm_nonneg _) (fun z _ => Integrable.norm (integrableDisco D z))
    (fun z hz t ht => by simpa using dilataGamma D 1 hz ht)
    (Real.exp (coste K ρ a * Real.sqrt s))
    (crecimientoGamma hd ha'.le hg f (a:ℂ) (by simp [abs_of_pos ha']))
    (crecimientoGamma hd ha'.le hg f (b:ℂ) (by simpa [abs_of_pos hb] using (hb'.trans ha).le))
  simpa using he

end Colas

section Momentos

/-- Núcleo de la ventana en la variable y = k/t, válido también para
el tamaño complejo k próximo al tamaño de la máscara inicial. -/
def nucleo (k : ℂ) (y : ℝ) : ℂ :=
  ((y:ℂ)^2)⁻¹ * Complex.exp (-k * ((y⁻¹ + Real.log y - 1 : ℝ) : ℂ))

def media (W : Set ℝ) (w f : ℝ → ℂ) :=
  (∫ y in W, w y * f y) / (∫ y in W, w y)

def m0 (W : Set ℝ) (w : ℝ → ℂ) := ∫ y in W, ‖w y‖
def m1 (W : Set ℝ) (w : ℝ → ℂ) := ‖∫ y in W, w y * ((y:ℂ)-1)‖
def m2 (W : Set ℝ) (w : ℝ → ℂ) := ∫ y in W, ‖w y‖ * (y-1)^2

/-- El primer momento queda dentro de la norma para conservar su
cancelación. Sólo la masa y el segundo momento se pagan en valor absoluto. -/
theorem momentos {W : Set ℝ} {w f : ℝ → ℂ} {p z : ℂ} {A B : ℝ}
    (hw : MeasurableSet W) (h0 : IntegrableOn w W)
    (h1 : IntegrableOn (fun y => w y * ((y:ℂ)-1)) W)
    (h2 : IntegrableOn (fun y => ‖w y‖ * (y-1)^2) W)
    (hf : IntegrableOn (fun y => w y * f y) W)
    (hj : (∫ y in W, w y) ≠ 0)
    (ht : ∀ y ∈ W, ‖f y - z - ((y:ℂ)-1)*p‖ ≤ A + B*(y-1)^2) :
    ‖media W w f - z‖ ≤
      (m0 W w * A + m2 W w * B + m1 W w * ‖p‖) / ‖∫ y in W, w y‖ := by
  let G := fun y : ℝ => (w y * f y - w y * z) - w y * ((y:ℂ)-1) * p
  have hi : IntegrableOn G W :=
    Integrable.sub (Integrable.sub hf (Integrable.mul_const h0 z)) (Integrable.mul_const h1 p)
  have hm : ‖∫ y in W, G y‖ ≤ m0 W w * A + m2 W w * B := by
    refine (norm_integral_le_integral_norm _).trans
      ((setIntegral_mono_on (Integrable.norm hi)
        (Integrable.add (Integrable.mul_const (Integrable.norm h0) A)
          (Integrable.mul_const h2 B)) hw ?_).trans_eq ?_)
    · intro y hy
      have he : G y = w y * (f y - z - ((y:ℂ)-1)*p) := by unfold G; ring
      rw [he,norm_mul]
      refine (mul_le_mul_of_nonneg_left (ht y hy) (norm_nonneg _)).trans_eq ?_
      change ‖w y‖ * (A + B*(y-1)^2) = ‖w y‖ * A + ‖w y‖ * (y-1)^2 * B
      ring
    change (∫ y in W, ‖w y‖ * A + ‖w y‖ * (y-1)^2 * B) = _
    rw [integral_add (Integrable.mul_const (Integrable.norm h0) A) (Integrable.mul_const h2 B),
      integral_mul_const,integral_mul_const]
    rfl
  have he : (∫ y in W, w y * f y) - (∫ y in W, w y) * z =
      (∫ y in W, G y) + (∫ y in W, w y * ((y:ℂ)-1)) * p := by
    unfold G
    have hi' : IntegrableOn (fun y => w y * f y - w y * z) W :=
      Integrable.sub hf (Integrable.mul_const h0 z)
    rw [integral_sub hi' (Integrable.mul_const h1 p),
      integral_sub hf (Integrable.mul_const h0 z),integral_mul_const,integral_mul_const]
    ring
  rw [media,div_sub' hj,norm_div,he]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_add_le _ _).trans (add_le_add hm ?_)
  rw [norm_mul,m1]

variable {W : Set ℝ} {w f : E → ℝ → ℂ} {p : E → ℂ} {A B : ℝ}

/-- Una sola ventana y un mismo truncamiento para todo el dominio.
La estimación se expresa en los momentos de la densidad sin normalizar. -/
theorem desdeMomentos (hw : MeasurableSet W)
    (hL : AnalyticOnNhd ℂ L (ball 0 r)) (hl : ∀ x ∈ ball (0:E) r, ‖L x‖ ≤ C)
    (hN : AnalyticOnNhd ℂ (fun x => ∫ y in W, w x y * f x y) (ball 0 r))
    (hJ : AnalyticOnNhd ℂ (fun x => ∫ y in W, w x y) (ball 0 r))
    (hj : ∀ x ∈ ball (0:E) r, (∫ y in W, w x y) ≠ 0)
    (hi : ∀ x ∈ ball (0:E) r,
      IntegrableOn (w x) W ∧ IntegrableOn (fun y => w x y * ((y:ℂ)-1)) W ∧
      IntegrableOn (fun y => ‖w x y‖ * (y-1)^2) W ∧ IntegrableOn (fun y => w x y * f x y) W)
    (ht : ∀ x ∈ ball (0:E) r, ∀ y ∈ W,
      ‖f x y - Complex.exp (L x) - ((y:ℂ)-1)*p x‖ ≤ A + B*(y-1)^2)
    (hc : ∀ x ∈ ball (0:E) r,
      (m0 W (w x)*A + m2 W (w x)*B + m1 W (w x)*‖p x‖) /
        ‖∫ y in W, w x y‖ * Real.exp C ≤ 1/2) :
    Carta (fun x => media W (w x) (f x)) L r C := by
  refine ⟨fun x hx => (hN x hx).div (hJ x hx) (hj x hx),hL,hl,?_⟩
  intro x hx
  obtain ⟨h0,h1,h2,hf⟩ := hi x hx
  exact (mul_le_mul_of_nonneg_right (momentos hw h0 h1 h2 hf (hj x hx) (ht x hx))
    (Real.exp_pos _).le).trans (hc x hx)

end Momentos

section Fisica

open Filter ReinasDoble.Borde ReinasDiscos.Ancla ReinasInserta
open scoped Topology

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {K ρ a b R M : ℝ} {q : ℕ} {F : ℂ → ℂ}

/-- El control de las torres en la circunferencia grande se deduce
de los mismos campos que controlan las dos colas. -/
theorem torres (h : Clase D K ρ) (hr : 0 ≤ R) (hg : R*ρ < 1) (f : Campos D μ)
    {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖parcialesZ D z‖ ≤ Real.exp (coste K ρ R * Real.sqrt s) := by
  let v := z ^ (((2:ℕ):ℂ)⁻¹)
  have hv : v^2 = z := Complex.cpow_nat_inv_pow _ (by norm_num)
  have hw := f.wick v
  rw [hv] at hw
  rw [hw]
  refine (norm_integral_le_of_norm_le (laplace h hr hg).1
    (Eventually.of_forall fun x => ?_)).trans (laplace h hr hg).2
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (radialNN x)]
  apply mul_le_mul_of_nonneg_left _ (radialNN x)
  have hs : 0 < (s:ℝ) := by exact_mod_cast h.tam
  have he := energiaNN D x
  have hh := faseLe f h.tam v x
  rw [hv] at hh
  refine hh.trans ?_
  have hl : 1 + ‖z‖ * energia D x / s ≤ Real.exp (R * energia D x / s) := by
    have hm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hz he) hs.le
    linarith only [hm,Real.add_one_le_exp (R * energia D x / s)]
  refine (pow_le_pow_left₀ (by positivity) hl s).trans_eq ?_
  rw [← Real.exp_nat_mul]
  congr 1
  field_simp

/-- El radio exterior sólo necesita margen estricto sobre a.
La divisibilidad es una identidad local en el origen. -/
theorem propaga (ha : 0 < a) (hr : a ≤ R)
    (hf : DifferentiableOn ℂ F (closedBall 0 R))
    (hM : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ M)
    (hg : DivisibleOrigen q F) {z : ℂ} (hz : ‖z‖ ≤ a) :
    ‖F z‖ ≤ M * (a/R)^q := by
  obtain ⟨u,hu,he⟩ := hg
  let G := fun w : ℂ => if w = 0 then u 0 else F w / w^q
  have hG : DifferentiableAt ℂ G 0 := by
    refine hu.congr_of_eventuallyEq ?_
    filter_upwards [he] with w hw
    by_cases hw' : w = 0
    · simp [G,hw']
    simp only [G,if_neg hw',hw,mul_div_cancel_left₀ _ (pow_ne_zero q hw')]
  have hmul (w : ℂ) : F w = w^q * G w := by
    by_cases hw : w = 0
    · subst w
      simpa [G] using he.self_of_nhds
    simp only [G,if_neg hw,mul_div_cancel₀ _ (pow_ne_zero q hw)]
  have hdiff : DifferentiableOn ℂ G (closedBall 0 R) := by
    intro w hw
    by_cases hw' : w = 0
    · subst w
      exact hG.differentiableWithinAt
    refine ((hf w hw).div (differentiableWithinAt_id.pow q)
        (pow_ne_zero q hw')).congr_of_eventuallyEq ?_ ?_
    · filter_upwards [eventually_ne_nhdsWithin hw'] with v hv
      simp [G,hv]
    simp [G,hw']
  have hp := ha.trans_le hr
  have hc : DiffContOnCl ℂ G (ball 0 R) := by
    apply DifferentiableOn.diffContOnCl
    rwa [closure_ball _ hp.ne']
  have hle : ‖G z‖ ≤ M / R^q := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball hc ?_ ?_
    · rw [frontier_ball _ hp.ne']
      intro w hw
      have hw' : ‖w‖ = R := by simpa only [mem_sphere,dist_zero_right] using hw
      have hm := hM w hw'
      rw [hmul w,norm_mul,norm_pow,hw',mul_comm] at hm
      exact (le_div_iff₀ (by positivity)).mpr hm
    rw [closure_ball _ hp.ne',mem_closedBall,dist_zero_right]
    exact hz.trans hr
  rw [hmul z,norm_mul,norm_pow]
  refine (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz q) hle
    (norm_nonneg _) (by positivity)).trans_eq ?_
  rw [div_pow]
  ring

def costeCentro (s q : ℕ) (K ρ a R M : ℝ) :=
  (Real.exp (coste K ρ R * Real.sqrt s) + M) * (a/R)^q

theorem aproxima (h : Clase D K ρ) (ha : 1 < a) (hr : a < R) (hg : R*ρ < 1)
    (f : Campos D μ) (hf : DifferentiableOn ℂ F (closedBall 0 R))
    (hm : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ M)
    (hd : DivisibleOrigen q (fun z => parcialesZ D z - F z))
    (t : ℝ) (ht : t ∈ intervalo s a b) :
    ‖parcialesZ D ((s:ℝ)/t : ℝ) - F ((s:ℝ)/t : ℝ)‖ ≤ costeCentro s q K ρ a R M := by
  have ha' := zero_lt_one.trans ha
  have hp : 0 < t := intervaloPos h.tam ha' ht
  have ht' : (s:ℝ)/t ≤ a := by
    rw [div_le_iff₀ hp,mul_comm]
    exact (div_le_iff₀ ha').mp ht.1
  have hz : ‖(((s:ℝ)/t : ℝ):ℂ)‖ ≤ a := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact ht'
  have hR : Differentiable ℂ (parcialesZ D) := by unfold parcialesZ; fun_prop
  refine propaga ha' hr.le (hR.differentiableOn.sub hf) ?_ hd hz
  intro z he
  exact (norm_sub_le _ _).trans (add_le_add (torres h (ha'.trans hr).le hg f he.le) (hm z he))

def precio (s q : ℕ) (K ρ a b R M C : ℝ) :=
  (costeCentro s q K ρ a R M + cola s a b * Real.exp (coste K ρ a * Real.sqrt s) +
    cola s a b * Real.exp (C+1)) * (2 * Real.exp C)

/-- El presupuesto depende sólo del corte q, de la dimensión viva s y
de los parámetros uniformes de la ventana, del radio y de la clase. -/
theorem fisica (hc : Carta H L r C) (hx : x ∈ ball (0:E) r)
    (h : Clase D K ρ) (ha : 1 < a) (hb : 0 < b) (hb' : b < 1)
    (hr : a < R) (hg : R*ρ < 1) (f : Campos D μ)
    (hf : DifferentiableOn ℂ F (closedBall 0 R)) (hM : 0 ≤ M)
    (hm : ∀ z : ℂ, ‖z‖ = R → ‖F z‖ ≤ M)
    (hd : DivisibleOrigen q (fun z => parcialesZ D z - F z))
    (hi : IntegrableOn (peso s (fun t => F ((s:ℝ)/t : ℝ))) (intervalo s a b))
    (hv : (∫ t in intervalo s a b, peso s (fun u => F ((s:ℝ)/u : ℝ)) t) =
       ((∫ t in intervalo s a b, densidad s t : ℝ) : ℂ) * H x)
    (he : precio s q K ρ a b R M C ≤ ε) :
    ∃ y : ℝ, |y| ≤ ε ∧ Hhoja D = Real.exp (campo H L x).re * (1+y) := by
  have ha' := zero_lt_one.trans ha
  have hR := ha'.trans hr
  have hg' : a*ρ < 1 := by
    by_cases hρ : 0 ≤ ρ
    · exact (mul_le_mul_of_nonneg_right hr.le hρ).trans_lt hg
    exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos ha'.le (le_of_not_ge hρ)) zero_lt_one
  refine desdeVentana hc hx (noNeg fun i j => (h.entrada i j).1) h.tam
    measurableSet_Icc (intervaloPos h.tam ha') ?_ hi (aproxima h ha hr hg f hf hm hd)
    hv (colaPolinomio ha hb hb' hg' h f) (colaMasa s ha hb hb') ?_ he
  · unfold costeCentro
    positivity
  unfold cola
  positivity

end Fisica

end
end ReinasFisica.Gamma
