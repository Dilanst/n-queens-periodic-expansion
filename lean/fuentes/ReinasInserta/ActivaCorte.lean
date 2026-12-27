import ReinasInserta.Activa
import Mathlib.Analysis.Complex.Polynomial.Basic

namespace ReinasInserta
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {ι κ : Type} {A : Finset κ} {G : Finset κ → ℝ}
  {S : Finset ι} {r : κ → ι} {B C R : ℝ}

/-- Expansión binomial con un conjunto de índices ya prescrito. -/
theorem binomioFijado {K : Type} [CommSemiring K] {T : Finset ι}
    (hT : T ⊆ S) (a b : K) :
    (∑ Y ∈ S.powerset, if T ⊆ Y then
      a^(Y.card-T.card) * b^(S.card-Y.card) else 0) = (a+b)^(S.card-T.card) := by
  rw [← sum_filter,← card_sdiff hT,← sum_pow_mul_eq_add_pow]
  refine sum_bij' (fun Y _ => Y \ T) (fun U _ => T ∪ U) ?_ ?_ ?_ ?_ ?_
  · intro Y hY
    exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hY).1)
      (Subset.refl _))
  · intro U hU
    exact mem_filter.mpr ⟨mem_powerset.mpr (union_subset hT
      ((mem_powerset.mp hU).trans sdiff_subset)),fun _ hx => mem_union.mpr (Or.inl hx)⟩
  · intro Y hY
    exact union_sdiff_of_subset (mem_filter.mp hY).2
  · intro U hU
    exact union_sdiff_cancel_left (disjoint_sdiff.mono_right (mem_powerset.mp hU))
  · intro Y hY
    obtain ⟨h,h'⟩ := mem_filter.mp hY
    have he := card_le_card h'
    dsimp only
    rw [card_sdiff h',card_sdiff hT,show S.card-T.card-(Y.card-T.card) = S.card-Y.card by omega]

theorem extiendeActiva {T : Finset ι} (hT : T ⊆ S) (f : Finset ι → ℝ) :
    (∑ U ∈ T.powerset, f U) = ∑ U ∈ S.powerset, if U ⊆ T then f U else 0 := by
  rw [← sum_filter]
  have he : S.powerset.filter (fun U => U ⊆ T) = T.powerset := by
    ext U
    exact ⟨fun h => mem_powerset.mpr (mem_filter.mp h).2,fun h =>
      mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp h).trans hT),mem_powerset.mp h⟩⟩
  rw [he]

/-- Diferencia en el origen de la función de sitios activos. -/
def diferenciaActiva (G : Finset κ → ℝ) (U : Finset κ) : ℝ :=
  ∑ V ∈ U.powerset, (-1:ℝ)^(U.card-V.card) * G V

theorem invierteActiva (G : Finset κ → ℝ) (A : Finset κ) :
    (∑ U ∈ A.powerset, diferenciaActiva G U) = G A := by
  calc
    _ = ∑ U ∈ A.powerset, ∑ V ∈ A.powerset,
        (if V ⊆ U then (-1:ℝ)^(U.card-V.card) * 1^(A.card-U.card) else 0) * G V := by
      apply sum_congr rfl
      intro U hU
      rw [diferenciaActiva,extiendeActiva (mem_powerset.mp hU)]
      simp only [one_pow,mul_one,ite_mul,zero_mul]
    _ = ∑ V ∈ A.powerset, ((-1:ℝ)+1)^(A.card-V.card) * G V := by
      rw [sum_comm]
      apply sum_congr rfl
      intro V hV
      rw [← sum_mul,binomioFijado (mem_powerset.mp hV)]
    _ = _ := by
      rw [sum_eq_single_of_mem A (mem_powerset.mpr (Subset.refl _))]
      · simp
      intro V hV hne
      have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hV,hne⟩)
      simp [zero_pow (show A.card - V.card ≠ 0 by omega)]

/-- El promedio de un monomio de indicadores cuenta filas distintas. -/
theorem indicadorActivo {T : Finset ι} (hT : T ⊆ S) (z : ℂ) :
    (∑ Y ∈ S.powerset, if T ⊆ Y then z^Y.card * (1-z)^(S.card-Y.card) else 0) =
      z^T.card := by
  have h := congrArg (fun x => z^T.card * x) (binomioFijado hT z (1-z))
  dsimp only at h
  rw [mul_sum,show z + (1-z) = 1 by ring,one_pow,mul_one] at h
  refine Eq.trans ?_ h
  apply sum_congr rfl
  intro Y _
  by_cases hY : T ⊆ Y
  · rw [if_pos hY,if_pos hY,← mul_assoc,← pow_add,Nat.add_sub_of_le (card_le_card hY)]
  · simp only [if_neg hY,mul_zero]

/-- Al activar filas se activan todos los sitios de la máscara en esas filas. -/
def porFilas (A : Finset κ) (r : κ → ι) (G : Finset κ → ℝ) (Y : Finset ι) : ℝ :=
  G (A.filter fun a => r a ∈ Y)

theorem porFilasEq (A : Finset κ) (r : κ → ι) (G : Finset κ → ℝ) (Y : Finset ι) :
    porFilas A r G Y = ∑ U ∈ A.powerset, if U.image r ⊆ Y then diferenciaActiva G U else 0 := by
  unfold porFilas
  rw [← invierteActiva G,extiendeActiva (filter_subset _ A)]
  apply sum_congr rfl
  intro U hU
  have hi : U ⊆ A.filter (fun a => r a ∈ Y) ↔ U.image r ⊆ Y := by
    rw [image_subset_iff]
    exact ⟨fun h _ ha => (mem_filter.mp (h ha)).2,fun h a ha =>
      mem_filter.mpr ⟨mem_powerset.mp hU ha,h a ha⟩⟩
  simp only [hi]

theorem sitioGlobal (hG : ∑ U ∈ A.powerset, (2:ℝ)^U.card * |diferenciaActiva G U| ≤ B)
    (Y : Finset ι) : |porFilas A r G Y| ≤ B := by
  rw [porFilasEq]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum ?_).trans hG)
  intro U _
  split
  · exact le_mul_of_one_le_left (abs_nonneg _) (one_le_pow₀ (by norm_num))
  · rw [abs_zero]
    positivity

theorem mediaSitios (hS : ∀ a ∈ A, r a ∈ S) (G : Finset κ → ℝ) (z : ℂ) :
    mediaActiva S (porFilas A r G) z =
      ∑ U ∈ A.powerset, (diferenciaActiva G U : ℂ) * z^(U.image r).card := by
  unfold mediaActiva
  simp_rw [porFilasEq,Complex.ofReal_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro U hU
  have hT : U.image r ⊆ S :=
    image_subset_iff.mpr fun a ha => hS a (mem_powerset.mp hU ha)
  rw [← indicadorActivo hT z,mul_sum]
  apply sum_congr rfl
  intro Y _
  by_cases hY : U.image r ⊆ Y <;> simp [hY]

theorem sitioRadial (hS : ∀ a ∈ A, r a ∈ S)
    (hG : ∑ U ∈ A.powerset, (2:ℝ)^U.card * |diferenciaActiva G U| ≤ B)
    {z : ℂ} (hz : ‖z‖ ≤ 2) : ‖mediaActiva S (porFilas A r G) z‖ ≤ B := by
  rw [mediaSitios hS]
  refine (norm_sum_le _ _).trans ((sum_le_sum ?_).trans hG)
  intro U _
  rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,mul_comm]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_left₀ (norm_nonneg _) hz _).trans
    (pow_le_pow_right₀ (by norm_num) card_image_le)) (abs_nonneg _)

theorem mediaResta (S : Finset ι) (F P : Finset ι → ℝ) (z : ℂ) :
    mediaActiva S (fun Y => F Y - P Y) z = mediaActiva S F z - mediaActiva S P z := by
  simp only [mediaActiva,Complex.ofReal_sub,sub_mul,sum_sub_distrib]

theorem radioActiva {v : ℂ} (hR : R ≤ 4/3) (hv : ‖v‖ ≤ R) :
    ‖v/(2-v)‖ ≤ 2 := by
  have hi := norm_sub_norm_le (2 : ℂ) v
  rw [Complex.norm_two] at hi
  rw [norm_div,div_le_iff₀ (by linarith : 0 < ‖(2:ℂ)-v‖)]
  linarith

/-- Las dos cotas que se usan en activaOrden se deducen de la norma de
activación por sitios y del control del potencial en las caras y en el disco. -/
theorem errorSitios {P : Finset ι → ℝ} (hR : R ≤ 4/3) (hS : ∀ a ∈ A, r a ∈ S)
    (hG : ∑ U ∈ A.powerset, (2:ℝ)^U.card * |diferenciaActiva G U| ≤ B)
    (hP : ∀ Y ⊆ S, |P Y| ≤ C)
    (hPrad : ∀ v : ℂ, ‖v‖ ≤ R → ‖mediaActiva S P (v/(2-v))‖ ≤ C) :
    (∀ Y ⊆ S, |porFilas A r G Y - P Y| ≤ B + C) ∧
    (∀ v : ℂ, ‖v‖ ≤ R →
      ‖mediaActiva S (fun Y => porFilas A r G Y - P Y) (v/(2-v))‖ ≤ B + C) := by
  constructor
  · intro Y hY
    exact (abs_sub _ _).trans (add_le_add (sitioGlobal hG Y) (hP Y hY))
  · intro v hv
    rw [mediaResta]
    exact (norm_sub_le _ _).trans
      (add_le_add (sitioRadial hS hG (radioActiva hR hv)) (hPrad v hv))

/-- Forma discreta de la condición de grado de los coeficientes del potencial. -/
def gradoActivo (S : Finset ι) (p : Finset ι → ℝ) (a : ℕ) : Prop :=
  ∃ c : Finset ι → ℝ, ∀ Y ⊆ S,
    p Y = ∑ T ∈ S.powerset.filter (fun T => T.card ≤ a), if T ⊆ Y then c T else 0

theorem mediaGrado {p : Finset ι → ℝ} {a : ℕ} (h : gradoActivo S p a) :
    ∃ c : Finset ι → ℝ, ∀ z : ℂ,
      mediaActiva S p z = ∑ T ∈ S.powerset.filter (fun T => T.card ≤ a), (c T : ℂ) * z^T.card := by
  obtain ⟨c,hc⟩ := h
  let D := S.powerset.filter (fun T => T.card ≤ a)
  refine ⟨c,fun z => ?_⟩
  unfold mediaActiva
  have he (Y : Finset ι) (hY : Y ∈ S.powerset) :
      (p Y : ℂ) * (z^Y.card * (1-z)^(S.card-Y.card)) =
        ∑ T ∈ D, ((if T ⊆ Y then c T else 0 : ℝ) : ℂ) * (z^Y.card * (1-z)^(S.card-Y.card)) := by
    rw [hc Y (mem_powerset.mp hY),Complex.ofReal_sum,sum_mul]
  rw [sum_congr rfl he,sum_comm]
  apply sum_congr rfl
  intro T hT
  rw [← indicadorActivo (mem_powerset.mp (mem_filter.mp hT).1) z,mul_sum]
  apply sum_congr rfl
  intro Y _
  by_cases hY : T ⊆ Y <;> simp [hY]

theorem mediaSegmento {p : Finset ι → ℝ} (hp : ∀ Y ⊆ S, |p Y| ≤ B)
    {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : ‖mediaActiva S p x‖ ≤ B := by
  unfold mediaActiva
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Y ∈ S.powerset, B * (x^Y.card * (1-x)^(S.card-Y.card)) := by
      apply sum_le_sum
      intro Y hY
      have hn := sub_nonneg.mpr hx'
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_pow,norm_pow,
        Complex.norm_of_nonneg hx,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_of_nonneg hn]
      exact mul_le_mul_of_nonneg_right (hp Y (mem_powerset.mp hY)) (by positivity)
    _ = _ := by
      rw [← mul_sum,sum_pow_mul_eq_add_pow,show x + (1-x) = 1 by ring,one_pow,mul_one]

theorem raizActiva (q : ℂ) :
    ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ ≤ 1 ∧ u + u⁻¹ = q := by
  obtain ⟨x,hx⟩ := IsAlgClosed.exists_pow_nat_eq (q^2 - 4) (show 0 < 2 by decide)
  let u := (q+x)/2
  let w := (q-x)/2
  have he : u*w = 1 := by
    dsimp only [u,w]
    linear_combination -hx/4
  have hs : u+w = q := by dsimp only [u,w]; ring
  have helper (a b : ℂ) (hab : a*b = 1) (h : a+b = q) (ha : ‖a‖ ≤ 1) :
      a ≠ 0 ∧ ‖a‖ ≤ 1 ∧ a + a⁻¹ = q := by
    have ha' : a ≠ 0 := by intro h0; simp [h0] at hab
    exact ⟨ha',ha,by rw [← h,← mul_left_cancel₀ ha' (show a * a⁻¹ = a*b by
      rw [mul_inv_cancel₀ ha',hab])]⟩
  by_cases hu : ‖u‖ ≤ 1
  · exact ⟨u,helper _ _ he hs hu⟩
  have hw : ‖w‖ ≤ 1 := by
    have hn : ‖u‖ * ‖w‖ = 1 := by rw [← norm_mul,he,norm_one]
    exact (le_mul_of_one_le_left (norm_nonneg _) (le_of_not_ge hu)).trans_eq hn
  exact ⟨w,helper _ _ ((mul_comm w u).trans he) ((add_comm w u).trans hs) hw⟩

/-- En la imagen del disco de radio 2/√3 basta una constante racional
estrictamente menor que 4 para controlar la raíz exterior. -/
theorem elipseActiva {v : ℂ} (hv : ‖v‖^2 ≤ 4/3) :
    ∃ u : ℂ, u ≠ 0 ∧ ‖u‖ ≤ 1 ∧ ‖u⁻¹‖ ≤ 23/6 ∧
      v/(2-v) = (2 + (u + u⁻¹))/4 := by
  have hi : 2 - v ≠ 0 := by
    intro h
    rw [← sub_eq_zero.mp h,Complex.norm_two] at hv
    norm_num at hv
  have he : ‖6*v-4‖^2 + 32 = 12*‖2-v‖^2 + 24*‖v‖^2 := by
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.re_ofNat,Complex.im_ofNat]
    ring
  let q : ℂ := 4*(v/(2-v))-2
  have hq : ‖q‖ ≤ 7/2 := by
    rw [show q = (6*v-4)/(2-v) by dsimp [q];field_simp;ring,
      norm_div,div_le_iff₀ (norm_pos_iff.mpr hi)]
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [he,hv,sq_nonneg ‖2-v‖]
  obtain ⟨u,hu,hu',huq⟩ := raizActiva q
  refine ⟨u,hu,hu',?_,?_⟩
  · by_cases hs : ‖u‖ ≤ 1/3
    · have hi' := norm_sub_le q u
      rw [← huq,add_sub_cancel_left] at hi'
      rw [← huq] at hq
      linarith
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num : (0:ℝ) < 1/3) (le_of_not_ge hs)).trans (by norm_num)
  · rw [huq]
    dsimp [q]
    ring

/-- Desigualdad de Bernstein por el principio del máximo para el
polinomio u^a p((2+u+1/u)/4). La expresión Q también vale en cero. -/
theorem bernsteinActiva {p : Finset ι → ℝ} {a : ℕ} (hg : gradoActivo S p a)
    (hp : ∀ Y ⊆ S, |p Y| ≤ B/4^a) {v : ℂ} (hv : ‖v‖^2 ≤ 4/3) :
    ‖mediaActiva S p (v/(2-v))‖ ≤ B * (23/24)^a := by
  obtain ⟨c,hc⟩ := mediaGrado hg
  let D := S.powerset.filter (fun T => T.card ≤ a)
  let Q := fun w : ℂ => ∑ T ∈ D, (c T : ℂ) *
    (((2*w + (w^2 + 1))/4)^T.card * w^(a-T.card))
  have hd : Differentiable ℂ Q := by dsimp only [Q]; fun_prop
  have hQ (w : ℂ) (hw : w ≠ 0) :
      Q w = mediaActiva S p ((2+(w+w⁻¹))/4) * w^a := by
    rw [hc,sum_mul]
    apply sum_congr rfl
    intro T hT
    have ht : T.card ≤ a := (mem_filter.mp hT).2
    rw [show (2*w+(w^2+1))/4 = ((2+(w+w⁻¹))/4)*w by field_simp; ring,
      mul_pow,mul_assoc,mul_assoc,← pow_add,Nat.add_sub_of_le ht]
  have hf (w : ℂ) (hw : w ∈ frontier (Metric.closedBall (0:ℂ) 1)) : ‖Q w‖ ≤ B/4^a := by
    have hw' : ‖w‖ = 1 := by
      simpa only [Metric.mem_sphere,dist_zero_right] using Metric.frontier_closedBall_subset_sphere hw
    have hn : w ≠ 0 := norm_pos_iff.mp (by rw [hw'];norm_num)
    have hr := abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hw')
    have hr' : (2 + (w+w⁻¹))/4 = (((2 + 2*w.re)/4 : ℝ) : ℂ) := by
      rw [Complex.inv_eq_conj hw',Complex.add_conj,Complex.ofReal_div,Complex.ofReal_add]
      norm_num
    rw [hQ w hn,hr',norm_mul,norm_pow,hw',one_pow,mul_one]
    exact mediaSegmento hp (by linarith) (by linarith)
  obtain ⟨u,hu,h1,h2,he⟩ := elipseActiva hv
  have hmem : u ∈ Metric.closedBall (0:ℂ) 1 := by simpa only [Metric.mem_closedBall,
    dist_zero_right] using h1
  have hb := Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_closedBall
    hd.diffContOnCl hf (subset_closure hmem)
  rw [hQ _ hu,← he,norm_mul,norm_pow] at hb
  have hB : 0 ≤ B/4^a := le_trans (by positivity) hb
  calc
    _ = ‖mediaActiva S p (v/(2-v))‖ * ‖u‖^a * ‖u⁻¹‖^a := by
      rw [norm_inv,inv_pow,mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hu)),mul_one]
    _ ≤ B/4^a * (23/6)^a := mul_le_mul hb (pow_le_pow_left₀ (norm_nonneg _) h2 _) (by positivity) hB
    _ = _ := by rw [div_mul_eq_mul_div, mul_div_assoc,← div_pow]; norm_num

/-- Los coeficientes reales se evalúan en t=1. La suma geométrica
controla uniformemente el potencial en todas las caras y en el disco. -/
theorem potencialActivo {P : Finset ι → ℝ} {p : ℕ → Finset ι → ℝ}
    (hR : R^2 ≤ 4/3) (hB : 0 ≤ B)
    (hs : ∀ Y ⊆ S, HasSum (fun a => p a Y) (P Y))
    (hg : ∀ a, gradoActivo S (p a) a)
    (hp : ∀ a, ∀ Y ⊆ S, |p a Y| ≤ B/4^a) :
    (∀ Y ⊆ S, |P Y| ≤ 24*B) ∧
    (∀ v : ℂ, ‖v‖ ≤ R → ‖mediaActiva S P (v/(2-v))‖ ≤ 24*B) := by
  have hgeo : HasSum (fun a : ℕ => B * (23/24)^a) (24*B) := by
    convert (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 23/24)
      (by norm_num)).mul_left B using 1
    ring
  constructor
  · intro Y hY
    rw [← Real.norm_eq_abs]
    refine (hs Y hY).norm_le_of_bounded hgeo ?_
    intro a
    rw [Real.norm_eq_abs]
    refine (hp a Y hY).trans ?_
    rw [div_eq_mul_inv,← inv_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _) hB
  · intro v hv
    let z : ℂ := v/(2-v)
    have hsum : HasSum (fun a : ℕ => mediaActiva S (p a) z) (mediaActiva S P z) := by
      unfold mediaActiva
      exact hasSum_sum (f := fun Y : Finset ι => fun a : ℕ =>
        (p a Y : ℂ) * (z^Y.card * (1-z)^(S.card-Y.card))) (fun Y hY =>
        (Complex.hasSum_ofReal.mpr (hs Y (mem_powerset.mp hY))).mul_right _)
    exact hsum.norm_le_of_bounded hgeo (fun a =>
      bernsteinActiva (hg a) (hp a) ((pow_le_pow_left₀ (norm_nonneg _) hv 2).trans hR))

/-- Versión combinada sin una hipótesis de continuación compleja del error. -/
theorem errorSeries {P : Finset ι → ℝ} {p : ℕ → Finset ι → ℝ}
    (hR : R^2 ≤ 4/3) (hC : 0 ≤ C) (hS : ∀ a ∈ A, r a ∈ S)
    (hG : ∑ U ∈ A.powerset, (2:ℝ)^U.card * |diferenciaActiva G U| ≤ B)
    (hs : ∀ Y ⊆ S, HasSum (fun a => p a Y) (P Y))
    (hg : ∀ a, gradoActivo S (p a) a)
    (hp : ∀ a, ∀ Y ⊆ S, |p a Y| ≤ C/4^a) :
    (∀ Y ⊆ S, |porFilas A r G Y - P Y| ≤ B + 24*C) ∧
    (∀ v : ℂ, ‖v‖ ≤ R →
      ‖mediaActiva S (fun Y => porFilas A r G Y - P Y) (v/(2-v))‖ ≤ B + 24*C) := by
  obtain ⟨hP,hPrad⟩ := potencialActivo hR hC hs hg hp
  exact errorSitios (by nlinarith) hS hG hP hPrad

/-- Coeficiente de Taylor real del potencial mediante la integral de Cauchy.
Tomar la parte real evita tener que elegir una rama real fuera del segmento. -/
def coefActivo (f : ℂ → ℂ) (a : ℕ) : ℝ :=
  (cauchyPowerSeries f 0 4 a (fun _ => 1)).re

theorem cauchyActivo {f : ℂ → ℂ} (hf : ∀ z : ℂ, ‖z‖ = 4 → ‖f z‖ ≤ C) (a : ℕ) :
    |coefActivo f a| ≤ C / 4^a := by
  unfold coefActivo
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [cauchyPowerSeries_apply]
  refine le_trans (b := 4 * ((1/4)^a * ((4:ℝ)⁻¹ * C))) ?_ ?_
  · apply circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const (by norm_num)
    intro z hz
    have he : ‖z‖ = 4 := by simpa only [Metric.mem_sphere,dist_zero_right] using hz
    rw [norm_smul,norm_smul,sub_zero,norm_pow,norm_div,norm_one,norm_inv,he]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf z he) (by norm_num))
      (by positivity)
  · rw [div_pow,one_pow]
    exact le_of_eq (by ring)

theorem sumaActivo {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (Metric.closedBall 0 4)) :
    HasSum (coefActivo f) (f 1).re := by
  let d : NNReal := ⟨4,by norm_num⟩
  have hd : 0 < d := by change (0:ℝ) < 4;norm_num
  have hu : (1:ℂ) ∈ EMetric.ball 0 (d : ENNReal) := by
    rw [Metric.emetric_ball_nnreal, Metric.mem_ball,dist_zero_right,norm_one]
    change (1:ℝ) < 4
    norm_num
  have he := (hf.hasFPowerSeriesOnBall (R := d) hd).hasSum hu
  rw [zero_add] at he
  exact Complex.hasSum_re he

/-- De la norma de activación, el disco holomorfo y la regla de grado al
par de estimaciones de activaOrden. El potencial sólo se evalúa en t=1. -/
theorem errorHolomorfo {F : Finset ι → ℂ → ℂ} (hR : R^2 ≤ 4/3) (hC : 0 ≤ C)
    (hS : ∀ a ∈ A, r a ∈ S)
    (hG : ∑ U ∈ A.powerset, (2:ℝ)^U.card * |diferenciaActiva G U| ≤ B)
    (hd : ∀ Y ⊆ S, DifferentiableOn ℂ (F Y) (Metric.closedBall 0 4))
    (hf : ∀ Y ⊆ S, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ C)
    (hg : ∀ a, gradoActivo S (fun Y => coefActivo (F Y) a) a) :
    (∀ Y ⊆ S, |porFilas A r G Y - (F Y 1).re| ≤ B + 24*C) ∧
    (∀ v : ℂ, ‖v‖ ≤ R →
      ‖mediaActiva S (fun Y => porFilas A r G Y - (F Y 1).re) (v/(2-v))‖ ≤ B + 24*C) :=
  errorSeries (P := fun Y => (F Y 1).re) (p := fun a Y => coefActivo (F Y) a)
    hR hC hS hG (fun _ hY => sumaActivo (hd _ hY)) hg
      (fun _ Y hY => cauchyActivo (hf Y hY) _)

end
end ReinasInserta
