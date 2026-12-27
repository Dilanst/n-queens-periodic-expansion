import ReinasTasas
import Mathlib.Analysis.Complex.AbsMax

namespace ReinasInserta
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {ι : Type} {S : Finset ι} {E : Finset ι → ℝ} {η R B D : ℝ}

/-- Activaciones independientes de las filas disponibles, prolongadas a ℂ. -/
def mediaActiva (S : Finset ι) (E : Finset ι → ℝ) (z : ℂ) : ℂ :=
  ∑ Y ∈ S.powerset, (E Y : ℂ) * (z ^ Y.card * (1-z)^(S.card - Y.card))

theorem activaUno (S : Finset ι) (E : Finset ι → ℝ) :
    mediaActiva S E 1 = E S := by
  unfold mediaActiva
  rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.refl _))]
  · simp
  intro Y hY hne
  have hlt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hY,hne⟩)
  simp [zero_pow (show S.card - Y.card ≠ 0 by omega)]

theorem activaDif (S : Finset ι) (E : Finset ι → ℝ) :
    Differentiable ℂ (mediaActiva S E) := by
  unfold mediaActiva
  fun_prop

/-- Cola de Chernoff con parámetro log 2, antes de la continuación. -/
theorem activaReal (hη1 : η ≤ 1) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hglobal : ∀ Y ⊆ S, |E Y| ≤ B)
    (hcaras : ∀ Y ⊆ S, (Y.card : ℝ) ≤ η * S.card → |E Y| ≤ D)
    {z : ℝ} (hz : 0 ≤ z) (hz' : z ≤ η/2) :
    ‖mediaActiva S E z‖ ≤ D + B * Real.exp (-((Real.log 2 - 1/2) * η) * S.card) := by
  let c := -(Real.log 2 * η) * S.card
  have hz1 : 0 ≤ 1-z := by linarith
  have ht (Y : Finset ι) (hY : Y ⊆ S) :
      |E Y| ≤ D + B * Real.exp c * 2^Y.card := by
    by_cases he : (Y.card : ℝ) ≤ η * S.card
    · exact (hcaras Y hY he).trans (le_add_of_nonneg_right (by positivity))
    have hc : 0 ≤ c + Y.card * Real.log 2 := by
      dsimp [c]
      nlinarith only [mul_nonneg (sub_nonneg.mpr (le_of_not_ge he))
        (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num))]
    have hu := Real.one_le_exp hc
    rw [Real.exp_add,Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2)] at hu
    rw [mul_assoc]
    exact (hglobal Y hY).trans ((le_mul_of_one_le_right hB hu).trans (le_add_of_nonneg_left hD))
  have hb : (z+1)^S.card ≤ Real.exp (S.card * (η/2)) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity)
      ((Real.add_one_le_exp z).trans (Real.exp_le_exp.mpr hz')) _
  unfold mediaActiva
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ Y ∈ S.powerset, (D * (z ^ Y.card * (1-z)^(S.card-Y.card)) +
        (B * Real.exp c) * ((2*z) ^ Y.card * (1-z)^(S.card-Y.card))) := by
      apply sum_le_sum
      intro Y hY
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_mul,norm_pow,norm_pow,
        Complex.norm_of_nonneg hz,← Complex.ofReal_one,← Complex.ofReal_sub,
        Complex.norm_of_nonneg hz1]
      refine (mul_le_mul_of_nonneg_right (ht Y (mem_powerset.mp hY)) (by positivity)).trans_eq ?_
      rw [mul_pow]
      ring
    _ = D + B * Real.exp c * (z+1)^S.card := by
      rw [sum_add_distrib,← mul_sum,← mul_sum,sum_pow_mul_eq_add_pow,sum_pow_mul_eq_add_pow,
        show z + (1-z) = 1 by ring,one_pow,mul_one,show 2*z+(1-z) = z+1 by ring]
    _ ≤ D + B * Real.exp c * Real.exp (S.card * (η/2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hb (by positivity))
    _ = _ := by
      rw [mul_assoc,← Real.exp_add]
      dsimp [c]
      ring_nf

/-- La corona se manda a un disco por una transformación de Joukowski
normalizada en un punto real. El círculo interior recorre un segmento real. -/
def foco (L : ℝ) (w : ℂ) : ℂ := (2 + (w + w⁻¹)) / ((2 + (L + L⁻¹) : ℝ) : ℂ)

theorem focoUno {L : ℝ} (hL : 0 < L) : foco L L = 1 := by
  have h : (2 + (L + L⁻¹) : ℝ) ≠ 0 := by positivity
  unfold foco
  rw [← Complex.ofReal_inv,← Complex.ofReal_add,← Complex.ofReal_ofNat 2,
    ← Complex.ofReal_add,div_self (Complex.ofReal_ne_zero.mpr h)]

theorem focoDentro {L : ℝ} (hL : 0 < L) {w : ℂ} (hw : ‖w‖ = 1) :
    ∃ x : ℝ, 0 ≤ x ∧ x ≤ 4 / L ∧ foco L w = x := by
  have hr := abs_le.mp ((Complex.abs_re_le_norm w).trans_eq hw)
  refine ⟨(2 + 2 * w.re) / (2 + (L + L⁻¹)),div_nonneg (by linarith) (by positivity),?_,?_⟩
  · exact div_le_div₀ (by norm_num) (by linarith) hL (by linarith [inv_pos.mpr hL])
  · unfold foco
    rw [Complex.inv_eq_conj hw,Complex.add_conj,Complex.ofReal_div,Complex.ofReal_add 2 (2*w.re),
      Complex.ofReal_ofNat]

theorem focoFuera {L : ℝ} (hL : 1 ≤ L) (hR : 1 < R) {w : ℂ}
    (hw : 1 ≤ ‖w‖) (hw' : ‖w‖ ≤ R * L) : ‖foco L w‖ ≤ R := by
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := by linarith
  have hw0 : 0 < ‖w‖ := by linarith
  have hn : ‖w‖ + ‖w‖⁻¹ ≤ R*L + (R*L)⁻¹ := by
    have h1 : 1 ≤ ‖w‖ * (R*L) := one_le_mul_of_one_le_of_one_le hw (hw.trans hw')
    have h2 := mul_nonneg (sub_nonneg.mpr hw') (sub_nonneg.mpr h1)
    field_simp
    rw [div_le_div_iff₀ hw0 (mul_pos hR0 hL0)]
    linarith only [h2]
  have hi : (R * L)⁻¹ ≤ R * L⁻¹ :=
    (inv_anti₀ hL0 (le_mul_of_one_le_left hL0.le hR.le)).trans
       (le_mul_of_one_le_left (by positivity) hR.le)
  unfold foco
  rw [norm_div,Complex.norm_of_nonneg (by positivity),div_le_iff₀ (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_two]
  refine (add_le_add le_rfl (norm_add_le _ _)).trans ?_
  rw [norm_inv]
  linarith only [hR,hi,hn]

/-- Continuación con pérdida L^d. Aplicamos el principio del máximo a
(L/w)^d F(foco L w). La cota del círculo exterior no se amplifica. -/
theorem coronaActiva {L A : ℝ} {F : ℂ → ℂ}
    (hL : 1 ≤ L) (hR : 1 < R) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hd : ∀ z : ℂ, ‖z‖ ≤ R → DifferentiableAt ℂ F z)
    (hreal : ∀ x : ℝ, 0 ≤ x → x ≤ 4 / L → ‖F x‖ ≤ A)
    (hrad : ∀ z : ℂ, ‖z‖ ≤ R → ‖F z‖ ≤ B) (d : ℕ) :
    ‖F 1‖ ≤ L^d * A + B / R^d := by
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := by linarith
  have hLR : L ≤ R*L := le_mul_of_one_le_left hL0.le hR.le
  let U := (norm : ℂ → ℝ) ⁻¹' Set.Icc 1 (R*L)
  let g := fun w : ℂ => ((L:ℂ)/w)^d * F (foco L w)
  have hc : IsClosed U := isClosed_Icc.preimage continuous_norm
  have hb : Bornology.IsBounded U := isBounded_iff_forall_norm_le.mpr ⟨R*L,fun _ hw => hw.2⟩
  have hg : DiffContOnCl ℂ g U := by
    apply hc.diffContOnCl_iff.mpr
    intro w hw
    have hw0 : w ≠ 0 := norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one hw.1)
    have hi : DifferentiableAt ℂ (foco L) w := by
      unfold foco
      fun_prop (disch := assumption)
    have he := (hd _ (focoFuera hL hR hw.1 hw.2)).comp w hi
    exact (((differentiableAt_const _).div differentiableAt_id hw0).pow d |>.mul he).differentiableWithinAt
  have hu : (L:ℂ) ∈ U := by
    change 1 ≤ ‖(L:ℂ)‖ ∧ ‖(L:ℂ)‖ ≤ R * L
    rw [Complex.norm_of_nonneg hL0.le]
    exact ⟨hL,hLR⟩
  have hf (w : ℂ) (hw : w ∈ frontier U) : ‖g w‖ ≤ L^d * A + B / R^d := by
    have he : ‖w‖ ∈ frontier (Set.Icc 1 (R*L)) :=
      continuous_norm.frontier_preimage_subset _ hw
    rw [frontier_Icc (hL.trans hLR),Set.mem_insert_iff,Set.mem_singleton_iff] at he
    dsimp only [g]
    rw [norm_mul,norm_pow,norm_div,Complex.norm_of_nonneg hL0.le]
    rcases he with hi|ho
    · obtain ⟨x,hx,hx',he'⟩ := focoDentro hL0 hi
      rw [hi,div_one,he']
      exact (mul_le_mul_of_nonneg_left (hreal x hx hx') (by positivity)).trans
        (le_add_of_nonneg_right (by positivity))
    · have hh := hrad _ (focoFuera hL hR ((hL.trans hLR).trans_eq ho.symm) ho.le)
      refine (mul_le_mul_of_nonneg_left hh (by positivity)).trans ?_
      rw [ho,show L / (R*L) = R⁻¹ by field_simp; ring,inv_pow,inv_mul_eq_div]
      exact le_add_of_nonneg_left (by positivity)
  have h := Complex.norm_le_of_forall_mem_frontier_norm_le hb hg hf (subset_closure hu)
  rw [show g L = F 1 by
    dsimp only [g]
    rw [div_self (Complex.ofReal_ne_zero.mpr hL0.ne'),one_pow,one_mul,focoUno hL0]] at h
  exact h

/-- Infiere la cota de todas las filas para cada grado entero, incluido cero.
La única estimación compleja que se presupone es la cota radial de la media. -/
theorem activaEscalar (hη : 0 < η) (hη1 : η ≤ 1) (hR : 1 < R) (hR2 : R < 2)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hglobal : ∀ Y ⊆ S, |E Y| ≤ B)
    (hcaras : ∀ Y ⊆ S, (Y.card : ℝ) ≤ η * S.card → |E Y| ≤ D)
    (hrad : ∀ v : ℂ, ‖v‖ ≤ R → ‖mediaActiva S E (v/(2-v))‖ ≤ B) (d : ℕ) :
    |E S| ≤ (8/η)^d * (D + B * Real.exp (-((Real.log 2 - 1/2) * η) * S.card)) + B / R^d := by
  let F := fun v : ℂ => mediaActiva S E (v/(2-v))
  have hL : 1 ≤ 8/η := (le_div_iff₀ hη).mpr (by linarith)
  have hd (v : ℂ) (hv : ‖v‖ ≤ R) : DifferentiableAt ℂ F v := by
    have hn : 2 - v ≠ 0 := by
      intro he
      rw [← sub_eq_zero.mp he,Complex.norm_two] at hv
      exact (not_le.mpr hR2) hv
    have hi : DifferentiableAt ℂ (fun w : ℂ => w/(2-w)) v :=
      differentiableAt_id.div ((differentiableAt_const _).sub differentiableAt_id) hn
    exact (activaDif S E _).comp v hi
  have hs (x : ℝ) (hx : 0 ≤ x) (hx' : x ≤ 4 / (8/η)) :
      ‖F x‖ ≤ D + B * Real.exp (-((Real.log 2 - 1/2) * η) * S.card) := by
    rw [show 4 / (8/η) = η/2 by field_simp; ring] at hx'
    have hz : 1 ≤ 2-x := by linarith
    have he := activaReal hη1 hB hD hglobal hcaras (div_nonneg hx (by linarith : 0 ≤ 2-x))
      ((div_le_self hx hz).trans hx')
    simpa only [F,Complex.ofReal_div,Complex.ofReal_sub,Complex.ofReal_ofNat] using he
  have he := coronaActiva hL hR (by positivity) hB hd hs hrad d
  dsimp only [F] at he
  rwa [show (2:ℂ) - 1 = 1 by norm_num,div_one,activaUno,Complex.norm_real,Real.norm_eq_abs] at he

/-- Un mismo grado sirve para ambas fronteras. El redondeo sólo cuesta L. -/
theorem potenciasActiva {L : ℝ} (hL : 1 ≤ L) (hR : 1 < R) (K : ℕ) {n : ℕ} (hn : 0 < n) :
    let d := ⌈((K : ℝ) + 3) * Real.log n / Real.log R⌉₊
    L^d ≤ L * (n : ℝ)^(((K : ℝ) + 3) * Real.log L / Real.log R) ∧
    (n : ℝ)^(K+3) ≤ R^d := by
  have hn1 : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by positivity
  have hL0 : 0 < L := by linarith
  have hR0 : 0 < R := by linarith
  have hlog := Real.log_pos hR
  let a := ((K : ℝ) + 3) * Real.log n / Real.log R
  have ha : 0 ≤ a := div_nonneg (mul_nonneg (by positivity) (Real.log_nonneg hn1)) hlog.le
  constructor
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_mul hL0.ne' (by positivity),Real.log_rpow hn0]
    calc
      _ ≤ (a + 1) * Real.log L :=
        mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one ha).le (Real.log_nonneg hL)
      _ = _ := by dsimp [a]; ring
  · apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_pow]
    push_cast
    exact (div_le_iff₀ hlog).mp (Nat.le_ceil a)

/-- Pérdida polinómica para la llegada. El exponente es independiente
de los valores del error en las caras, del tamaño de la máscara y de n. -/
theorem activaOrden (hη : 0 < η) (hη1 : η ≤ 1) (hR : 1 < R) (hR2 : R < 2)
    (hB : 0 ≤ B) (hD : 0 ≤ D) (hglobal : ∀ Y ⊆ S, |E Y| ≤ B)
    (hcaras : ∀ Y ⊆ S, (Y.card : ℝ) ≤ η * S.card → |E Y| ≤ D)
    (hrad : ∀ v : ℂ, ‖v‖ ≤ R → ‖mediaActiva S E (v/(2-v))‖ ≤ B)
    (K : ℕ) {n : ℕ} (hn : 0 < n) :
    |E S| ≤ (8/η) * (n : ℝ)^(((K : ℝ) + 3) * Real.log (8/η) / Real.log R) *
      (D + B * Real.exp (-((Real.log 2 - 1/2) * η) * S.card)) + B / (n : ℝ)^(K+3) := by
  have hL : 1 ≤ 8/η := (le_div_iff₀ hη).mpr (by linarith)
  obtain ⟨h1,h2⟩ := potenciasActiva hL hR K hn
  exact (activaEscalar hη hη1 hR hR2 hB hD hglobal hcaras hrad _).trans
    (add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity))
      (div_le_div₀ hB le_rfl (by positivity) h2))

end
end ReinasInserta
