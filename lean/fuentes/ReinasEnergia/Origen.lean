import ReinasEnergia.OrigenMeta
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

open Filter ReinasExistencia ReinasAnaliticas
open scoped Topology
set_option maxHeartbeats 900000

theorem colaCampo {u : CampoRaiz} {M R : ℝ} {n : ℕ}
    (hm : 0 ≤ M) (hr : 0 ≤ R) (hn : 0 < (n:ℝ)) (hc : R / (n:ℝ) ≤ 1/2)
    (hb : ∀ j, |u.coef j n| ≤ M*R^j) (k j : ℕ) (hj : k ≤ j) :
    |sumaMalla u.coef j n - sumaMalla u.coef k n| ≤
      2*M*((R/(n:ℝ))^(k+1) - (R/(n:ℝ))^(j+1)) := by
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have hs : sumaMalla u.coef (j+1) n =
        sumaMalla u.coef j n + u.coef (j+1) n / (n:ℝ)^(j+1) :=
      sum_range_succ _ _
    have hh : |u.coef (j+1) n / (n:ℝ)^(j+1)| ≤ M * (R / (n:ℝ))^(j+1) := by
      rw [abs_div, abs_of_pos (pow_pos hn _),div_pow,← mul_div_assoc]
      exact div_le_div_of_nonneg_right (hb _) (by positivity)
    have ha := mul_le_mul_of_nonneg_left hc
      (show 0 ≤ M * (R/(n:ℝ))^(j+1) by positivity)
    rw [hs,add_sub_right_comm,pow_succ _ (j+1)]
    exact (abs_add_le _ _).trans ((add_le_add ih hh).trans (by linarith only [ha]))

theorem restoCampo : LeyRestoCampo := by
  rintro u ⟨M,R,N,hm,hr,h⟩ k
  obtain ⟨L,hl⟩ := exists_nat_gt (2*R)
  refine ⟨2*M*R^(k+1),max N L,by positivity,?_⟩
  intro n hn hn'
  have hn₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  obtain ⟨ht,hb⟩ := h n (le_of_max_le_left hn) hn'
  have hn₁ : (L:ℝ) ≤ n := by exact_mod_cast le_of_max_le_right hn
  have hc : R/(n:ℝ) ≤ 1/2 := (div_le_iff₀ hn₀).mpr (by linarith)
  unfold RestoCampo
  apply le_of_tendsto (ht.sub_const (sumaMalla u.coef k n)).abs
  filter_upwards [eventually_ge_atTop k] with j hj
  refine (colaCampo (u:=u) hm hr hn₀ hc hb k j hj).trans ?_
  rw [mul_div_assoc, ← div_pow]
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)

def subir (f : ℕ → ℕ → ℝ) := fun j n => f (j+1) n

theorem subeCampo (f : ℕ → ℕ → ℝ) (k n : ℕ) (hn : 0 < (n:ℝ)) :
    (n:ℝ)*(sumaMalla f (k+1) n - f 0 n) = sumaMalla (subir f) k n := by
  unfold sumaMalla
  rw [sum_range_succ']
  simp only [pow_zero,div_one,add_sub_cancel_right,mul_sum,subir]
  refine sum_congr rfl (fun j _ => ?_)
  rw [pow_succ]
  field_simp
  ring

theorem constanteCampo (f : ℕ → ℕ → ℝ) (k n : ℕ) :
    sumaMalla f k n = parcial f k n + f 0 n := by
  rw [sumaMalla,sum_range_succ']
  simp only [parcial,pow_zero,div_one]

theorem coefCampos (J L b : CampoRaiz) (k n : ℕ) :
    parcial (estacionarios J L b) k n =
     -parcial (subir J.coef) k n - parcial (subir (subir L.coef)) k n +
      parcial b.coef k n := by
  simp only [parcial,estacionarios,subir,add_div,sub_div,neg_div,sum_add_distrib,
    sum_sub_distrib,sum_neg_distrib]

theorem normalizacionBase {P det : ℕ → ℝ} {n : ℕ} (hd : 0 < det n) (hn : 0 < (n:ℝ)) :
    P n - (1/2)*Real.log (det n/2) + principalExacto n = logBase P det n := by
  unfold principalExacto cabezaStirling logBase
  have h4 : Real.log 4 = 2*Real.log 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
    ring
  rw [Real.log_div hd.ne' (by norm_num),Real.log_mul (by norm_num) Real.pi_pos.ne',
    Real.log_mul (by positivity) hn.ne',Real.log_mul (by norm_num) Real.pi_pos.ne',h4]
  ring

theorem exactaOrigen {P det M₂ : ℕ → ℝ} {B T : ℕ → ℕ → ℝ} {J L : CampoRaiz} (b : CampoRaiz)
    (k n : ℕ) (hn : 0 < (n:ℝ)) (hd : 0 < det n) (hb : B 0 n = -(3/2)*M₂ n)
    (ht : T 0 n = 0) (hj : J.coef 1 n = (3/2)*M₂ n - 6*M₂ n)
    (hl : L.coef 0 n = 0) (hl' : L.coef 1 n = 0) (hl'' : L.coef 2 n = 3*M₂ n) :
    principal P det principalExacto B T n - logPredictor P det J L b n -
      parcial (estacionarios J L b) k n =
      -(n:ℝ)*RestoCampo J (k+1) n - (n:ℝ)^2*RestoCampo L (k+2) n +
        RestoCampo b k n := by
  have h1 := subeCampo J.coef k n hn
  have h2 := subeCampo L.coef (k+1) n hn
  have h3 := subeCampo (subir L.coef) k n hn
  rw [constanteCampo (subir J.coef),show subir J.coef 0 n = J.coef 1 n from rfl,hj] at h1
  rw [hl,sub_zero] at h2
  rw [show subir L.coef 0 n = L.coef 1 n from rfl,hl',sub_zero,
      constanteCampo (subir (subir L.coef)),show subir (subir L.coef) 0 n = L.coef 2 n from rfl,hl''] at h3
  rw [ReinasOperador.principal,add_right_comm,normalizacionBase hd hn,hb,ht,coefCampos,logPredictor]
  unfold RestoCampo
  rw [constanteCampo b.coef]
  linear_combination -h1 - (n:ℝ)*h2 - h3


theorem origen : LeyOrigen := by
  intro P det M₂ B T J L b h hJ hL hb k
  obtain ⟨X,N,hx,hX⟩ := restoCampo hJ (k+1)
  obtain ⟨Y,M,hy,hY⟩ := restoCampo hL (k+2)
  obtain ⟨Z,K,hz,hZ⟩ := restoCampo hb k
  obtain ⟨H,hH⟩ := eventually_atTop.1 h
  refine ⟨X+Y+Z,max (max N M) (max K H),by positivity,?_⟩
  intro n hn hn'
  have h₀ : 0 < (n:ℝ) := by exact_mod_cast hn'
  obtain ⟨hd,hb₀,ht₀,hj,hl,hl',hl''⟩ := hH n (le_of_max_le_right (le_of_max_le_right hn))
  have u := hX n (le_of_max_le_left (le_of_max_le_left hn)) hn'
  have v := hY n (le_of_max_le_right (le_of_max_le_left hn)) hn'
  have w := hZ n (le_of_max_le_left (le_of_max_le_right hn)) hn'
  change |ReinasOperador.principal P det principalExacto B T n - logPredictor P det J L b n -
    parcial (estacionarios J L b) k n| ≤ _
  rw [exactaOrigen b k n h₀ hd hb₀ ht₀ hj hl hl' hl'',add_div,add_div]
  refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) w)
  · rw [abs_mul, abs_neg,abs_of_pos h₀]
    apply (mul_le_mul_of_nonneg_left u h₀.le).trans
    rw [pow_succ _ (k+1)]
    apply le_of_eq
    field_simp
    <;> ring
  · rw [abs_mul, abs_of_pos (pow_pos h₀ _)]
    apply (mul_le_mul_of_nonneg_left v (sq_nonneg _)).trans
    rw [show k+2+1 = k+1+2 by omega,pow_add]
    apply le_of_eq
    field_simp
    <;> ring

theorem cierreCampos : LeyCierreCampos := by
  intro D P det M₂ B T J L b hf hw hr h hJ hL hb hg
  exact cierreReducido D P det (logPredictor P det J L b) (estacionarios J L b) B T hf hw hr
    (fun k _ => origen (P:=P) h hJ hL hb k) hg

end
end ReinasEnergia
