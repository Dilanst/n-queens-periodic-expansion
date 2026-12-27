import ReinasPuente.Tramo
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Pérdida del producto cúbico

Acotamos la suma de logaritmos por el logaritmo de un coeficiente
binomial central. No hace falta partir la suma en un tramo con coste
logarítmico y una cola ni evaluar una integral impropia.
-/

namespace ReinasTramo
open Finset ReinasEnergia
noncomputable section
set_option maxHeartbeats 2200000

def incremento (H i : ℕ) : ℝ :=
  Real.log ((i:ℝ)+1+H) - Real.log ((i:ℝ)+1)

theorem incrementoPos (H i : ℕ) : 0 ≤ incremento H i :=
  sub_nonneg.mpr (Real.log_le_log (by positivity) (by simp))

theorem sumaLog (m H : ℕ) :
    (∑ i ∈ range m, Real.log ((i:ℝ)+1+H)) =
      Real.log ((m+H).factorial:ℝ) - Real.log (H.factorial:ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hf : 0 < ((m+H).factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
    rw [sum_range_succ,ih,show m+1+H = m+H+1 by omega, Nat.factorial_succ]
    push_cast
    rw [Real.log_mul (by positivity) hf.ne',show (m:ℝ)+1+H = (m:ℝ)+H+1 by ring]
    ring

theorem sumaIncremento (H : ℕ) :
    (∑ i ∈ range H, incremento H i) = Real.log ((H+H).choose H : ℝ) := by
  have hc : 0 < ((H+H).choose H : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : H ≤ H + H)
  have hf : 0 < (H.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h := sumaLog H 0
  simp at h
  unfold incremento
  rw [sum_sub_distrib,sumaLog,h,← Nat.add_choose_mul_factorial_mul_factorial]
  push_cast
  rw [Real.log_mul (by positivity) hf.ne',Real.log_mul hc.ne' hf.ne']
  ring

theorem dosTramos (M H : ℕ) :
    (∑ i ∈ range M, (incremento H i - incremento H (H+i))) ≤
      Real.log ((H+H).choose H : ℝ) := by
  have e := sum_range_add (incremento H) H M
  rw [Nat.add_comm H M,sum_range_add (incremento H) M H] at e
  have hs : 0 ≤ ∑ i ∈ range H, incremento H (M+i) :=
    sum_nonneg (fun i _ => incrementoPos _ _)
  rw [sum_sub_distrib,← sumaIncremento]
  linarith only [hs,e]

theorem tercioCubo {k h z : ℝ} (hk : 0 < k) (hh : 0 ≤ h) (hz : 27*z ≤ h^3) :
    1 + z/k^3 ≤ (1 + h^2/(k*(k+2*h)))^3 := by
  let v := h^2/(k*(k+2*h))
  have hv : 0 ≤ v := by unfold v; positivity
  change _ ≤ (1+v)^3
  have e : z/k^3 ≤ (h/(3*k))^3 := by
    rw [div_pow,mul_pow,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right hz (pow_nonneg hk.le 3)]
  rcases le_total k h with hkh|hhk
  · have he : h/(3*k) ≤ v := by
      unfold v
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_right hkh (mul_nonneg hh hk.le)]
    have hu := pow_le_pow_left₀ (by positivity) he 3
    linarith only [e,hu,sq_nonneg v,hv]
  · have hu : (h/(3*k))^3 ≤ v := by
      unfold v
      rw [div_pow,div_le_div_iff₀ (by positivity) (by positivity)]
      have hd : h * (k+2*h) ≤ 27*k^2 := by
        have ht := mul_le_mul hhk (show k+2*h ≤ 3*k by linarith) (by positivity) hk.le
        linarith only [ht,sq_nonneg k]
      linarith only [mul_le_mul_of_nonneg_left hd (show 0 ≤ h^2*k by positivity)]
    linarith only [e,hu,hv,sq_nonneg v,pow_nonneg hv 3]

theorem pasoCubo (i H : ℕ) {z : ℝ} (h0 : 0 ≤ z) (hz : 27*z ≤ (H:ℝ)^3) :
    Real.log (1 + z / ((i:ℝ)+1)^3) ≤
      3 * (incremento H i - incremento H (H+i)) := by
  let k := (i:ℝ)+1
  have hk : 0 < k := by unfold k; positivity
  have he : 1+(H:ℝ)^2/(k*(k+2*H)) = (k+H)^2 / (k*(k+2*H)) := by
    field_simp
    ring
  apply (Real.log_le_log (by positivity) (tercioCubo hk (Nat.cast_nonneg H) hz)).trans_eq
  rw [he,Real.log_pow,Real.log_div (by positivity) (by positivity),Real.log_pow,
    Real.log_mul hk.ne' (by positivity)]
  unfold incremento k
  push_cast
  rw [show (H:ℝ)+i+1+H = (i:ℝ)+1+2*H by ring,show (H:ℝ)+i+1=(i:ℝ)+1+H by ring]
  ring

theorem acotaProducto (M H : ℕ) (hH : 0 < H) {z : ℝ} (h0 : 0 ≤ z) (hz : 27*z ≤ (H:ℝ)^3) :
    (∑ i ∈ range M, Real.log (1 + z / ((i:ℝ)+1)^3)) ≤ 6*(H:ℝ)*Real.log 2 := by
  have hc : 0 < ((H+H).choose H : ℝ) := by exact_mod_cast Nat.choose_pos (by omega : H ≤ H+H)
  have hb : ((H+H).choose H : ℝ) ≤ (2:ℝ)^(H+H) := by
    exact_mod_cast (Nat.choose_le_two_pow (H+H) H (by omega)).le
  have ht := Real.log_le_log hc hb
  rw [Real.log_pow,Nat.cast_add] at ht
  refine (sum_le_sum (s:=range M) (fun i _ => pasoCubo i H h0 hz)).trans ?_
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left ((dosTramos M H).trans ht)
    (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)

/-- Cota explícita para la parte que distingue las colisiones del producto libre. -/
theorem perdidaProducto (C : ℝ) (hC : 0 ≤ C) (M : ℕ) (hM : 0 < M) :
    (∑ i ∈ range M, Real.log (1+C*(M:ℝ)^2/((i:ℝ)+1)^3)) ≤
      (6*(3*(C+1)+1)*Real.log 2)*(M:ℝ)^(2/3:ℝ) := by
  let x := (M:ℝ)^(2/3:ℝ)
  have h1 : (1:ℝ) ≤ M := by exact_mod_cast hM
  have hx : 1 ≤ x := Real.one_le_rpow h1 (by norm_num)
  have hx0 : 0 < x := by linarith
  have hc : x^3 = (M:ℝ)^2 := by
    unfold x
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg M),
      show (2/3:ℝ)*(↑(3:ℕ):ℝ) = (↑(2:ℕ):ℝ) by norm_num,Real.rpow_natCast]
  let H := ⌈3*(C+1)*x⌉₊
  have hl : 3*(C+1)*x ≤ (H:ℝ) := Nat.le_ceil _
  have hH : 0 < H := by
    have hp := lt_of_lt_of_le (by positivity : (0:ℝ) < 3*(C+1)*x) hl
    exact_mod_cast hp
  have hu : (H:ℝ) ≤ (3*(C+1)+1)*x := by
    have h := Nat.ceil_lt_add_one (by positivity : (0:ℝ) ≤ 3*(C+1)*x)
    unfold H
    linarith only [h,hx]
  have hz : 27*(C*(M:ℝ)^2) ≤ (H:ℝ)^3 := by
    have hm : C ≤ (C+1)^3 := by linarith only [hC,sq_nonneg C,pow_nonneg hC 3]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hl 3)
    rw [mul_pow,hc,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right hm (sq_nonneg (M:ℝ))]
  refine (acotaProducto M H hH (by positivity) hz).trans ?_
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have a := mul_le_mul_of_nonneg_right hu h2
  unfold x at a
  linarith only [a]

def costeLibre := 3*(|mayoranteStirling 0 1|+2)

/-- El producto libre se acota a todos los tamaños por el pulso de grado cero. -/
theorem sumaLibre (M : ℕ) (hM : 0 < M) :
    (∑ i ∈ range M, 3*(Real.log ((i:ℝ)+1) - Real.log (M:ℝ))) ≤
      -3*(M:ℝ) + costeLibre * (M:ℝ)^(2/3:ℝ) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have hf : 0 < (M.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have h := restoDosPuntos 0 (show 0 < 1 by decide) (show 1 ≤ M from hM)
  have hr : |1 - restoInicial M| ≤ mayoranteStirling 0 1 := by
    have e : restoInicial 1 = 1 := by simp [restoInicial]
    simpa [masaStirling,ReinasAnaliticas.parcial,e] using h
  have he := (abs_le.mp hr).1
  unfold restoInicial at he
  rw [Real.log_div hf.ne' (by positivity),Real.log_pow] at he
  have hl := Real.log_le_rpow_div hm.le (show (0:ℝ) < 2/3 by norm_num)
  have h1 := Real.one_le_rpow (show (1:ℝ) ≤ M by exact_mod_cast hM)
    (show (0:ℝ) ≤ 2/3 by norm_num)
  have hu := le_mul_of_one_le_right (abs_nonneg (mayoranteStirling 0 1)) h1
  have hs := sumaLog M 0
  simp at hs
  rw [← mul_sum,sum_sub_distrib,hs,sum_const,card_range,nsmul_eq_mul]
  unfold costeLibre
  linarith only [he,hl,h1,hu,le_abs_self (mayoranteStirling 0 1)]

theorem costeProducto (C : ℝ) (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ M : ℕ, 0 < M →
      (∑ i ∈ Finset.range M, Real.log ((((i:ℝ)+1)/M)^3 + C/M)) ≤
        -3*(M:ℝ)+ A*(M:ℝ)^(2/3:ℝ) := by
  have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  refine ⟨costeLibre + 6*(3*(C+1)+1)*Real.log 2, by unfold costeLibre; positivity, ?_⟩
  intro M hM
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  have per (i : ℕ) : Real.log ((((i:ℝ)+1)/M)^3 + C/M) =
      3*(Real.log ((i:ℝ)+1) - Real.log (M:ℝ)) + Real.log (1+C*(M:ℝ)^2/((i:ℝ)+1)^3) := by
    have h : (((i:ℝ)+1)/M)^3 + C/M =
        (((i:ℝ)+1)/M)^3*(1+C*(M:ℝ)^2/((i:ℝ)+1)^3) := by field_simp; ring
    rw [h,Real.log_mul (by positivity) (by positivity),Real.log_pow,
      Real.log_div (by positivity) hm.ne']
    norm_num
  simp_rw [per]
  rw [sum_add_distrib,add_mul,←add_assoc]
  exact add_le_add (sumaLibre M hM) (perdidaProducto C hC M hM)

/-- Al recuperar las vacancias se conserva el mismo precio para el resto. -/
theorem costeMixto (C : ℝ) (hC : 0 ≤ C) : ∃ A : ℝ, 0 ≤ A ∧ ∀ M s : ℕ, 0 < M → s ≤ M →
    (∑ i ∈ range M, (Real.log ((((i:ℝ)+1)/M)^3 + C/M) -
      (((M:ℝ)-s)/M)*(3*(Real.log ((i:ℝ)+1) - Real.log (M:ℝ))))) ≤
      -3*(s:ℝ)+ A*(M:ℝ)^(2/3:ℝ) := by
  obtain ⟨A,hA,h⟩ := costeProducto C hC
  refine ⟨A,hA,?_⟩
  intro M s hM hs
  have hp : 0 < (M:ℝ) := by exact_mod_cast hM
  have hf : 0 < (M.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos _
  have he := Real.log_le_log (div_pos (pow_pos hp M) hf)
    (Real.pow_div_factorial_le_exp (M:ℝ) hp.le M)
  rw [Real.log_exp,Real.log_div (by positivity) hf.ne',Real.log_pow] at he
  have hd : 0 ≤ ((M:ℝ)-s)/M := div_nonneg (sub_nonneg.mpr (by exact_mod_cast hs)) hp.le
  have hsum : -3*(M:ℝ) ≤ ∑ i ∈ range M, 3*(Real.log ((i:ℝ)+1) - Real.log (M:ℝ)) := by
    have hl := sumaLog M 0
    simp at hl
    rw [← mul_sum,sum_sub_distrib,hl,sum_const,card_range,nsmul_eq_mul]
    linarith only [he]
  rw [sum_sub_distrib,← mul_sum]
  refine (sub_le_sub (h M hM) (mul_le_mul_of_nonneg_left hsum hd)).trans_eq ?_
  field_simp
  <;> ring

end
end ReinasTramo
