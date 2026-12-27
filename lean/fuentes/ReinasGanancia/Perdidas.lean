import ReinasGanancia.EnunciadosPerdidas
import ReinasGanancia.Orden

namespace ReinasGanancia
open ReinasExistencia ReinasAnaliticas

/-- Se rebasan simultáneamente los tres cocientes de precisión por tasa.
La elección no depende del tamaño n. -/
theorem escogeJ : LeyEscogeJ := by
  intro K lam cara fuera σ hl hc hf
  obtain ⟨i, hi⟩ := exists_nat_gt (((K:ℝ)+1+σ)/lam)
  obtain ⟨j, hj⟩ := exists_nat_gt (((K:ℝ)+2+σ)/cara)
  obtain ⟨k, hk⟩ := exists_nat_gt (((K:ℝ)+2)/fuera)
  let J := K + 2 + i + j + k
  have paso {x t : ℝ} {q : ℕ} (ht : 0 < t) (hq : x / t < q) (hb : q ≤ J) :
      x ≤ t * ((J:ℝ)+1) := by
    have hr : (q:ℝ) ≤ J := by exact_mod_cast hb
    rw [mul_comm t]
    exact (div_le_iff₀ ht).mp (by linarith only [hq, hr])
  exact ⟨J, by unfold J; omega, by unfold J; omega,
    paso hl hi (by unfold J; omega), paso hc hj (by unfold J; omega),
    paso hf hk (by unfold J; omega)⟩

theorem dosTercios : LeyDosTercios := by
  intro E hE ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt ((2*E/ε)^3)
  refine ⟨max N 1, ?_⟩
  intro n hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast (le_max_right N 1).trans hn
  have hn0 : (0:ℝ) < n := lt_of_lt_of_le zero_lt_one hn1
  have hNn : (N:ℝ) ≤ n := by exact_mod_cast (le_max_left N 1).trans hn
  have hter : 2*E/ε ≤ (n:ℝ)^(1/3:ℝ) := by
    have hr := Real.pow_rpow_inv_natCast (x := 2*E/ε) (n := 3) (by positivity) (by decide)
    have ht := Real.rpow_le_rpow (by positivity) (hN.le.trans hNn)
      (show 0 ≤ ((↑(3:ℕ):ℝ)⁻¹) by positivity)
    rw [hr] at ht
    norm_num at ht ⊢
    exact ht
  have he : 2*E ≤ ε * (n:ℝ)^(1/3:ℝ) := by
    rw [mul_comm ε]
    exact (div_le_iff₀ hε).mp hter
  have hpow := Real.one_le_rpow hn1 (show (0:ℝ) ≤ 2/3 by norm_num)
  calc
    _ ≤ 2*E * (n:ℝ)^(2/3:ℝ) := by linarith only [mul_le_mul_of_nonneg_left hpow hE]
    _ ≤ ε * (n:ℝ)^(1/3:ℝ) * (n:ℝ)^(2/3:ℝ) :=
      mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hn0.le _)
    _ = ε * n := by
      rw [mul_assoc, ← Real.rpow_add hn0, show (1/3:ℝ)+2/3=1 by norm_num, Real.rpow_one]

theorem bajaPotencia : LeyBajaPotencia := by
  intro n k t hn ht
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := Real.rpow_le_rpow_of_exponent_le hn1 ht
  rw [Real.rpow_neg (zero_le_one.trans hn1), Real.rpow_natCast, ← one_div] at h
  exact h

/-- Se absorbe cualquier potencia real fija de la cola en el grado
natural elegido para la cota exponencial ya demostrada. -/
theorem colaPotencia : LeyColaPotencia := by
  intro p s d hd
  obtain ⟨q, hq⟩ := exists_nat_gt s
  obtain ⟨L, N, hL, hN⟩ := cola (q+p) 1 d zero_le_one hd
  refine ⟨L, N, hL, ?_⟩
  intro n hn hp
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hx1 : (1:ℝ) ≤ n := by exact_mod_cast hp
  have hpow : (n:ℝ)^s ≤ (n:ℝ)^q := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hx1 hq.le
  have he : Real.exp (-d*(n:ℝ)) ≤ L / (n:ℝ)^(q+p) := by
    refine le_trans ?_ (hN n hn hp)
    dsimp only
    rw [one_mul, abs_of_nonneg (by positivity)]
    exact le_mul_of_one_le_right (Real.exp_pos _).le
      (le_add_of_nonneg_right (Real.exp_pos _).le)
  calc
    _ ≤ (n:ℝ)^q * (L / (n:ℝ)^(q+p)) :=
      mul_le_mul hpow he (Real.exp_pos _).le (pow_pos hx q).le
    _ = L / (n:ℝ)^p := by
      rw [pow_add, mul_comm ((n:ℝ)^q) ((n:ℝ)^p), ← div_div, mul_div_cancel₀ _ (pow_pos hx q).ne']

theorem cotaCosteLlegada : LeyCosteLlegada := by
  intro K J lam cara fuera σ d hJ hd
  obtain ⟨_, _, hhoja, hcara, _⟩ := hJ
  obtain ⟨L, N, hL, hN⟩ := colaPotencia (K+1) (2+σ) d hd
  refine ⟨3+L, N, by linarith only [hL], ?_⟩
  intro n hn hp
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hoja : (n:ℝ)^σ * (n:ℝ)^(-(lam*((J:ℝ)+1))) ≤ 1 / (n:ℝ)^(K+1) := by
    rw [← Real.rpow_add hx]
    apply bajaPotencia n (K+1) hp
    push_cast
    linarith only [hhoja]
  have filas : (n:ℝ)^σ * ((n:ℝ) * (n:ℝ)^(-(cara*((J:ℝ)+1)))) ≤ 1 / (n:ℝ)^(K+1) := by
    rw [← mul_assoc, ← Real.rpow_add_one hx.ne', ← Real.rpow_add hx]
    apply bajaPotencia n (K+1) hp
    push_cast
    linarith only [hcara]
  have contorno : (n:ℝ)^2 * (n:ℝ)^(-((K:ℝ)+3)) ≤ 1 / (n:ℝ)^(K+1) := by
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_add hx]
    apply bajaPotencia n (K+1) hp
    push_cast
    linarith
  unfold costeLlegada
  rw [mul_add]
  exact (add_le_add (add_le_add (add_le_add hoja filas) (hN n hn hp)) contorno).trans
    (le_of_eq (by ring))

theorem rutasPerdidas : LeyRutasPerdidas := by
  intro D presup K hK
  obtain ⟨lam, cara, fuera, σ, hl, hc, hf, datos⟩ := presup
  obtain ⟨J, hJ⟩ := escogeJ K (σ K) hl hc hf
  obtain ⟨C, A, c, d, E, N, hC, hA, hpos, hd, hE, hN⟩ := datos K J hK hJ
  obtain ⟨L, M, hL, hM⟩ := cotaCosteLlegada hJ hd
  have hCL : C ≤ C*L := le_mul_of_one_le_right hC hL
  refine ⟨J, C*L, A, c, fun n => E * (1 + (n:ℝ)^(2/3:ℝ)), max N M, hJ.1,
    hC.trans hCL, hA, hpos, dosTercios E hE, ?_⟩
  intro n hn hp
  obtain ⟨hnN, hnM⟩ := max_le_iff.mp hn
  obtain ⟨hmedia, hsoporte⟩ := hN n hnN hp
  refine ⟨hmedia, ?_⟩
  intro i hi hpi
  obtain ⟨hT, hTn, hfilas, hbuenas, hmalas⟩ := hsoporte i hi hpi
  refine ⟨hT, hTn, ?_, ?_, hmalas⟩
  · intro t ht j hj
    obtain ⟨hpos', hlog⟩ := hfilas t ht j hj
    refine ⟨hpos', hlog.trans ?_⟩
    have expone := hJ.2.2.2.2
    have hpow : (n:ℝ)^(-(fuera*((J:ℝ)+1))) ≤ 1 / (n:ℝ)^(K+2) := by
      apply bajaPotencia n (K+2) hp
      push_cast
      linarith only [expone]
    calc
      _ ≤ C * (1 / (n:ℝ)^(K+2)) := mul_le_mul_of_nonneg_left hpow hC
      _ = C / (n:ℝ)^(K+2) := by rw [← mul_div_assoc, mul_one]
      _ ≤ C*L / (n:ℝ)^(K+2) := div_le_div_of_nonneg_right hCL (by positivity)
  · intro j hj hgood
    obtain ⟨I, z, hcard, heq, hpos', hlog⟩ := hbuenas j hj hgood
    refine ⟨I, z, hcard, heq, hpos', hlog.trans ?_⟩
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hM n hnM hp) hC

theorem transferenciaPerdidas : LeyTransferenciaPerdidas := by
  intro D ℓ u hr hp hm
  exact OrdenTransferencia D ℓ u hr (rutasPerdidas D hp) hm

end ReinasGanancia
