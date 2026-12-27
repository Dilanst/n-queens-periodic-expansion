import ReinasMomentos.BandasMeta
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset ReinasGanancia ReinasEstabilidad
noncomputable section
set_option maxHeartbeats 1800000

variable {n : ℕ}

theorem restaBandas (i j : Fin n) (hij : i ≤ j) :
    primeroS i + (j.val - i.val) = primeroS j := by
  unfold primeroS
  change i.val ≤ j.val at hij
  omega

theorem topeBandas (i j : Fin n) (hij : i ≤ j) :
    medio i + 1/(n:ℝ) + ((j.val - i.val:ℕ):ℝ)/n = medio j + 1/(n:ℝ) := by
  rw [← otroS,restaBandas i j hij,inicioS]

theorem sumaBandas (i j : Fin n) (hij : i ≤ j) {f M L C R}
    (h : TresTramos f (medio i) (medio j) M L C R) :
    centroS f n = (∑ k ∈ range (primeroS i), L 1 (centroNatS n k)) / (n:ℝ) +
      (∑ k ∈ range (j.val - i.val), C 1 (medio i + 1/(n:ℝ) + (k:ℝ)/n)) / (n:ℝ) +
      (∑ k ∈ range (segundoS j), R 1 (medio j + 1/(n:ℝ) + (k:ℝ)/n)) / (n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast i.pos
  rw [sumaFilaS j (L:=fun _ => f) (R:=R) (fun _ _ => rfl)
    (fun x hx => h.Ri x ⟨hx.1.le,hx.2⟩)]
  rw [← restaBandas i j hij, sum_range_add,add_div]
  congr 1
  congr 1
  · congr 1
    refine sum_congr rfl ?_
    intro k hk
    apply (h.Li _ _).symm
    have hv : (k:ℝ) ≤ i.val := by exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hk)
    unfold medio centroNatS
    rw [zero_add,← add_div]
    exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith only [hv]) hp.le⟩
  · congr 1
    refine sum_congr rfl ?_
    intro k hk
    rw [otroS]
    apply (h.Ci _ _).symm
    constructor
    · exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
    · have hq : (k:ℝ)+1 ≤ ((j.val - i.val:ℕ):ℝ) := by exact_mod_cast (mem_range.mp hk)
      have hd := div_le_div_of_nonneg_right hq hp.le
      rw [add_div] at hd
      linarith only [hd,topeBandas i j hij]

theorem tresTramos : LeyTresTramos := by
  intro n i j hij f M L C R h
  have hn := i.pos
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (1/2:ℝ)/n ≤ 1/n := div_le_div_of_nonneg_right (by norm_num) hp.le
  have huv : medio i ≤ medio j := by
    have hij' : (i.val:ℝ) ≤ j.val := by exact_mod_cast (show i.val ≤ j.val from hij)
    exact div_le_div_of_nonneg_right (by linarith) hp.le
  have hl := recinto (m:=primeroS i) h.iz ewTresS (by decide) hn (limitesS i).1.le
    (0+(1/2)/n) (by positivity) (by simpa using hh)
    (by change medio i ≤ centroNatS n (primeroS i); rw [inicioS]; exact le_add_of_nonneg_right (by positivity))
    (by change centroNatS n (primeroS i) - medio i ≤ _; rw [inicioS, add_sub_cancel_left])
  have hc := recinto (m:=j.val - i.val) h.cen ewTresS (by decide) hn huv
    (medio i + 1/n) (le_add_of_nonneg_right (by positivity)) (by rw [add_sub_cancel_left])
    (by rw [topeBandas i j hij]; exact le_add_of_nonneg_right (by positivity))
    (by rw [topeBandas i j hij,add_sub_cancel_left])
  have hr := recinto (m:=segundoS j) h.de ewTresS (by decide) hn (limitesS j).2.le
    (medio j + 1/n) (le_add_of_nonneg_right (by positivity)) (by rw [add_sub_cancel_left])
    (by rw [salidaS]; exact le_add_of_nonneg_right (by positivity))
    (by rw [salidaS]; linarith only [hh])
  have he : (0:ℝ)+(1/2)/n+(primeroS i:ℝ)/n = medio i + 1/n := inicioS i
  rw [he,paredTresS hn,tapaTresS hn,cargaTresS,h.Li _ ⟨(limitesS i).1.le,le_rfl⟩] at hl
  rw [topeBandas i j hij,paredTresS hn,paredTresS hn,cargaTresS,
    h.Ci _ ⟨le_rfl,huv⟩,h.Ci _ ⟨huv,le_rfl⟩] at hc
  rw [salidaS,tapaTresS hn,paredTresS hn,cargaTresS,h.Ri _ ⟨le_rfl,(limitesS j).2.le⟩] at hr
  rw [sumaBandas i j hij h]
  unfold areaTres bordeTres centroNatS
  have hm := h.iz.1.noNeg
  have hpos : 0 ≤ M / (n:ℝ)^4 := by positivity
  rw [abs_le] at hl hc hr ⊢
  constructor
  · linear_combination hl.1 + hc.1 + hr.1 + (11/12:ℝ)*hpos
  · linear_combination hl.2 + hc.2 + hr.2 + (11/12:ℝ)*hpos

end
end ReinasMomentos
