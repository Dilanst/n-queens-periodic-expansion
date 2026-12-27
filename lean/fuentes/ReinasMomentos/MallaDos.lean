import ReinasMomentos.MallaUno
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

variable {n : ℕ}

def primeroS (i : Fin n) := i.val+1
def segundoS (i : Fin n) := n-primeroS i

theorem cuentaS (i : Fin n) : primeroS i + segundoS i = n :=
  Nat.add_sub_of_le i.isLt

theorem inicioS (i : Fin n) :
    centroNatS n (primeroS i) = medio i + 1/(n:ℝ) := by
  unfold centroNatS primeroS medio
  push_cast
  ring

theorem otroS (i : Fin n) (j : ℕ) :
    centroNatS n (primeroS i + j) = medio i + 1/(n:ℝ) + (j:ℝ)/n := by
  rw [← inicioS]
  simp only [centroNatS, Nat.cast_add, add_div,add_assoc]

theorem salidaS (i : Fin n) :
    medio i + 1/(n:ℝ) + (segundoS i:ℝ)/n = 1+(1/2)/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast i.pos
  rw [← otroS, cuentaS, centroNatS, div_self hp.ne']
  ring

theorem sumaFilaS (i : Fin n) {f : ℝ → ℝ} {L R : Campos}
    (hIz : ∀ x ∈ Set.Icc (0:ℝ) (medio i), L 1 x = f x)
    (hDe : ∀ x ∈ Set.Ioc (medio i) 1, R 1 x = f x) :
    centroS f n = (∑ j ∈ range (primeroS i), L 1 (centroNatS n j)) / (n:ℝ) +
      (∑ j ∈ range (segundoS i), R 1 (medio i + 1/(n:ℝ) + (j:ℝ)/n)) / (n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast i.pos
  rw [desdoblaS,← add_div]
  congr 1
  have eq : (∑ j ∈ range n, f (centroNatS n j)) =
      ∑ j ∈ range (primeroS i + segundoS i), f (centroNatS n j) := by rw [cuentaS]
  rw [eq, sum_range_add]
  congr 1
  · refine sum_congr rfl ?_
    intro j hj
    apply (hIz _ _).symm
    have hv : (j:ℝ) ≤ i.val := by
      exact_mod_cast Nat.le_of_lt_succ (mem_range.mp hj)
    unfold medio centroNatS
    rw [zero_add,← add_div]
    exact ⟨by positivity,div_le_div_of_nonneg_right (by linarith only [hv]) hp.le⟩
  · refine sum_congr rfl ?_
    intro j hj
    rw [otroS]
    apply (hDe _ _).symm
    constructor
    · exact lt_of_lt_of_le (lt_add_of_pos_right _ (by positivity)) (le_add_of_nonneg_right (by positivity))
    · have hq : (j:ℝ)+1 ≤ (segundoS i:ℝ) := by exact_mod_cast (mem_range.mp hj)
      have hd := div_le_div_of_nonneg_right hq hp.le
      rw [add_div] at hd
      have hz := salidaS i
      have hhalf : (1/2:ℝ)/n ≤ 1/n := div_le_div_of_nonneg_right (by norm_num) hp.le
      linarith only [hd,hz,hhalf]

theorem filaS : LeyFilaS := by
  intro n i f M L R h
  have hn := i.pos
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hh : (1/2:ℝ)/n ≤ 1/n := div_le_div_of_nonneg_right (by norm_num) hp.le
  have hl := recinto (m:=primeroS i) h.iz ewTresS (by decide) hn (limitesS i).1.le
    (0+(1/2)/n) (by positivity) (by simpa using hh)
    (by change medio i ≤ centroNatS n (primeroS i); rw [inicioS]; exact le_add_of_nonneg_right (by positivity))
    (by change centroNatS n (primeroS i) - medio i ≤ _; rw [inicioS, add_sub_cancel_left])
  have hr := recinto (m:=segundoS i) h.de ewTresS (by decide) hn (limitesS i).2.le
    (medio i + 1/n) (le_add_of_nonneg_right (by positivity)) (by rw [add_sub_cancel_left])
    (by rw [salidaS]; exact le_add_of_nonneg_right (by positivity))
    (by rw [salidaS]; linarith only [hh])
  have he : (0:ℝ)+(1/2)/n+(primeroS i:ℝ)/n = medio i + 1/n := inicioS i
  rw [he,paredTresS hn,tapaTresS hn,cargaTresS] at hl
  rw [salidaS,tapaTresS hn,paredTresS hn,cargaTresS] at hr
  have hj := (h.pesoIz _ ⟨(limitesS i).1.le,le_rfl⟩).trans
    (h.pesoDe _ ⟨le_rfl,(limitesS i).2.le⟩).symm
  rw [hj] at hl
  rw [sumaFilaS i h.pesoIz (fun x hx => h.pesoDe x ⟨hx.1.le,hx.2⟩)]
  unfold areaPartida bordePartido centroNatS
  have hm := h.iz.1.noNeg
  have hpos : 0 ≤ M / (n:ℝ)^4 := by positivity
  rw [abs_le] at hl hr ⊢
  constructor
  · linear_combination hl.1 + hr.1 + (1/12:ℝ)*hpos
  · linear_combination hl.2 + hr.2 + (1/12:ℝ)*hpos

end
end ReinasMomentos

