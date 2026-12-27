import ReinasMomentos.BandasParMeta
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset ReinasGanancia ReinasEstabilidad
noncomputable section
set_option maxHeartbeats 1800000


theorem precioPar {f A L R} (h : PartidaS f (1/2) A L R)
    {n : ℕ} (hn : 0 < n) (hn' : n%2 = 0) :
    |centroS f n - (areaPartida (1/2) L R + precioMitad L R n / (n:ℝ)^2)| ≤
      8*A/(n:ℝ)^4 := by
  let k := n/2
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hk : k+k = n := by dsimp [k]; omega
  have he : (k:ℝ)/n = 1/2 := by
    have h' : (k:ℝ)+k = n := by exact_mod_cast hk
    rw [div_eq_iff hp.ne']
    linarith
  have h0 : (0:ℝ)+(1/2)/n+(k:ℝ)/n = 1/2+(1/2)/n := by rw [he];ring
  have h1 : (1/2:ℝ)+(1/2)/n+(k:ℝ)/n = 1+(1/2)/n := by rw [he];ring
  have hh : (1/2:ℝ)/n ≤ 1/n := div_le_div_of_nonneg_right (by norm_num) hp.le
  have hl := recinto (m:=k) h.iz ewTresS (by decide) hn (by norm_num)
    (0+(1/2)/n) (by positivity) (by simpa using hh)
    (by rw [h0]; exact le_add_of_nonneg_right (by positivity))
    (by rw [h0];linarith only [hh])
  have hr := recinto (m:=k) h.de ewTresS (by decide) hn (by norm_num)
    (1/2+(1/2)/n) (le_add_of_nonneg_right (by positivity)) (by linarith only [hh])
    (by rw [h1]; exact le_add_of_nonneg_right (by positivity))
    (by rw [h1];linarith only [hh])
  rw [h0,tapaTresS hn,tapaTresS hn,cargaTresS] at hl
  rw [h1,tapaTresS hn,tapaTresS hn,cargaTresS] at hr
  have split : centroS f n =
      (∑ j ∈ range k, L 1 (0+(1/2)/n+(j:ℝ)/n)) / (n:ℝ) +
      (∑ j ∈ range k, R 1 (1/2+(1/2)/n+(j:ℝ)/n)) / (n:ℝ) := by
    rw [desdoblaS,← add_div]
    congr 1
    have eq : (∑ j ∈ range n, f (centroNatS n j)) =
        ∑ j ∈ range (k+k), f (centroNatS n j) := by rw [hk]
    rw [eq,sum_range_add]
    have hj (j : ℕ) (hj : j ∈ range k) : (1/2:ℝ)/n+(j:ℝ)/n ≤ 1/2 := by
      have h' := div_le_div_of_nonneg_right
        (show (j:ℝ)+1 ≤ k by exact_mod_cast mem_range.mp hj) hp.le
      rw [add_div,he] at h'
      linarith only [h',hh]
    congr 1
    · refine sum_congr rfl ?_
      intro j ht
      exact (h.pesoIz _ ⟨by unfold centroNatS; positivity,by simpa [centroNatS] using hj j ht⟩).symm
    · refine sum_congr rfl ?_
      intro j ht
      rw [centroNatS,Nat.cast_add,add_div,← add_assoc,h0]
      exact (h.pesoDe _ ⟨by linarith [show (0:ℝ) ≤ (j:ℝ)/n by positivity,
        show (0:ℝ) ≤ (1/2:ℝ)/n by positivity],by linarith [hj j ht]⟩).symm
  rw [split,precioMitad,if_pos hn',areaPartida]
  have hm := h.iz.1.noNeg
  have hpos : 0 ≤ A / (n:ℝ)^4 := by positivity
  rw [abs_le] at hl hr ⊢
  constructor
  · linear_combination hl.1 + hr.1 + (1/12:ℝ)*hpos
  · linear_combination hl.2 + hr.2 + (1/12:ℝ)*hpos

theorem mitadCruz : LeyMitadCruz := by
  intro f A L R h
  have e (n : ℕ) (hn : 0 < n) :
      |centroS f n - (areaPartida (1/2) L R + precioMitad L R n / (n:ℝ)^2)| ≤
        8*A/(n:ℝ)^4 := by
    by_cases he : n%2 = 0
    · exact precioPar h hn he
    let i : Fin n := ⟨n/2,by omega⟩
    have hi : medio i = 1/2 := by
      have hp : (0:ℝ) < n := by exact_mod_cast hn
      have ht : (i.val:ℝ)+1+i.val = n := by
        exact_mod_cast (show i.val + 1 + i.val = n by dsimp [i];omega)
      rw [medio,div_eq_iff hp.ne']
      linarith
    have hh : PartidaS f (medio i) A L R := by rw [hi];exact h
    have ha := filaS i hh
    rw [hi] at ha
    rw [precioMitad,if_neg he]
    rw [bordePartido] at ha
    convert ha using 2
    ring
  refine ⟨e,?_,8*A,0,mul_nonneg (by norm_num) h.iz.1.noNeg,?_⟩
  · intro j _
    refine ⟨2,by decide,?_⟩
    intro n
    simp only [mitadCoef,precioMitad,Nat.add_mod_right]
  · intro n _ hn
    simpa [sumaMalla,mitadCoef,sum_range_succ] using e n hn

theorem parCruz : LeyParCruz := by
  intro P Y hf hg ht I J M h A L R hi hj
  obtain ⟨t,ha,hh⟩ := precioTrozosS hj
  have hJ : Corte (centroS J) (coefS t 0) 1 := by
    refine ⟨fun i _ => ⟨1,by decide,fun _ => rfl⟩,?_⟩
    simpa [sumaMalla,coefS,sum_range_succ] using hh
  refine ⟨t,ha,(cruzFisica hf hg ht h).2.1 _ _ (mitadCruz hi).2 hJ,?_,?_⟩
  · intro n
    norm_num [dosTerminos,mitadCoef,coefS]
  · intro n
    norm_num [dosTerminos,mitadCoef,coefS]

end
end ReinasMomentos
