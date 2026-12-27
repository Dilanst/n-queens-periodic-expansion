import ReinasEnergia.Suma
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

variable {n : ℕ}
set_option maxHeartbeats 1600000

theorem productoProy (hn : 0 < n) (f : Linea → ℝ) :
    (1/(n:ℝ))^2 * (∑ i : Etiqueta n hn, ∑ j : Etiqueta n hn,
      proy (hojaFis j) (hojaFis i) * f (lineaFis j) * f (lineaFis i)) = axialM n f := by
  let z (i : Etiqueta n hn) := omegaRC (hojaFis i) * f (lineaFis i)
  have eq : (∑ i : Etiqueta n hn, ∑ j : Etiqueta n hn,
      proy (hojaFis j) (hojaFis i) * f (lineaFis j) * f (lineaFis i)) =
      (∑ j, z j) * (∑ i, z i) / 2 := by
    rw [Finset.mul_sum, Finset.sum_div]
    apply sum_congr rfl; intro i _
    rw [Finset.sum_mul, Finset.sum_div]
    apply sum_congr rfl; intro j _
    unfold z proy; ring
  rw [eq,show (∑ j, z j) = _ from proyExacta hn f]
  unfold axialM mediaLinea
  ring

theorem productosExactos (geo' : LeyGeo) (hn : 0 < n) (P : Perfil) (f : Linea → ℝ) :
    dobleM hn P f =
      mediaCelda (1/(n:ℝ)) (fun i j : Fin n => peso P i j * cruzados f i j) + axialM n f := by
  have h := geo' hn P f
  simp only [sub_mul,sum_sub_distrib] at h
  have hs : dobleM hn P f =
      (1/(n:ℝ))^2 * (∑ i : Etiqueta n hn, ∑ j : Etiqueta n hn,
      Hfis P (lineaFis j) (lineaFis i) * f (lineaFis j) * f (lineaFis i)) := by
    simp only [dobleM, pow_two, mul_sum, sum_mul, mul_assoc]
  rw [hs,sub_eq_iff_eq_add.mp h,mul_add,productoProy]
  unfold mediaCelda mediaLinea
  rw [← mul_sum,pow_two,mul_assoc]

theorem cruzadosExactos (f : Linea → ℝ) (i j : Fin n) :
    (vf f i + vc f j + vd n f (idD i j) + va n f (idA i j))^2 =
    cruzados f i j + (vf f i ^ 2 + vc f j ^ 2 + vd n f (idD i j)^2 + va n f (idA i j)^2) := by
  have dd : (idD i j).val ≠ 0 := by simp only [idD];omega
  have aa : (idA i j).val ≠ 0 := by simp only [idA];omega
  have e0 : caras i j 0 = (0,medio i) := rfl
  have e1 : caras i j 1 = (1,medio j) := rfl
  have e2 : caras i j 2 = linD n (idD i j) := rfl
  have e3 : caras i j 3 = linA n (idA i j) := rfl
  simp [cruzados, Fin.sum_univ_four, e0,e1,e2,e3,vf,vc,vd,va,dd,aa]
  ring

theorem cuatroCuadrados (P : Perfil) (f : Linea → ℝ) :
    mediaCelda (1/(n:ℝ)) (fun i j : Fin n =>
      peso P i j * (vf f i + vc f j + vd n f (idD i j) + va n f (idA i j))^2) =
    mediaCelda (1/(n:ℝ)) (fun i j : Fin n => peso P i j * cruzados f i j) +
    (mediaCelda (1/(n:ℝ)) (fun i j : Fin n => peso P i j * vf f i ^ 2) +
    mediaCelda (1/(n:ℝ)) (fun i j : Fin n => peso P i j * vc f j ^ 2) +
    mediaCelda (1/(n:ℝ)) (fun i j : Fin n => peso P i j * vd n f (idD i j)^2) +
    mediaCelda (1/(n:ℝ)) (fun i j : Fin n => peso P i j * va n f (idA i j)^2)) := by
  simp only [cruzadosExactos,mediaCelda,mediaLinea,mul_add,sum_add_distrib]

end
end ReinasEnergia
