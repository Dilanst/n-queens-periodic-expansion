import ReinasEstabilidad.NewtonMeta
import ReinasEstabilidad.Balance

namespace ReinasEstabilidad
open Finset
noncomputable section
set_option maxHeartbeats 1200000

/-- El segmento entre x e y queda en una banda ensanchada por exp(1).
Las tangentes en ambos extremos acotan el resto por la secante
multiplicada por el cuadrado del desplazamiento. -/
theorem restoNewtonExp {x y L U ε : ℝ}
    (hx : Real.exp x ∈ Set.Icc L U) (hε : 0 ≤ ε) (he : ε ≤ 1) (hy : |y - x| ≤ ε) :
    L / Real.exp 1 ≤ Real.exp y ∧
    Real.exp x - Real.exp y - Real.exp y * (x-y) ∈ Set.Icc 0 (U * Real.exp 1 * ε^2) := by
  obtain ⟨hd,hd'⟩ := abs_le.mp (hy.trans he)
  constructor
  · rw [div_le_iff₀ (Real.exp_pos _), ← Real.exp_add]
    exact hx.1.trans (Real.exp_le_exp.mpr (by linarith only [hd]))
  have hu := (Real.exp_pos _).le.trans hx.2
  have hx' : Real.exp x ≤ U * Real.exp 1 := by
    refine hx.2.trans (le_mul_of_one_le_right hu ?_)
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  have hy' : Real.exp y ≤ U * Real.exp 1 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hx.2 (Real.exp_pos 1).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [hd'])
  obtain ⟨a,_,ha,hsec⟩ := pendienteExp (s:=x) (t:=y) (L:=0) (U:=U * Real.exp 1)
    ⟨(Real.exp_pos _).le,hx'⟩ ⟨(Real.exp_pos _).le,hy'⟩
  have hlo := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (x-y)) (Real.exp_pos y).le
  have hhi := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y-x)) (Real.exp_pos x).le
  rw [← Real.exp_add, sub_add_cancel] at hlo hhi
  refine ⟨by linarith only [hlo],?_⟩
  calc
    _ ≤ (Real.exp x - Real.exp y) * (x-y) := by linarith only [hhi]
    _ = a * (x-y)^2 := by rw [hsec,mul_assoc,← sq]
    _ ≤ U * Real.exp 1 * (x-y)^2 := mul_le_mul_of_nonneg_right ha (sq_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hu (Real.exp_pos 1).le)
      rw [abs_sub_comm] at hy
      simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hε).mpr hy

/-- Completar un cuadrado deja la diferencia firmada de las ecuaciones.
Se anula después de sumar con el vector de prueba s - x. -/
theorem absorbeNewton {A R w x y s : ℝ} (ha : 0 ≤ A) (hw : 0 ≤ w)
    (hay : A ≤ Real.exp y)
    (hr : Real.exp x - Real.exp y - Real.exp y * (x-y) ∈ Set.Icc 0 R) :
    w * (A * (s-x))^2 ≤ w * R^2 +
      2*A * (w * (Real.exp y + Real.exp y * (s-y)) * (s-x) - w * Real.exp x * (s-x)) := by
  have hr2 := (sq_le_sq₀ hr.1 (hr.1.trans hr.2)).mpr hr.2
  have hpos := mul_nonneg (mul_nonneg ha (sub_nonneg.mpr hay)) (sq_nonneg (s-x))
  have hsq := sq_nonneg (A * (s-x) - (Real.exp x - Real.exp y - Real.exp y * (x-y)))
  linarith only [mul_le_mul_of_nonneg_left hr2 hw, mul_nonneg hw hpos, mul_nonneg hw hsq]

theorem energiaNewton {ι : Type} [Fintype ι] {V : Submodule ℝ (ι → ℝ)}
    {w b x y s : ι → ℝ} {A R : ℝ} (ha : 0 ≤ A) (hw : ∀ i, 0 ≤ w i)
    (hx : RaizProy V w b x) (hs : PasoNewton V w b y s)
    (h : ∀ i, A ≤ Real.exp (y i) ∧ Real.exp (x i) - Real.exp (y i) -
      Real.exp (y i) * (x i - y i) ∈ Set.Icc 0 R) :
    (∑ i, w i * (A * (s i - x i))^2) ≤ (∑ i, w i) * R^2 := by
  have ht := V.sub_mem hs.1 hx.1
  have eq := (hs.2 (s-x) ht).trans (hx.2 (s-x) ht).symm
  simp only [Pi.sub_apply] at eq
  have hsum := sum_le_sum (s:=univ) (fun i _ =>
    absorbeNewton (s:=s i) ha (hw i) (h i).1 (h i).2)
  rw [sum_add_distrib, ← sum_mul, ← mul_sum, sum_sub_distrib, eq, sub_self,
      mul_zero, add_zero] at hsum
  exact hsum

/-- Una masa total a lo sumo 5n² da el factor 3n al pasar de la suma
de cuadrados a una sola coordenada de peso al menos uno. -/
theorem newtonError : LeyNewton := by
  intro L U hl hu
  let A := L / Real.exp 1
  let B := U * Real.exp 1
  have ha : 0 < A := div_pos hl (Real.exp_pos _)
  have hb : 0 < B := mul_pos hu (Real.exp_pos _)
  refine ⟨3*B/A,by positivity,?_⟩
  intro ι inst V w b x y s n ε _ hw hm hx hband hε he hy hs i
  let R := B * ε^2
  have hr : 0 ≤ R := mul_nonneg hb.le (sq_nonneg _)
  have hw' (j : ι) := zero_le_one.trans (hw j)
  have hsum := energiaNewton (R:=R) ha.le hw' hx hs
    (fun j => restoNewtonExp (hband j) hε he (hy j))
  have bound : |A * (s i - x i)| ≤ 3 * (n:ℝ) * R := by
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    calc
      _ ≤ w i * (A * (s i - x i))^2 := le_mul_of_one_le_left (sq_nonneg _) (hw i)
      _ ≤ ∑ j, w j * (A * (s j - x j))^2 :=
        single_le_sum (f:=fun j => w j * (A * (s j - x j))^2)
          (fun j _ => mul_nonneg (hw' j) (sq_nonneg _)) (mem_univ i)
      _ ≤ (∑ j, w j) * R^2 := hsum
      _ ≤ 5 * (n:ℝ)^2 * R^2 := mul_le_mul_of_nonneg_right hm (sq_nonneg _)
      _ ≤ _ := by linarith only [sq_nonneg ((n:ℝ) * R)]
  rw [abs_mul, abs_of_pos ha, mul_comm A] at bound
  calc
    _ ≤ (3 * (n:ℝ) * R) / A := (le_div_iff₀ ha).mpr bound
    _ = _ := by unfold R; ring

end
end ReinasEstabilidad
