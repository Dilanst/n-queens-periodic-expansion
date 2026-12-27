import ReinasEstabilidad.Incidencias
import ReinasEstabilidad.Balance
import ReinasEstabilidad.Energia
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

variable {x y : Tabla n} {L U ε η : ℝ}

theorem recta {ι : Type} (s : Finset ι) (w r : ι → ℝ) (b t R : ℝ)
    (hn : 0 < n) (hl : 0 < L) (hu : 0 < U)
    (hw : ∀ i, L ≤ w i ∧ w i ≤ U)
    (hb : (n:ℝ)*L ≤ (∑ i ∈ s, w i) + b)
    (hr : (∑ i ∈ s, |r i|) ≤ R)
    (hs : R ≤ 1000*(n:ℝ)*((ε+η)/L))
    (he : |(∑ i ∈ s, w i * (t+r i)) + b*t| ≤ (n:ℝ)*(ε+η)) :
    |t| ≤ tasa L U * (ε+η) := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let v := ∑ i ∈ s, w i*r i
  have h : |v| ≤ U*(1000*(n:ℝ)*((ε+η)/L)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    apply le_trans _ (mul_le_mul_of_nonneg_left (hr.trans hs) hu.le)
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [abs_mul,abs_of_pos (hl.trans_le (hw i).1)]
    exact mul_le_mul_of_nonneg_right (hw i).2 (abs_nonneg _)
  have sub : ((∑ i ∈ s, w i)+b)*t = ((∑ i ∈ s, w i*(t+r i)) + b*t) - v := by
    unfold v
    simp only [mul_add,sum_add_distrib,add_mul,sum_mul]
    ring
  apply le_of_mul_le_mul_left _ (mul_pos hn' hl)
  calc
    _ ≤ ((∑ i ∈ s, w i) + b)*|t| := mul_le_mul_of_nonneg_right hb (abs_nonneg _)
    _ = |((∑ i ∈ s, w i) + b)*t| := by
      rw [abs_mul, abs_of_pos ((mul_pos hn' hl).trans_le hb)]
    _ ≤ (n:ℝ)*(ε+η) + U*(1000*(n:ℝ)*((ε+η)/L)) := by
      rw [sub]
      exact (abs_sub _ _).trans (add_le_add he h)
    _ = _ := by unfold tasa; field_simp; ring

theorem errorDos {u v : ℝ} (a : |u - (n:ℝ)| ≤ (n:ℝ)*ε)
    (b : |v - (n:ℝ)| ≤ (n:ℝ)*η) : |u-v| ≤ (n:ℝ)*(ε+η) := by
  rw [mul_add]
  refine le_trans ?_ ((abs_sub (u-(n:ℝ)) (v-(n:ℝ))).trans (add_le_add a b))
  rw [sub_sub_sub_cancel_right]

theorem maxFila (hn : 0 < n) (hl : 0 < L) (hu : 0 < U)
    (hx : Banda x L U) (hy : Banda y L U) (ex : ErrorTabla x ε) (ey : ErrorTabla y η)
    (hs : norma (dif x y) ≤ 1000*(n:ℝ)*((ε+η)/L)) (i : Fin n) :
    |(dif x y).r i| ≤ tasa L U*(ε+η) := by
  choose w hw using fun j => pendienteExp (hx.celda i j) (hy.celda i j)
  refine recta univ w (fun j => z (dif x y) i j - (dif x y).r i) 0 _ _ hn hl hu
    (fun j => ⟨(hw j).1,(hw j).2.1⟩) ?_ (fueraFila _ i) hs ?_
  · rw [add_zero]
    simpa using sum_le_sum (s:=univ) (fun j _ => (hw j).1)
  · have h := errorDos (ex.r i) (ey.r i)
    rw [zero_mul,add_zero]
    rw [← sum_sub_distrib] at h
    refine le_trans (le_of_eq (congrArg _ (sum_congr rfl ?_))) h
    intro j _
    rw [add_sub_cancel,← zDif,← (hw j).2.2]
    rfl

theorem maxOblicua (hn : 0 < n) (hl : 0 < L) (hu : 0 < U)
    (hx : Banda x L U) (hy : Banda y L U)
    (hs : norma (dif x y) ≤ 1000*(n:ℝ)*((ε+η)/L))
    (F G : Eti n) (v u b : Fin (2*n) → ℝ)
    (H : (F = idD ∧ G = idA ∧ (fun k => v k-u k) = (dif x y).d ∧ b = (dif x y).a) ∨
         (F = idA ∧ G = idD ∧ (fun k => v k-u k) = (dif x y).a ∧ b = (dif x y).d))
    (k : Fin (2*n)) (h₁ : Real.exp (v k) ∈ Set.Icc L U)
    (h₂ : Real.exp (u k) ∈ Set.Icc L U)
    (ex : |ReinasEquilibrio.fibra x F k+(n:ℝ)*Real.exp (v k)-n| ≤ (n:ℝ)*ε)
    (ey : |ReinasEquilibrio.fibra y F k+(n:ℝ)*Real.exp (u k)-n| ≤ (n:ℝ)*η) :
    |v k-u k| ≤ tasa L U*(ε+η) := by
  choose w hw using fun t : Fin n × Fin n => pendienteExp (hx.celda t.1 t.2) (hy.celda t.1 t.2)
  obtain ⟨q,hq,_,eq⟩ := pendienteExp h₁ h₂
  refine recta (sitio F k) w (fun t => z (dif x y) t.1 t.2 - (v k-u k)) ((n:ℝ)*q) _ _
    hn hl hu (fun j => ⟨(hw j).1,(hw j).2.1⟩) ?_ (fueraOblicua _ F G _ b H k) hs ?_
  · exact (mul_le_mul_of_nonneg_left hq (Nat.cast_nonneg _)).trans
      (le_add_of_nonneg_left (sum_nonneg fun i _ => hl.le.trans (hw i).1))
  · have h := errorDos ex ey
    rw [fibraSitio,fibraSitio,add_sub_add_comm,← mul_sub,eq,← mul_assoc,← sum_sub_distrib] at h
    refine le_trans (le_of_eq (congrArg _ (congrArg (· + _) (sum_congr rfl ?_)))) h
    intro j _
    rw [add_sub_cancel,← zDif,← (hw j).2.2]
    rfl


theorem fueraColumna (t : Tabla n) (j : Fin n) :
    (∑ i, |z t i j - t.c j|) ≤ norma t := by
  have h := visitaTres univ t.r (fun i => t.d (idD i j)) (fun i => t.a (idA i j))
  have he (i : Fin n) : z t i j - t.c j = t.r i + t.d (idD i j) + t.a (idA i j) := by
    unfold z;ring
  simp only [he]
  refine h.trans ?_
  unfold norma
  exact add_le_add (add_le_add (le_add_of_nonneg_right
    (sum_nonneg fun _ _ => abs_nonneg _)) (visita univ _ _ (intInyDc j).injOn))
    (visita univ _ _ (intInyAc j).injOn)

theorem maxColumna (hn : 0 < n) (hl : 0 < L) (hu : 0 < U)
    (hx : Banda x L U) (hy : Banda y L U) (ex : ErrorTabla x ε) (ey : ErrorTabla y η)
    (hs : norma (dif x y) ≤ 1000*(n:ℝ)*((ε+η)/L)) (i : Fin n) :
    |(dif x y).c i| ≤ tasa L U*(ε+η) := by
  choose w hw using fun j => pendienteExp (hx.celda j i) (hy.celda j i)
  refine recta univ w (fun j => z (dif x y) j i - (dif x y).c i) 0 _ _ hn hl hu
    (fun j => ⟨(hw j).1,(hw j).2.1⟩) ?_ (fueraColumna _ i) hs ?_
  · rw [add_zero]
    simpa using sum_le_sum (s:=univ) (fun j _ => (hw j).1)
  · have h := errorDos (ex.c i) (ey.c i)
    rw [zero_mul,add_zero]
    rw [← sum_sub_distrib] at h
    refine le_trans (le_of_eq (congrArg _ (sum_congr rfl ?_))) h
    intro j _
    rw [add_sub_cancel,← zDif,← (hw j).2.2]
    rfl


theorem maximo : LeyMax := by
  intro n x y L U ε η hn hl hu hx hy ex ey hs
  refine ⟨maxFila hn hl hu hx hy ex ey hs,maxColumna hn hl hu hx hy ex ey hs,fun k => ?_,fun k => ?_⟩
  · exact maxOblicua hn hl hu hx hy hs idD idA x.d y.d (dif x y).a
      (.inl ⟨rfl,rfl,rfl,rfl⟩) k (hx.d k) (hy.d k) (ex.d k) (ey.d k)
  · exact maxOblicua hn hl hu hx hy hs idA idD x.a y.a (dif x y).d
      (.inr ⟨rfl,rfl,rfl,rfl⟩) k (hx.a k) (hy.a k) (ex.a k) (ey.a k)

end
end ReinasEstabilidad
