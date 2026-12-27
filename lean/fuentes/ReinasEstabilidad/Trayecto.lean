import ReinasEstabilidad.TrayectoMeta
import ReinasEstabilidad.Fisica
import ReinasEstabilidad.Itera
import ReinasEstabilidad.Proyeccion
import ReinasEstabilidad.NewtonError
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

open ReinasOperador ReinasL2

theorem trayecto : LeyTrayecto := by
  intro F n hn
  have hw := (levantaFisico n hn).1
  obtain ⟨Y,h₀,hY⟩ := iniciaItera proyeccion (espacioNewton n) (masas n)
    (blancoNewton n) (levanta (muestraLog F n)) hw
  refine ⟨Y,⟨h₀,hY⟩,?_⟩
  intro Z hZ
  funext k
  induction k with
  | zero => exact hZ.1.trans h₀.symm
  | succ k ih =>
    refine (proyeccion (espacioNewton n) (masas n) (blancoNewton n) (Y k) hw).unique ?_ (hY k)
    rw [← ih]
    exact hZ.2 k

theorem logInicio {F : Perfil} {y : Tabla n}
    (hr : ∀ i, Real.exp (y.r i) = F.fila (medio i))
    (hc : ∀ j, Real.exp (y.c j) = F.columna (medio j))
    (hd : ∀ k, Real.exp (y.d k) = F.resta (nd n k))
    (ha : ∀ k, Real.exp (y.a k) = F.suma (na n k)) :
    muestraLog F n = y := by
  simp only [muestraLog,←hr,←hc,←hd,←ha,Real.log_exp]

theorem bandaLevanta {x : Tabla n} (hx : Exacta x) :
    ∀ i, Real.exp (levanta x i) ∈ Set.Icc bajo alto := by
  have h := bandaExacta hx
  rintro (⟨i,j⟩| (k|k))
  · exact h.celda i j
  · exact h.d k
  · exact h.a k

theorem amplio {u v e : ℝ} (h : Real.exp u ∈ Set.Icc bajo alto)
    (hv : |v-u| ≤ e) (ht : |v-u| ≤ 1) :
    |Real.exp u - Real.exp v| ≤ alto*Real.exp 1*e := by
  have h₁ : bajo / Real.exp 1 ≤ Real.exp v := by
    rw [div_le_iff₀ (Real.exp_pos _),← Real.exp_add]
    exact h.1.trans (Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).1]))
  have h₂ : Real.exp v ≤ alto * Real.exp 1 := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h.2 (Real.exp_pos 1).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp ht).2])
  have he : (1:ℝ) ≤ Real.exp 1 := by
    simpa only [Real.exp_zero] using Real.exp_le_exp.mpr (show (0:ℝ) ≤ 1 from zero_le_one)
  apply anchoExp (div_pos bajoPos (Real.exp_pos 1)) (mul_pos altoPos (Real.exp_pos 1))
  · exact ⟨(div_le_self bajoPos.le he).trans h.1,h.2.trans (le_mul_of_one_le_right altoPos.le he)⟩
  · exact ⟨h₁,h₂⟩
  · rwa [abs_sub_comm]

theorem tasaNewton : LeyTasaNewton := by
  intro F hf hn k
  obtain ⟨A,hA,hi⟩ := inicialFisico hf hn
  obtain ⟨E,he,N,hN,ht⟩ := itera newtonError bajoPos altoPos hA k
  let B := max E (alto*Real.exp 1*E)
  refine ⟨B,max 128 N,he.trans_le (le_max_left _ _),le_max_left _ _,?_⟩
  intro n h Y hY x hx hg
  have h₁ : 128 ≤ n := le_of_max_le_left h
  have h₂ : N ≤ n := le_of_max_le_right h
  obtain ⟨y,_,hr,hc,hd,ha,hz⟩ := hi n h₁
  obtain ⟨hw,hw',_⟩ := levantaFisico n (by omega)
  have h₀ : Y 0 = levanta y := hY.1.trans (congrArg levanta (logInicio hr hc hd ha))
  have i₀ : ∀ i, |Y 0 i - levanta x i| ≤ A/(n:ℝ)^2 := by
    rw [h₀];exact (hz x hx hg).2.2
  have t := ht h₂ hw hw' (raizTabla hx) (bandaLevanta hx) hY.2 i₀
  refine ⟨fun i => (t i).1.trans (div_le_div_of_nonneg_right (le_max_left _ _) (by positivity)),?_⟩
  intro i j
  have t' := t (.inl (i,j))
  have e := amplio (bandaLevanta hx (.inl (i,j))) t'.1 t'.2
  refine e.trans ?_
  rw [←mul_div_assoc,div_pow,one_pow,←mul_div_assoc,mul_one]
  exact div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)

theorem inversaNewton : LeyInversaNewton := by
  intro F hp hF
  obtain ⟨δ,hd,hle,N,M,hH,hc,hq,hK,hM,aplica⟩ := fisicaInversa.2 hp hF
  refine ⟨δ,hd,hle,N,M,hH,hc,hq,hK,hM,?_⟩
  intro T C
  obtain ⟨a,ha,por,perfil,_⟩ := aplica
  refine ⟨a,ha,perfil,?_⟩
  intro k
  obtain ⟨e,m,he,hm,hm'⟩ := tasaNewton hp hF k
  obtain ⟨n₀,_,h₀⟩ := por e he.le
  refine ⟨e,max m n₀,he,hm.trans (le_max_left _ _),?_⟩
  intro n hn kn Y hY x hx heq
  exact h₀ n (le_of_max_le_right hn) kn x hx heq _ _ (hm' n (le_of_max_le_left hn) Y hY x hx heq).2
    (fun hh => by omega)

end
end ReinasEstabilidad
