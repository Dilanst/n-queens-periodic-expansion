import ReinasEstabilidad.ComparacionMeta
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

variable {x y : Tabla n} {L U ε η : ℝ}

theorem pendienteExp {s t : ℝ}
    (hs : Real.exp s ∈ Set.Icc L U) (ht : Real.exp t ∈ Set.Icc L U) :
    ∃ a, L ≤ a ∧ a ≤ U ∧ Real.exp s - Real.exp t = a * (s-t) := by
  have paso {v w : ℝ} (hv : Real.exp v ∈ Set.Icc L U)
      (hw : Real.exp w ∈ Set.Icc L U) (lt : w < v) :
      ∃ a, L ≤ a ∧ a ≤ U ∧ Real.exp v - Real.exp w = a * (v-w) := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (v-w)) (Real.exp_pos w).le
    have h₂ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (w-v)) (Real.exp_pos v).le
    rw [← Real.exp_add, sub_add_cancel] at h₁ h₂
    have h := sub_pos.mpr lt
    refine ⟨(Real.exp v - Real.exp w)/(v-w), hw.1.trans ?_, le_trans ?_ hv.2,
      (div_mul_cancel₀ _ h.ne').symm⟩
    · rw [le_div_iff₀ h]; linarith only [h₁]
    · rw [div_le_iff₀ h]; linarith only [h₂]
  rcases lt_trichotomy s t with a|h|b
  · obtain ⟨c,hc,kc,eq⟩ := paso ht hs a
    exact ⟨c,hc,kc,by linarith only [eq]⟩
  · exact ⟨Real.exp s,hs.1,hs.2,by rw [h];ring⟩
  · exact paso hs ht b

theorem zDif (x y : Tabla n) (i j : Fin n) :
    z x i j - z y i j = z (dif x y) i j := by
  simp only [z,dif]
  ring

def trabajo (x t : Tabla n) :=
    (∑ i, ∑ j, p x i j * z t i j) +
    (n:ℝ)*(∑ k, Real.exp (x.d k) * t.d k) +
    (n:ℝ)*(∑ k, Real.exp (x.a k) * t.a k)

def blanco (t : Tabla n) :=
    (∑ i, (n:ℝ)*t.r i) + (∑ j, (n:ℝ)*t.c j) +
      (∑ k, (n:ℝ)*t.d k) + ∑ k, (n:ℝ)*t.a k

theorem porFamilia {m : ℕ} (v w : Fin m → ℝ)
    (h : ∀ i, |w i - (n:ℝ)| ≤ (n:ℝ)*ε) :
    |(∑ i, w i * v i) - ∑ i, (n:ℝ)*v i| ≤ (n:ℝ)*ε*(∑ i, |v i|) := by
  rw [← sum_sub_distrib, mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [← sub_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right (h i) (abs_nonneg _)

theorem trabajoError (hx : ErrorTabla x ε) (t : Tabla n) :
    |trabajo x t - blanco t| ≤ (n:ℝ)*ε*norma t := by
  have r := porFamilia t.r _ hx.r
  have c := porFamilia t.c _ hx.c
  have d := porFamilia t.d _ hx.d
  have a := porFamilia t.a _ hx.a
  have e : (∑ i, ∑ j, p x i j * t.c j) = ∑ j, (∑ i, p x i j) * t.c j := by
    rw [sum_comm]; simp only [sum_mul]
  have er : (∑ i, ∑ j, p x i j * t.r i) = ∑ i, (∑ j, p x i j) * t.r i := by
    simp only [sum_mul]
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at d a
  rw [trabajo,blanco,norma]
  simp only [z,mul_add,sum_add_distrib]
  rw [er,e,pruebaOblicua,pruebaOblicua]
  simp only [← mul_sum] at r c ⊢
  rw [abs_le] at r c d a ⊢
  constructor <;> linarith only [r.1,c.1,d.1,a.1,r.2,c.2,d.2,a.2]

theorem cargaCota (hx : Banda x L U) (hy : Banda y L U) :
    L * carga (dif x y) ≤ trabajo x (dif x y) - trabajo y (dif x y) := by
  have uno {s t : ℝ} (hs : Real.exp s ∈ Set.Icc L U) (ht : Real.exp t ∈ Set.Icc L U) :
      L * (s-t)^2 ≤ Real.exp s*(s-t)-Real.exp t*(s-t) := by
    obtain ⟨a,l,_,e⟩ := pendienteExp hs ht
    rw [← sub_mul,e,mul_assoc,←sq]
    exact mul_le_mul_of_nonneg_right l (sq_nonneg _)
  have hD := sum_le_sum (s:=univ) (fun k _ => uno (hx.d k) (hy.d k))
  have hA := sum_le_sum (s:=univ) (fun k _ => uno (hx.a k) (hy.a k))
  have hZ := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ)
    (fun j _ => uno (hx.celda i j) (hy.celda i j)))
  simp only [zDif,sum_sub_distrib,← mul_sum] at hZ hD hA
  simp only [carga,trabajo,p]
  change L * ((∑ i, ∑ j, (z (dif x y) i j)^2) +
    (n:ℝ)*(∑ k, (x.d k-y.d k)^2) + (n:ℝ)*(∑ k, (x.a k-y.a k)^2)) ≤ _
  have hn := Nat.cast_nonneg (α:=ℝ) n
  simp only [dif] at hZ ⊢
  linarith only [hZ,mul_le_mul_of_nonneg_left hD hn,mul_le_mul_of_nonneg_left hA hn]

theorem balance : LeyBalance := by
  intro n x y L U ε η hl hx hy ex ey
  have h₁ := (abs_le.mp (trabajoError ex (dif x y))).2
  have h₂ := (abs_le.mp (trabajoError ey (dif x y))).1
  rw [← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ hl]
  linarith only [cargaCota hx hy,h₁,h₂]

end
end ReinasEstabilidad
