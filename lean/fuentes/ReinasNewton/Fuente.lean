import ReinasNewton.FuenteMeta
import ReinasNewton.Firme

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
set_option maxHeartbeats 1500000
variable {n : ℕ}

theorem totalEjesFuente (w : Indice n → ℝ) :
    (∑ j, kappa w j) = ∑ i, rho w i := by
  simp only [kappa,rho,sum_sub_distrib,← sum_div]
  rw [sum_comm (f:=fun j i => w (.inl (i,j)))]

theorem corrigeFila (hn : 0 < n) (w : Indice n → ℝ) (i : Fin n) :
    (∑ j, (w (.inl (i,j)) + fuenteCelda w (i,j))) = (n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [fuenteCelda,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,totalEjesFuente,mediaRho,mul_div_cancel₀ _ hp.ne']
  rw [rho,mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

theorem corrigeColumna (hn : 0 < n) (w : Indice n → ℝ) (j : Fin n) :
    (∑ i, (w (.inl (i,j)) + fuenteCelda w (i,j))) = (n:ℝ) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  simp only [fuenteCelda,sum_add_distrib,sum_sub_distrib,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,mediaRho,mul_div_cancel₀ _ hp.ne']
  rw [kappa,mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

theorem corrigeOblicua (hn : 0 < n) (w : Indice n → ℝ) (F : Eti n)
    (k : Fin (2*n)) (v : ℝ) :
    (∑ z ∈ sitio F k, (w (.inl z) + fuenteCelda w z)) +
    (n:ℝ) * (v + fuenteOblicua w F k v) = n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [fuenteOblicua,mul_add,mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

theorem agrupaFuente (g : Fin n × Fin n → ℝ) (F : Eti n) (v : Fin (2*n) → ℝ) :
    (∑ i, ∑ j, g (i,j) * v (F i j)) = ∑ k, (∑ z ∈ sitio F k, g z) * v k := by
  simpa only [ReinasEnergia.oblicua,ReinasOperador.mediaCelda,ReinasOperador.mediaLinea,
    one_mul,sitio,sum_filter,Fintype.sum_prod_type] using
    (ReinasEnergia.oblicuaCeldas 1 (fun i j => g (i,j)) F v).symm

/-- La prueba contra un elemento del subespacio sólo usa las cuatro
familias de sumas con la masa de las vacantes. -/
theorem pruebaFuente (hn : 0 < n) (w : Indice n → ℝ) (t : Indice n → ℝ)
    (ht : t ∈ espacioNewton n) :
    (∑ i, masas n i * (w i + fuente w i) * t i) = ∑ i, blancoNewton n i * t i := by
  obtain ⟨x,rfl⟩ := (memEspacioNewton t).mp ht
  rw [pruebaBlancoNewton]
  let g := fun z : Fin n × Fin n => w (.inl z) + fuenteCelda w z
  have hr : (∑ i, ∑ j, g (i,j) * x.r i) = ∑ i, (n:ℝ) * x.r i := by
    simp only [← sum_mul,g,corrigeFila hn]
  have hc : (∑ i, ∑ j, g (i,j) * x.c j) = ∑ j, (n:ℝ) * x.c j := by
    rw [sum_comm]
    simp only [← sum_mul,g,corrigeColumna hn]
  have ho (F : Eti n) (v f : Fin (2*n) → ℝ) :
      (∑ k, (∑ z ∈ sitio F k, g z) * f k) +
      (∑ k, (n:ℝ) * (v k + fuenteOblicua w F k (v k)) * f k) =
      ∑ k, (n:ℝ)*f k := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [← add_mul]
    exact congrArg (· * f k) (corrigeOblicua hn w F k (v k))
  have hd := ho idD (fun k => w (.inr (.inl k))) x.d
  have ha := ho idA (fun k => w (.inr (.inr k))) x.a
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,masas,levanta,fuente,
    Sum.elim_inl,Sum.elim_inr,one_mul]
  change (∑ i, ∑ j, g (i,j) * z x i j) +
    ((∑ k, (n:ℝ)*(w (.inr (.inl k)) + fuenteOblicua w idD k (w (.inr (.inl k)))) * x.d k) +
     ∑ k, (n:ℝ)*(w (.inr (.inr k)) + fuenteOblicua w idA k (w (.inr (.inr k)))) * x.a k) =
      blanco x
  simp only [z,mul_add (g _),sum_add_distrib,blanco]
  rw [hr,hc,agrupaFuente,agrupaFuente]
  linarith only [hd,ha]

theorem fuenteGram : LeyFuenteGram := by
  intro n y s hn hy
  let w := fun i => Real.exp (y i)
  have he (t : Indice n → ℝ) (ht : t ∈ espacioNewton n) :
      (∑ i, masas n i * (w i + w i * (s i - y i)) * t i) =
          (∑ i, blancoNewton n i * t i) ↔
      (∑ i, masas n i * w i * (s-y) i * t i) =
          ∑ i, masas n i * fuente w i * t i := by
    rw [← pruebaFuente hn w t ht]
    simp only [Pi.sub_apply,mul_add,add_mul,← mul_assoc,sum_add_distrib,add_right_inj]
  constructor
  · intro h
    exact ⟨(espacioNewton n).sub_mem h.1 hy,fun t ht => (he t ht).mp (h.2 t ht)⟩
  · intro h
    have hs := (espacioNewton n).add_mem h.1 hy
    rw [sub_add_cancel] at hs
    exact ⟨hs,fun t ht => (he t ht).mpr (h.2 t ht)⟩

theorem fuentePaso : LeyFuentePaso := by
  intro n F Y hn hy k
  have h : Y k ∈ espacioNewton n := (memEspacioNewton _).mpr (lineas hy k).1
  exact (fuenteGram hn h).mp (hy.2 k)

theorem fuenteInicial : LeyFuenteInicial := by
  intro n F Y hn hy
  exact fuentePaso hn hy 0

theorem cotaMediaFuente {α : Type} (s : Finset α) (f : α → ℝ) {ε : ℝ}
    (hn : 0 < n) (hs : s.card ≤ n) (he : 0 ≤ ε) (hf : ∀ i, |f i| ≤ ε) :
    |(∑ i ∈ s, f i) / (n:ℝ)| ≤ ε := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  rw [abs_div,abs_of_pos hp,div_le_iff₀ hp,mul_comm ε]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun i _ => hf i)).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs) he

theorem fuenteTabla : LeyFuenteTabla := by
  intro n y ε hn he hy
  let w := fun i => Real.exp (levanta y i)
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have control (s v : ℝ) (h : |s + (n:ℝ)*v - n| ≤ (n:ℝ)*ε) :
      |1 - v - s / n| ≤ ε := by
    rw [show 1 - v - s / n = ((n:ℝ) - (s + n*v)) / n by field_simp; ring,
      abs_div,abs_of_pos hp,div_le_iff₀ hp,abs_sub_comm,mul_comm ε]
    exact h
  have axial (s : ℝ) (h : |s - n| ≤ (n:ℝ)*ε) : |1 - s / n| ≤ ε := by
    simpa only [sub_zero] using control s 0 (by simpa only [mul_zero,add_zero] using h)
  have hr (i) : |rho w i| ≤ ε := axial _ (hy.r i)
  have hc (j) : |kappa w j| ≤ ε := axial _ (hy.c j)
  have hm : |mediaRho w| ≤ ε :=
    cotaMediaFuente univ (rho w) hn (by simp) he hr
  have celda (z : Fin n × Fin n) : |fuenteCelda w z| ≤ 3*ε := by
    refine (abs_sub _ _).trans ((add_le_add
      ((abs_add_le _ _).trans (add_le_add (hr z.1) (hc z.2))) hm).trans ?_)
    exact le_of_eq (by ring)
  have ob (F : Eti n) (hF : F = idD ∨ F = idA) (k : Fin (2*n)) (v : ℝ)
      (h : |ReinasEquilibrio.fibra y F k + (n:ℝ)*v - n| ≤ (n:ℝ)*ε) :
      |fuenteOblicua w F k v| ≤ 4*ε := by
    have hf : (∑ z ∈ sitio F k, w (.inl z)) = ReinasEquilibrio.fibra y F k :=
      (fibraSitio y F k).symm
    have hcorr := cotaMediaFuente (sitio F k) (fuenteCelda w) hn
      ((cardSitio F hF k).trans (Nat.sub_le _ _)) (by positivity) celda
    rw [fuenteOblicua,sum_add_distrib,hf,add_div,← sub_sub]
    refine (abs_sub _ _).trans ((add_le_add (control _ _ h) hcorr).trans ?_)
    exact le_of_eq (by ring)
  rintro (ij | (k|k))
  · exact (celda ij).trans (by linarith only [he])
  · exact ob idD (.inl rfl) k _ (hy.d k)
  · exact ob idA (.inr rfl) k _ (hy.a k)

theorem fuenteFisica : LeyFuenteFisica := by
  intro F hf hn
  obtain ⟨L,U,A,hl,hu,ha,hm⟩ := muestreo hf hn
  refine ⟨L,U,4*A,hl,hu,by positivity,?_⟩
  intro n hp Y hy w
  have gram : GramFirme w (fuente w) (Y 1 - Y 0) := fuenteInicial hp hy
  obtain ⟨y,_,hb,he,hr,hc,hd,ha',_⟩ := hm n hp
  have h0 := hy.1.trans (congrArg levanta (logInicio hr hc hd ha'))
  have hw : ∀ i, w i ∈ Set.Icc L U := by
    unfold w
    rw [h0]
    rintro (⟨i,j⟩ | (k|k))
    · exact hb.celda i j
    · exact hb.d k
    · exact hb.a k
  have hfu : ∀ i, |fuente w i| ≤ 4*A/(n:ℝ)^2 := by
    unfold w
    rw [h0,mul_div_assoc]
    exact fuenteTabla hp (by positivity) he
  refine ⟨gram,fun i => ⟨hw i,hfu i,?_⟩⟩
  rw [mul_div_assoc]
  exact firme hp hl hu (by positivity) hw hfu gram i

end
end ReinasNewton
