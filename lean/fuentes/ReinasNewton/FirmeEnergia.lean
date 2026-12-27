import ReinasNewton.FirmeMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1600000
variable {n : ℕ} {w b u : Indice n → ℝ} {L U R : ℝ}

theorem existeFirme : LeyExisteFirme := by
  intro n w b hn hw
  let V := espacioNewton n
  have h := gramBiyectiva V (fun i => masas n i * w i)
    (fun i => mul_pos (zero_lt_one.trans_le ((levantaFisico n hn).1 i)) (hw i))
  obtain ⟨x,hx⟩ := h.2 (covector V (fun i => masas n i * b i))
  refine ⟨x.val,⟨x.property,fun t ht => LinearMap.congr_fun hx ⟨t,ht⟩⟩,?_⟩
  intro y hy
  have e : gram V (fun i => masas n i * w i) ⟨y,hy.1⟩ =
      covector V (fun i => masas n i * b i) := LinearMap.ext fun t => hy.2 _ t.property
  exact congrArg Subtype.val (h.1 (e.trans hx.symm))

/-- Se centra solo la primera familia, desplazando la segunda en sentido
contrario. Así el término cruzado de los dos ejes es cero. -/
theorem centraFirme (hn : 0 < n) (hu : u ∈ espacioNewton n) :
    ∃ t : Tabla n, levanta t = u ∧ (∑ i, t.r i) = 0 := by
  obtain ⟨x,rfl⟩ := (memEspacioNewton _).mp hu
  let c := (∑ i, x.r i)/(n:ℝ)
  refine ⟨⟨fun i => x.r i-c,fun j => x.c j+c,x.d,x.a⟩,?_,?_⟩
  · funext i
    rcases i with ij|k|k
    · simp only [levanta, Sum.elim_inl,z]
      ring
    · rfl
    · rfl
  · have hp : (0:ℝ) < n := by exact_mod_cast hn
    simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,c,
      mul_div_cancel₀ _ hp.ne',sub_self]

theorem normaCentrada (t : Tabla n) (h : (∑ i, t.r i) = 0) :
    (norma t)^2 ≤ 20 * carga t := by
  have hc : (n:ℝ)*(∑ i, (t.r i)^2) + (n:ℝ)*(∑ j, (t.c j)^2) ≤ 3*carga t := by
    calc
      _ = ∑ i, ∑ j, (t.r i + t.c j)^2 := by
        simp only [add_sq, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← mul_sum, ← sum_mul,h]
        ring
      _ ≤ ∑ i, ∑ j, 3*((z t i j)^2 + (t.d (idD i j))^2 + (t.a (idA i j))^2) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ =>
          energiaTres (t.r i + t.c j) (t.d (idD i j)) (t.a (idA i j))
      _ ≤ _ := by
        simp only [← mul_sum,sum_add_distrib]
        exact mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl (energiaOblicua idD (.inl rfl) t.d))
            (energiaOblicua idA (.inr rfl) t.a)) (by norm_num)
  have hd := energiaFamilia t.d
  have ha := energiaFamilia t.a
  push_cast at hd ha
  have hz : 0 ≤ ∑ i, ∑ j, (z t i j)^2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold norma
  refine (energiaCuatro _ _ _ _).trans ?_
  unfold carga at hc ⊢
  linarith only [energiaFamilia t.r,energiaFamilia t.c,hd,ha,hc,hz]

theorem energiaFirme (hn : 0 < n) (hl : 0 < L) (hr : 0 ≤ R)
    (hw : ∀ i, w i ∈ Set.Icc L U) (hb : ∀ i, |b i| ≤ R)
    (h : GramFirme w b u) :
    (∑ i, masas n i * (L*u i)^2) ≤ 5*(n:ℝ)^2*R^2 := by
  have uno (i : Indice n) :
      masas n i * (L*u i)^2 ≤ masas n i * R^2 +
      2*L*(masas n i*w i*u i*u i - masas n i*b i*u i) := by
    have hi : 0 ≤ masas n i := zero_le_one.trans ((levantaFisico n hn).1 i)
    have h₁ := mul_le_mul_of_nonneg_left
      ((sq_le_sq₀ (abs_nonneg _) hr).mpr (hb i)) hi
    rw [sq_abs] at h₁
    have h₂ := mul_nonneg hi (sq_nonneg (L*u i-b i))
    have h₃ := mul_nonneg (mul_nonneg hi hl.le)
      (mul_nonneg (sub_nonneg.mpr (hw i).1) (sq_nonneg (u i)))
    linarith only [h₁,h₂,h₃]
  have e := sum_le_sum (s:=univ) fun i _ => uno i
  rw [sum_add_distrib,←sum_mul,masaNewton,←mul_sum,sum_sub_distrib,h.2 u h.1,
    sub_self,mul_zero,add_zero] at e
  exact e

theorem sumaFirme (hn : 0 < n) (hl : 0 < L) (hr : 0 ≤ R)
    (hw : ∀ i, w i ∈ Set.Icc L U) (hb : ∀ i, |b i| ≤ R)
    {t : Tabla n} (h : GramFirme w b (levanta t)) (hc : (∑ i, t.r i) = 0) :
    norma t ≤ 1000*(n:ℝ)*((R+R)/L) := by
  have e := energiaFirme hn hl hr hw hb h
  have eq : (∑ i, masas n i * (L*levanta t i)^2) = L^2 * carga t := by
    simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,masas,levanta,
      Sum.elim_inl,Sum.elim_inr,one_mul,mul_pow,← mul_sum,carga]
    ring
  rw [eq] at e
  have hn₀ : 0 ≤ norma t := by unfold norma; positivity
  have ht : L * norma t ≤ 10 * (n:ℝ) * R := by
    apply (sq_le_sq₀ (mul_nonneg hl.le hn₀) (by positivity)).mp
    linarith only [e,mul_le_mul_of_nonneg_left (normaCentrada t hc) (sq_nonneg L)]
  rw [←mul_div_assoc,le_div_iff₀ hl]
  linarith only [ht,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) hr]

end
end ReinasNewton
