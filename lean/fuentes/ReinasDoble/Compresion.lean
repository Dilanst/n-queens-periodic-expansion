import ReinasDoble.EquilibrioHija

/-! Compresión de una inversa al borrar una rama. Los índices que
sobreviven pueden renombrarse mediante cualquier inyección. -/
namespace ReinasDoble.Equilibrio
open Finset Filter Topology ReinasMetas.Exterior ReinasCorrespondencia ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasDiscos
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 1650

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

def filasC (A : Matrix ι κ ℂ) (K : ℝ) := ∀ i, ∑ j, ‖A i j‖ ≤ K

def descartados (e : κ ↪ ι) := (univ.image e)ᶜ

def corta (e : κ ↪ ι) (A : Matrix ι ι ℂ) : Matrix κ κ ℂ := A.submatrix e e

def cruce (e : κ ↪ ι) (A G : Matrix ι ι ℂ) : Matrix κ κ ℂ :=
  fun i j => ∑ k ∈ descartados e, A (e i) k * G k (e j)

omit [DecidableEq κ] in
theorem filasMenos (e : κ ↪ ι) {A : Matrix ι ι ℂ} {J : ℝ}
    (ha : filasC A J) (i : ι) : ∑ k, ‖A i (e k)‖ ≤ J := by
  have h : (∑ k ∈ univ.image e, ‖A i k‖) ≤ ∑ k, ‖A i k‖ :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => norm_nonneg _)
  rw [sum_image e.injective.injOn] at h
  exact h.trans (ha i)

omit [Fintype ι] [Fintype κ] in
theorem cortaUno (e : κ ↪ ι) : corta e 1 = 1 := by
  apply Matrix.ext
  intro i j
  simp [corta,Matrix.one_apply,e.injective.eq_iff]

omit [DecidableEq κ] in
theorem cortaProducto (e : κ ↪ ι) (A G : Matrix ι ι ℂ) :
    corta e (A*G) = corta e A * corta e G + cruce e A G := by
  apply Matrix.ext
  intro i j
  have h := sum_add_sum_compl (univ.image e) (fun k => A (e i) k * G k (e j))
  rw [sum_image e.injective.injOn] at h
  simp only [corta,Matrix.submatrix_apply,Matrix.mul_apply,Matrix.add_apply,cruce,descartados]
  exact h.symm

omit [DecidableEq ι] in
theorem filasProducto {A G : Matrix ι ι ℂ} {K J : ℝ}
    (ha : filasC A K) (hg : filasC G J) (hj : 0 ≤ J) : filasC (A*G) (K*J) := by
  intro i
  simp only [Matrix.mul_apply]
  refine (sum_le_sum fun j _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) hj)
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  simp only [norm_mul,← mul_sum]
  exact mul_le_mul_of_nonneg_left (hg k) (norm_nonneg _)

variable {G : Matrix ι ι ℂ} {H : Matrix κ κ ℂ} {B K J r t : ℝ}

theorem fueraDiagonal (hG : G.det ≠ 0) (ha : filasC G⁻¹ K)
    (hr : 0 ≤ r) (hg : ∀ i j, ‖(1-G) i j‖ ≤ r)
    {i j} (hij : i ≠ j) : ‖G⁻¹ i j‖ ≤ K*r := by
  have e : G⁻¹*(1-G) = G⁻¹-1 := by
    rw [mul_sub,mul_one,Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG)]
  have he : G⁻¹ i j = (G⁻¹ * (1-G)) i j := by
    rw [e,Matrix.sub_apply,Matrix.one_apply,if_neg hij,sub_zero]
  rw [he,Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (ha i) hr))
  rw [sum_mul]
  refine sum_le_sum fun k _ => ?_
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hg k j) (norm_nonneg _)

omit [DecidableEq κ] in
theorem cotaCruce (e : κ ↪ ι) (hc : (descartados e).card ≤ 4)
    (hG : G.det ≠ 0) (ha : filasC G⁻¹ K) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (hg : ∀ i j, ‖(1-G) i j‖ ≤ r)
    (hj : 0 ≤ J) (hf : filasC G J) : filasC (cruce e G⁻¹ G) (4*(K*r*J)) := by
  intro i
  unfold cruce
  refine (sum_le_sum fun j _ => norm_sum_le _ _).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _k ∈ descartados e, K*r*J := by
      refine sum_le_sum fun k hk => ?_
      have hn : e i ≠ k := fun h => (mem_compl.mp hk) (mem_image.mpr ⟨i,mem_univ _,h⟩)
      simp only [norm_mul,← mul_sum]
      exact mul_le_mul (fueraDiagonal hG ha hr hg hn) (filasMenos e hf k)
        (sum_nonneg fun _ _ => norm_nonneg _) (by positivity)
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

theorem compresion (e : κ ↪ ι) (hc : (descartados e).card ≤ 4)
    (hG : G.det ≠ 0) (ha : filasC G⁻¹ K) (hK : 0 ≤ K)
    (hr : 0 ≤ r) (hg : ∀ i j, ‖(1-G) i j‖ ≤ r)
    (hj : 0 ≤ J) (hf : filasC G J) (ht : 0 ≤ t)
    (hd : filasC (corta e G - H) t)
    (he : 4*(K*r*J)+K*t ≤ 1/2) :
    H.det ≠ 0 ∧ filasC H⁻¹ (2*K) := by
  have ha' : filasC (corta e G⁻¹) K := fun i => filasMenos e ha (e i)
  refine inversaPorResiduo (N:=corta e G⁻¹) (by positivity : 0 ≤ 2*K) ?_ ?_
  · intro i
    exact (ha' i).trans_eq (by ring)
  have h := cortaProducto e G⁻¹ G
  rw [Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hG),cortaUno] at h
  have hu : 1 - corta e G⁻¹ * H =
      cruce e G⁻¹ G + corta e G⁻¹ * (corta e G - H) := by
    rw [h,mul_sub]
    abel
  intro i
  rw [hu]
  simp only [Matrix.add_apply]
  refine (sum_le_sum fun j _ => norm_add_le _ _).trans ?_
  rw [sum_add_distrib]
  exact (add_le_add (cotaCruce e hc hG ha hK hr hg hj hf i)
    (filasProducto ha' hd ht i)).trans he

def conserva (L d : Finset ℕ) : ↥(L \ d) ↪ ↥L :=
  ⟨fun i => ⟨i.val,(mem_sdiff.mp i.property).1⟩,fun _ _ h => Subtype.ext (congrArg (fun j : L => j.val) h)⟩

theorem pocasDescartadas (L d : Finset ℕ) :
    (descartados (conserva L d)).card ≤ d.card := by
  have hs : (descartados (conserva L d)).image Subtype.val ⊆ d := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    by_contra h
    exact (mem_compl.mp hj) (mem_image.mpr ⟨⟨j.val,mem_sdiff.mpr ⟨j.property,h⟩⟩,
      mem_univ _,Subtype.ext rfl⟩)
  simpa only [card_image_of_injective _ Subtype.val_injective] using card_le_card hs

theorem umbralCompresion {s : ℕ} (hs : 1 < s) (hb : 1 ≤ B) (hk : 1 ≤ K)
    (ht : 76800*(2*K)^2*B ≤ s) :
    4*(K*(11*B/s)*21) + K*(161*B/s) ≤ 1/2 := by
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hb' := zero_le_one.trans hb
  have hk' := zero_le_one.trans hk
  rw [show 4*(K*(11*B/s)*21) + K*(161*B/s) = 1085*K*B/s by ring,div_le_iff₀ hs']
  nlinarith only [ht,mul_le_mul_of_nonneg_right (show K ≤ K^2 by nlinarith) hb',
    mul_nonneg hk' hb']

/-- El dato de inversión pasa del padre a la hija, con un único factor dos. -/
theorem comprimeHija {L d : Finset ℕ} {U : Atomos} {n s j : ℕ} {T : Finset ℕ}
    {G : Matrix L L ℂ} {H : Matrix ↥(L \ d) ↥(L \ d) ℂ}
    (hc : U ⊆ catalogo n T) (hd : d ∈ ramaFila U L j)
    (hs : 1 < s) (hb : 1 ≤ B) (hk : 1 ≤ K) (ht : 76800*(2*K)^2*B ≤ s)
    (hG : G.det ≠ 0) (ha : filasC G⁻¹ K)
    (hg : ∀ i j, ‖(1-G) i j‖ ≤ 11*B/s) (hf : filasC G 21)
    (he : filasC (corta (conserva L d) G - H) (161*B/s)) :
    H.det ≠ 0 ∧ filasC H⁻¹ (2*K) := by
  have hb' := zero_le_one.trans hb
  have h₄ := tamanio hc (mem_filter.mp (mem_filter.mp hd).1).1
  exact compresion (conserva L d) ((pocasDescartadas L d).trans h₄)
    hG ha (zero_le_one.trans hk) (by positivity) hg (by norm_num) hf
    (by positivity) he (umbralCompresion hs hb hk ht)

end
end ReinasDoble.Equilibrio
