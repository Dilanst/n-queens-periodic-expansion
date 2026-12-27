import ReinasTasas.PasoDet

/-!
# Inserción del bloque de identidad en la máscara madre

Se reutilizan exactamente las etiquetas supervivientes. Las cuatro
líneas eliminadas sólo reciben el bloque identidad. El control de
la matriz se obtiene por la suma absoluta de las variaciones de masas
sobre los átomos de la máscara madre.
-/

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {n t m J : ℕ}

variable {L T : Finset ℕ}

theorem equivalenciaPaso (h : T ⊆ L) :
    ∃ e : (Fin T.card ⊕ Fin (L \ T).card) ≃ Fin L.card,
      (∀ i, enumera L (e (.inl i)) = enumera T i) ∧
      (∀ j, enumera L (e (.inr j)) ∉ T) := by
  obtain ⟨f,hf,ef⟩ := subenum h
  obtain ⟨g,hg,eg⟩ := subenum (show L \ T ⊆ L from sdiff_subset)
  have hd (i j) : f i ≠ g j := by
    intro eq
    have he := ef i
    rw [eq,eg] at he
    exact (mem_sdiff.mp (enum_mem (L \ T) j)).2 (he.symm ▸ enum_mem T i)
  have hi : Function.Injective (Sum.elim f g) := by
    rintro (i|j) (i'|j') he
    · exact congrArg Sum.inl (hf he)
    · exact (hd i j' he).elim
    · exact (hd i' j he.symm).elim
    · exact congrArg Sum.inr (hg he)
  have hc : Fintype.card (Fin T.card ⊕ Fin (L \ T).card) = Fintype.card (Fin L.card) := by
    simp only [Fintype.card_sum,Fintype.card_fin,card_sdiff h]
    exact Nat.add_sub_of_le (card_le_card h)
  have hb := (Fintype.bijective_iff_injective_and_card (Sum.elim f g)).mpr ⟨hi,hc⟩
  exact ⟨Equiv.ofBijective _ hb,ef,fun j => by
    change enumera L (g j) ∉ T
    rw [eg]
    exact (mem_sdiff.mp (enum_mem _ _)).2⟩

def gramPaso (n : ℕ) (L T : Finset ℕ) (u v : ℕ) : ℝ :=
  ∑ S ∈ atomos n L, if u ∈ S ∧ v ∈ S then masaPoisson n T S else 0

theorem gramPasoIgual (n : ℕ) (h : T ⊆ L) (u v : ℕ) :
    gramPaso n L T u v = gramPaso n T T u v := by
  symm
  unfold gramPaso
  refine sum_subset (conservaSub h) ?_
  intro S _ hS
  simp [masaPoisson,pesoAtomos,hS]

theorem gramPasoCero (n : ℕ) {u v : ℕ} (h : u ∉ T ∨ v ∉ T) :
    gramPaso n L T u v = 0 := by
  unfold gramPaso
  apply sum_eq_zero
  intro S _
  by_cases hs : S ∈ atomos n T
  · have hd := (memAtomo.mp hs).1
    exact if_neg (fun hp => h.elim (fun hu => hu (hd hp.1)) (fun hv => hv (hd hp.2)))
  · simp [masaPoisson,pesoAtomos,hs]

theorem wPasoExp (n : ℕ) (L : Finset ℕ) (i j : Fin L.card) :
    wPaso n L i j = gramPaso n L L (enumera L i) (enumera L j) +
      polar n L i * polar n L j / (∑ k, polar n L k ^ 2) := by
  rw [wPaso,Matrix.of_apply,corregida,gramPaso,← sum_filter,fp_sumaFiltro]
  simp only [ReinasMascara.cruce,reduce_mem,masaPoisson,fp_pesoEnumera]

theorem gramPasoLuno {ι : Type} [Fintype ι] (u : ι → ℕ) (hu : Function.Injective u)
    (n : ℕ) (L T : Finset ℕ) :
    (∑ i, ∑ j, |gramPaso n L L (u i) (u j) - gramPaso n L T (u i) (u j)|) ≤
    16 * ∑ S ∈ atomos n L, |masaPoisson n L S - masaPoisson n T S| := by
  let d := fun S => |masaPoisson n L S - masaPoisson n T S|
  let a := fun (i : ι) (S : Finset ℕ) => if u i ∈ S then (1:ℝ) else 0
  have hc (S) (hs : S ∈ atomos n L) : (∑ i, a i S) ≤ 4 := by
    have hx : (univ.filter (fun i => u i ∈ S)).card ≤ S.card := by
      rw [← card_image_of_injective _ hu]
      exact card_le_card (image_subset_iff.mpr (fun i hi => (mem_filter.mp hi).2))
    have h4 : S.card ≤ 4 := by
      rcases (memAtomo.mp hs).2 with ⟨i,j,rfl⟩|⟨j,_,_,rfl⟩
      · exact (cardCuatro i j).le
      · simp
    unfold a
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast hx.trans h4
  have hi (i j : ι) :
      |gramPaso n L L (u i) (u j) - gramPaso n L T (u i) (u j)| ≤
        ∑ S ∈ atomos n L, a i S * a j S * d S := by
    rw [gramPaso,gramPaso,← sum_sub_distrib]
    apply (abs_sum_le_sum_abs _ _).trans_eq
    apply sum_congr rfl
    intro S _
    by_cases h : u i ∈ S <;> by_cases g : u j ∈ S <;> simp [h,g,a,d]
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => hi i j))).trans
  simp_rw [show ∀ i, (∑ j, ∑ S ∈ atomos n L, a i S * a j S * d S) =
    ∑ S ∈ atomos n L, ∑ j, a i S * a j S * d S from fun i => sum_comm]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro S hs
  simp only [← sum_mul,← mul_sum]
  have hp : 0 ≤ ∑ i, a i S := sum_nonneg (fun _ _ => by unfold a; split <;> norm_num)
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul (hc S hs) (hc S hs) hp (by norm_num)).trans (by norm_num)) (abs_nonneg _)

/-- Al desaparecer una fila y una columna el cambio de la
proyección polar se controla en suma absoluta por seis. -/
theorem polarPasoLuno {ι : Type} [Fintype ι] (u v : ι → ℝ) (D d : ℝ)
    (hd : 0 < d) (hD : D = d+2)
    (hu : ∑ i, |u i| = D) (hv : ∑ i, |v i| = d)
    (hs : ∀ i, v i = 0 ∨ v i = u i) :
    (∑ i, ∑ j, |u i * u j / D - v i * v j / d|) ≤ 6 := by
  have hD' : 0 < D := by linarith only [hd,hD]
  have hre : ∀ i j, |u i * u j / D - v i * v j / d| =
      |u i| * |u j|/D + |v i| * |v j|/d - 2*(|v i| * |v j|/D) := by
    intro i j
    rcases hs i with hi|hi
    · simp [hi,abs_div,abs_mul,abs_of_pos hD']
    rcases hs j with hj|hj
    · simp [hj,abs_div,abs_mul,abs_of_pos hD']
    rw [hi,hj,show u i * u j / D - u i * u j / d = u i * u j * (1/D-1/d) by ring,
      abs_mul,abs_mul,abs_of_nonpos (sub_nonpos.mpr (one_div_le_one_div_of_le hd
        (by linarith only [hD] : d ≤ D)))]
    ring
  simp only [hre,sum_sub_distrib,sum_add_distrib,← sum_div,← mul_sum,← sum_mul,hu,hv]
  rw [hD]
  field_simp
  rw [div_le_iff₀ (by positivity : 0 < d+2)]
  linarith only

theorem matrizPasoLuno {C D d : ℝ} (h : T ⊆ L) (h4 : (L \ T).card ≤ 4)
    (hd : 0 < d) (hD : D = d+2)
    (hu : ∑ i, |polar n L i| = D) (hv : ∑ i, |polar n T i| = d)
    (hu' : ∑ i, polar n L i ^ 2 = D) (hv' : ∑ i, polar n T i ^ 2 = d)
    (hc : (∑ S ∈ atomos n L, |masaPoisson n L S - masaPoisson n T S|) ≤ C) :
    ∃ e : (Fin T.card ⊕ Fin (L \ T).card) ≃ Fin L.card,
    (∑ i, ∑ j, |((wPaso n L).submatrix e e - repuestaPaso (wPaso n T) (Fin (L \ T).card)) i j|) ≤ 16*C+20 := by
  obtain ⟨e,he,hf⟩ := equivalenciaPaso h
  let u := enumera L ∘ e
  let x := polar n L ∘ e
  let y := Sum.elim (polar n T) (fun _ : Fin (L \ T).card => (0:ℝ))
  let R := repuestaPaso (0 : Matrix (Fin T.card) (Fin T.card) ℝ) (Fin (L \ T).card)
  have hx : (∑ i, |x i|) = D := (e.sum_comp (fun i => |polar n L i|)).trans hu
  have hy : (∑ i, |y i|) = d := by simp [Fintype.sum_sum_type,y,hv]
  have hp := polarPasoLuno x y D d hd hD hx hy (by
    rintro (i|i)
    · right; simp [x,y,polar,he]
    · left; rfl)
  have hr : (∑ i, ∑ j, |R i j|) ≤ 4 := by
    have hi (i : Fin (L \ T).card) :
        (∑ j, |(1 : Matrix (Fin (L \ T).card) (Fin (L \ T).card) ℝ) i j|) = 1 := by
      rw [sum_eq_single_of_mem i (mem_univ _)]
      · simp
      · intro j _ hj
        simp [Matrix.one_apply,hj.symm]
    simp [R,repuestaPaso,Fintype.sum_sum_type,hi]
    exact_mod_cast h4
  have hdg := gramPasoLuno u ((enum_iny L).comp e.injective) n L T
  have ht (i j) : repuestaPaso (wPaso n T) (Fin (L \ T).card) i j =
      gramPaso n L T (u i) (u j) + y i * y j / d + R i j := by
    cases i with
    | inl i =>
      cases j with
      | inl j =>
        simp only [repuestaPaso,Matrix.fromBlocks_apply₁₁,u,Function.comp_apply,he,
          wPasoExp,hv',gramPasoIgual n h,y,Sum.elim_inl,R,Matrix.zero_apply,add_zero]
      | inr j =>
        have hz := gramPasoCero (L := L) (T := T) (u := u (.inl i)) (v := u (.inr j))
          n (Or.inr (hf j))
        simp [hz,y,R,repuestaPaso]
    | inr i =>
      have hz := gramPasoCero (L := L) (T := T) (u := u (.inr i)) (v := u j)
        n (Or.inl (hf i))
      cases j <;> simp [hz,y,R,repuestaPaso]
  refine ⟨e,?_⟩
  have aux (i j) :
      |((wPaso n L).submatrix e e - repuestaPaso (wPaso n T) (Fin (L \ T).card)) i j| ≤
      |gramPaso n L L (u i) (u j) - gramPaso n L T (u i) (u j)| +
      |x i * x j / D - y i * y j / d| + |R i j| := by
    rw [Matrix.sub_apply,Matrix.submatrix_apply,ht,wPasoExp,hu']
    change |gramPaso n L L (u i) (u j) + x i*x j/D -
      (gramPaso n L T (u i) (u j) + y i*y j/d + R i j)| ≤ _
    rw [← sub_sub,add_sub_add_comm]
    exact (abs_sub _ _).trans (add_le_add (abs_add _ _) le_rfl)
  apply (sum_le_sum (fun i _ => sum_le_sum (fun j _ => aux i j))).trans
  simp only [sum_add_distrib]
  exact (add_le_add (add_le_add (hdg.trans (mul_le_mul_of_nonneg_left hc (by norm_num)))
    hp) hr).trans (by linarith)

theorem detMascaraPaso {π : OrdenFila n} {z : Posicion n} {k : Fin n} {K C : ℝ}
    (hp : 0 < n) (ht : t < n) (ht' : t+1 < n) (hz : ParcialLegal π t z)
    (hk : k ∈ columnas π t ht z) (hK : 0 ≤ K)
    (h₀ : RegularPaso n (vivas π t z) K)
    (h₁ : RegularPaso n (vivas π (t+1) (coloca π t ht z k)) K)
    (hC : (∑ S ∈ atomos n (vivas π t z), |masaPoisson n (vivas π t z) S -
      masaPoisson n (vivas π (t+1) (coloca π t ht z k)) S|) ≤ C) :
    |Real.log (detPoisson n (vivas π (t+1) (coloca π t ht z k)) / 2) -
      Real.log (detPoisson n (vivas π t z) / 2)| ≤ K*(16*C + 20)/(n:ℝ) := by
  let L := vivas π t z
  let T := vivas π (t+1) (coloca π t ht z k)
  have hy := memPleno.mp (mem_filter.mp (colocaHijo ht hz hk)).1
  have hT : T = L \ cuatro (π ⟨t,ht⟩) k := by
    unfold L T vivas
    rw [ReinasTrayecto.inserta]
    ext; simp only [mem_sdiff]; tauto
  have hs : T ⊆ L := by rw [hT]; exact sdiff_subset
  have h4 : (L \ T).card ≤ 4 := by
    rw [hT,← cardCuatro (π ⟨t,ht⟩) k]
    apply card_le_card
    intro j hj
    by_contra he
    exact (mem_sdiff.mp hj).2 (mem_sdiff.mpr ⟨(mem_sdiff.mp hj).1,he⟩)
  have hd : 0 < 2*((n-(t+1):ℕ):ℝ) := by
    have hh : 0 < ((n-(t+1):ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt ht'
    positivity
  have hD : 2*((n-t:ℕ):ℝ) = 2*((n-(t+1):ℕ):ℝ)+2 := by
    exact_mod_cast (show 2*(n-t) = 2*(n-(t+1))+2 by omega)
  obtain ⟨e,he⟩ := matrizPasoLuno hs h4 hd hD (fq_polarAbs ht.le hz)
    (fq_polarAbs ht'.le hy) (fq_polarCuad ht.le hz) (fq_polarCuad ht'.le hy) hC
  have hK' : 0 ≤ K/(n:ℝ) := by positivity
  have hu := logCambioTamano hK' h₁.1 h₀.1
    (by simpa using h₁.2.1) (by simpa using h₀.2.1) h₁.2.2 h₀.2.2 e
  change |Real.log ((wPaso n T).det / 2) - Real.log ((wPaso n L).det / 2)| ≤ _
  rw [Real.log_div h₁.1.det_pos.ne' (by norm_num),Real.log_div h₀.1.det_pos.ne'
    (by norm_num),sub_sub_sub_cancel_right,abs_sub_comm]
  exact (hu.trans (mul_le_mul_of_nonneg_left he hK')).trans_eq (by ring)

end
end ReinasTasas

