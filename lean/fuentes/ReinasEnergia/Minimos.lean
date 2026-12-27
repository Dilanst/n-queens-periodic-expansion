import ReinasEnergia.Objetivo
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical


theorem minimoEcuacion {L R : ℤ} {σ : ℝ} {f u v : ℝ → ℝ} {F : Peso}
    (hl : (L:ℝ) ≤ R) (h : ∃ B, Cero (L:ℝ) R B f) (he : Ecuacion L R σ f u v F) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (L:ℝ) R, c ≤ f t := by
  obtain ⟨B,hB⟩ := h
  obtain ⟨g,hg,heq⟩ := ReinasGanancia.extension hl hB
  have lip : LipschitzWith ⟨B,hg.1⟩ g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.dist_eq]
    exact hg.2.2 y x
  obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hl) lip.continuous.continuousOn
  obtain ⟨I,_,hI,fx⟩ := he x hx
  refine ⟨g x,?_,?_⟩
  · rw [heq x hx,fx]
    exact inv_pos.mpr hI
  · intro y hy
    rw [← heq y hy]
    exact hmin hy

theorem bandasPos {P : Perfil} (hp : Fisico P) :
    (∃ r : ℝ, 0 < r ∧ ∀ t ∈ Icc (0:ℝ) 1, r ≤ P.fila t) ∧
    (∃ c : ℝ, 0 < c ∧ ∀ t ∈ Icc (0:ℝ) 1, c ≤ P.columna t) ∧
    (∃ d : ℝ, 0 < d ∧ ∀ t ∈ Icc (-1:ℝ) 1, d ≤ P.resta t) ∧
    (∃ a : ℝ, 0 < a ∧ ∀ t ∈ Icc (0:ℝ) 2, a ≤ P.suma t) := by
  refine ⟨?_,?_,?_,?_⟩
  · simpa using minimoEcuacion (by norm_num) (by simpa using hp.r) hp.fila
  · simpa using minimoEcuacion (by norm_num) (by simpa using hp.c) hp.columna
  · simpa using minimoEcuacion (by norm_num) (by simpa using hp.d) hp.resta
  · simpa using minimoEcuacion (by norm_num) (by simpa using hp.s) hp.suma

theorem medioIcc {n : ℕ} (hn : 0 < n) (i : Fin n) : medio i ∈ Icc (0:ℝ) 1 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h : (i.val:ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  unfold medio
  exact ⟨by positivity, (div_le_one hn').mpr (by linarith)⟩

theorem minimos : LeyMinimos := by
  intro P hp
  obtain ⟨⟨r,hr,er⟩,⟨c,hc,ec⟩,⟨d,hd,ed⟩,⟨a,ha,ea⟩⟩ := bandasPos hp
  refine ⟨(r*c)*(d*a),min d a,by positivity,lt_min hd ha,?_⟩
  intro n hn
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ran (k : Fin (2*n)) : (k.val:ℝ)/n ∈ Icc (0:ℝ) 2 := by
    exact ⟨by positivity, (div_le_iff₀ hn').mpr (by exact_mod_cast le_of_lt k.isLt)⟩
  refine ⟨?_,?_,?_⟩
  · intro i j
    have hi := medioIcc hn i
    have hj := medioIcc hn j
    have fr := er _ hi
    have fc := ec _ hj
    have fd := ed (medio i - medio j) ⟨by linarith [hi.1,hj.2],by linarith [hi.2,hj.1]⟩
    have fa := ea (medio i + medio j) ⟨by linarith [hi.1,hj.1],by linarith [hi.2,hj.2]⟩
    exact mul_le_mul (mul_le_mul fr fc hc.le (hr.le.trans fr))
      (mul_le_mul fd fa ha.le (hd.le.trans fd)) (by positivity)
      (mul_nonneg (hr.le.trans fr) (hc.le.trans fc))
  · intro k
    exact (min_le_left _ _).trans (ed _ ⟨by linarith [(ran k).1],by linarith [(ran k).2]⟩)
  · intro k
    exact (min_le_right _ _).trans (ea _ (ran k))

end
end ReinasEnergia
