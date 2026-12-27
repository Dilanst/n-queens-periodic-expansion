import ReinasEnergia.CuadraturaOscilaMeta

namespace ReinasEnergia
open ReinasOperador ReinasGanancia ReinasTaylor ReinasL2 MeasureTheory Set
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000


/-- Media que también controla los errores después de restar una constante.
El control de Media para una función y su módulo no implica ese control
para las traslaciones, por lo que aquí se usan las integrales efectivas. -/
theorem mediaDiferencia {a b : ℝ} {f : ℝ → ℝ} (hab : a < b)
    (hf : IntervalIntegrable f volume a b) (w E : ℝ)
    (he : ∀ t ∈ Icc a b, |w - f t| ≤ E) :
    |w - (∫ t in a..b, f t) / (b-a)| ≤ E := by
  have hp := sub_pos.mpr hab
  have hi := (mediaReal hab (intervalIntegrable_const (c:=w) |>.sub hf)).1 E he
  rw [intervalIntegral.integral_sub intervalIntegrable_const hf,
      intervalIntegral.integral_const, smul_eq_mul, sub_div, mul_comm (b-a) w,
      mul_div_cancel_right₀ _ hp.ne'] at hi
  exact hi

theorem mediasCentradas {F : Linea → ℝ} (hF : Integrable F tab)
    {B : ℝ} (hB : ∀ x, |F x| ≤ B) (n : ℕ) (hn : 0 < n) :
    ∃ (u : Etiqueta n hn → ℝ) (w : ℝ),
      (∫ x, F x ∂tab) = 1 / (n:ℝ) * ((∑ i, u i) + w) ∧ |w| ≤ 2*B ∧
      (∀ i, |u i| ≤ B) ∧
      ∀ i E, (∀ t ∈ Icc (izFis i) (deFis i), |F (lineaFis i) - F (hojaFis i,t)| ≤ E) →
        |F (lineaFis i) - u i| ≤ E := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hf,hq⟩ := integralTab _ hF
  have hw (j : Fin 6) : 0 < anchoHoja j := by unfold anchoHoja; split <;> norm_num
  have hp (j : Fin 6) (k : ℕ) : bordeCelda n j k < bordeCelda n j (k+1) := by
    apply sub_pos.mp
    rw [(particionHojas n hn j).2.2.1]
    exact div_pos (hw j) hn'
  have hi (j : Fin 6) (k : ℕ) (hk : k < n) :
      IntervalIntegrable (fun t => F (j,t)) volume (bordeCelda n j k) (bordeCelda n j (k+1)) := by
    apply (hf j).mono_set
    unfold finHoja
    rw [Set.uIcc_of_le (hp j k).le,
      Set.uIcc_of_le (le_add_of_nonneg_right (hw j).le)]
    apply Icc_subset_Icc
    · exact le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (div_pos (hw j) hn').le)
    · rw [← (particionHojas n hn j).2.1]
      have hk' : (↑(k+1:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hk
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hk' (div_pos (hw j) hn').le)
  let I (j : Fin 6) (k : ℕ) :=
    ∫ x in (bordeCelda n j k)..(bordeCelda n j (k+1)), F (j,x)
  let u (i : Fin 6 × Fin n) := I i.1 i.2.val / (anchoHoja i.1 / n)
  have hu (i : Fin 6 × Fin n) : |u i| ≤ B := by
    have h := (mediaReal (hp i.1 i.2.val) (hi i.1 _ i.2.isLt)).1 B
      (fun t _ => hB (i.1,t))
    rw [(particionHojas n hn i.1).2.2.1] at h
    exact h
  refine ⟨fun i => u i.val, ∑ i ∈ ausentes n hn, u i, ?_, ?_, fun i => hu i.val, ?_⟩
  · have hsum : (∑ i : Etiqueta n hn, u i.val) = ∑ i ∈ presentes n hn, u i :=
      Finset.sum_coe_sort (presentes n hn) u
    rw [hq, hsum, presentes, Finset.sum_compl_add_sum, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    have hadj := intervalIntegral.sum_integral_adjacent_intervals (a := bordeCelda n j) (hi j)
    rw [(particionHojas n hn j).1, (particionHojas n hn j).2.1] at hadj
    unfold finHoja
    rw [← hadj]
    change (1 / anchoHoja j) * (∑ k ∈ Finset.range n, I j k) =
      1 / (n:ℝ) * ∑ k : Fin n, I j k.val / (anchoHoja j / n)
    rw [← Fin.sum_univ_eq_sum_range (I j), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    have h := hw j
    field_simp
  · calc
      _ ≤ ∑ i ∈ ausentes n hn, |u i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ ausentes n hn, B := Finset.sum_le_sum fun i _ => hu i
      _ = 2 * B := by simp [(cardFisico n hn).1]
  · intro i E he
    have h := mediaDiferencia (hp i.val.1 i.val.2.val) (hi i.val.1 _ i.val.2.isLt)
      (F (lineaFis i)) E he
    rw [(particionHojas n hn i.val.1).2.2.1] at h
    exact h

theorem oscilaHoja : LeyOscilaHoja := by
  intro F B c η ho hη n hn
  let h := 1/(n:ℝ)
  have hh : 0 < h := by unfold h; positivity
  obtain ⟨hF,hB,hc,hr⟩ := ho
  obtain ⟨u,w,he,hw,hu,hreg⟩ := mediasCentradas hF hB n hn
  have hB' := (abs_nonneg _).trans (hB (0,0))
  have geom := geometriaFisica n hn
  let malas := tocadas (hojaFis (hn:=hn)) izFis deFis c
  have hbad : (malas.card:ℝ) ≤ 48 := by
    have ht : malas.card + 2 ≤ 50 := cincuenta geom hc le_rfl
    exact_mod_cast (show malas.card ≤ 48 by omega)
  have hcell (i : Etiqueta n hn) :
      |F (lineaFis i) - u i| ≤ η h + (if i ∈ malas then 2*B else 0) := by
    by_cases hi : i ∈ malas
    · rw [if_pos hi]
      exact (abs_sub _ _).trans ((add_le_add (hB _) (hu i)).trans (by linarith [hη h hh]))
    · rw [if_neg hi, add_zero]
      have libre : ∀ t ∈ c (hojaFis i), t ∉ Icc (izFis i) (deFis i) := by
        intro t ht hti
        apply hi
        exact Finset.mem_biUnion.mpr ⟨hojaFis i, Finset.mem_univ _, Finset.mem_biUnion.mpr
          ⟨t, ht, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl, hti⟩⟩⟩
      apply hreg i
      intro t ht
      exact hr _ _ _ t (nodoFis i) h (geom.ancho i).1.le (geom.ancho i).2 hh libre
        ht (geom.nodo i) (domCelda i ht) (domCelda i (geom.nodo i))
  have hs : |(∑ i : Etiqueta n hn, F (lineaFis i)) - ∑ i, u i| ≤
      (Fintype.card (Etiqueta n hn):ℝ)*η h + (malas.card:ℝ)*(2*B) := by
    rw [← Finset.sum_sub_distrib]
    calc
      _ ≤ ∑ i, |F (lineaFis i) - u i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, (η h + (if i ∈ malas then 2*B else 0)) := Finset.sum_le_sum (fun i _ => hcell i)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_filter]
        rw [Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have ht : (Fintype.card (Etiqueta n hn):ℝ)*h ≤ 6 := tamFisico n hn
  change |h * _ - _| ≤ _
  rw [he, ← mul_sub, abs_mul, abs_of_pos hh, ← sub_sub]
  apply (mul_le_mul_of_nonneg_left ((abs_sub _ _).trans (add_le_add hs hw)) hh.le).trans
  change _ ≤ 6 * η h + 100 * B * h
  linarith only [mul_le_mul_of_nonneg_right ht (hη h hh),
    mul_le_mul_of_nonneg_right hbad (mul_nonneg hB' hh.le), mul_nonneg hB' hh.le]

end
end ReinasEnergia
