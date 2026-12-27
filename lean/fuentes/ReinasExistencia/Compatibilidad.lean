import ReinasExistencia.EnunciadosCompatibilidad

/-!
La cota de un coeficiente periódico permite retirar el último término de
un corte. Al comparar dos cortes, se truncan ambos al índice que se quiere
recuperar. Los índices anteriores se cancelan por inducción.
-/

namespace ReinasExistencia
open ReinasAnaliticas

theorem repeticionMalla : RepeticionMalla := by
  intro f p hp t r
  induction t with
  | zero => simp
  | succ t ih => rw [Nat.succ_mul, ← Nat.add_assoc, hp (r + t * p), ih]

theorem cotaCiclica : CotaCiclica := by
  intro f hf
  obtain ⟨p, hp, hper⟩ := hf
  refine ⟨∑ r ∈ Finset.range p, |f r|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro n
  have hr : f n = f (n % p) := by
    calc
      f n = f (n % p + (n / p) * p) := by rw [Nat.mul_comm, Nat.mod_add_div]
      _ = f (n % p) := repeticionMalla hper _ _
  rw [hr]
  exact Finset.single_le_sum (f := fun r => |f r|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.mpr (Nat.mod_lt n hp))

theorem truncacionCorte : TruncacionCorte := by
  intro u a p q hq hpq
  have paso (k : ℕ) (h : Corte u a (k+1)) : Corte u a k := by
    obtain ⟨B, hB, hBn⟩ := cotaCiclica (h.1 (k+1) le_rfl)
    obtain ⟨C, N, hC, hCn⟩ := h.2
    refine ⟨fun i hi => h.1 i (Nat.le.step hi), C+B, N, add_nonneg hC hB, ?_⟩
    intro n hN hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.succ_le_of_lt hn
    have hpow := pow_pos hn' (k+1)
    have ultimo : sumaMalla a (k+1) n = sumaMalla a k n + a (k+1) n / (n:ℝ)^(k+1) := by
      unfold sumaMalla
      rw [Finset.sum_range_succ]
    calc
      |u n - sumaMalla a k n| =
          |u n - sumaMalla a (k+1) n + a (k+1) n / (n:ℝ)^(k+1)| := by
            rw [ultimo, ← sub_sub, sub_add_cancel]
      _ ≤ |u n - sumaMalla a (k+1) n| + |a (k+1) n / (n:ℝ)^(k+1)| := abs_add_le _ _
      _ ≤ C / (n:ℝ)^(k+1) + B / (n:ℝ)^(k+1) := by
        apply add_le_add
        · exact (hCn n hN hn).trans (div_le_div_of_nonneg_left hC hpow
            (pow_le_pow_right₀ hn1 (Nat.le_succ _)))
        · rw [abs_div, abs_of_pos hpow]
          exact div_le_div_of_nonneg_right (hBn n) hpow.le
      _ = (C+B) / (n:ℝ)^(k+1) := (add_div _ _ _).symm
  induction hpq with
  | refl => exact hq
  | step _ ih => exact ih (paso _ hq)

theorem recuperacionCorte : RecuperacionCorte := by
  intro u a k h
  obtain ⟨C, N, hC, hCn⟩ := h.2
  refine ⟨C, N, hC, ?_⟩
  intro n hN hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hp := pow_pos hn' k
  calc
    |(n:ℝ)^k * (u n - ∑ i ∈ Finset.range k, a i n / (n:ℝ)^i) - a k n| =
        |(n:ℝ)^k * (u n - sumaMalla a k n)| := by
          conv_rhs =>
            unfold sumaMalla
            rw [Finset.sum_range_succ, ← sub_sub, mul_sub, mul_div_cancel₀ _ hp.ne']
    _ = (n:ℝ)^k * |u n - sumaMalla a k n| := by rw [abs_mul, abs_of_pos hp]
    _ ≤ (n:ℝ)^k * (C / (n:ℝ)^(k+1)) := mul_le_mul_of_nonneg_left (hCn n hN hn) hp.le
    _ = C / n := by rw [pow_succ]; field_simp; ring

theorem igualdadCiclica : IgualdadCiclica := by
  intro f g hf hg h
  obtain ⟨p, hp, ha⟩ := hf
  obtain ⟨q, hq, hb⟩ := hg
  obtain ⟨C, N, _, hCn⟩ := h
  funext r
  by_contra hne
  have gap : 0 < |f r - g r| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨m, hm⟩ := exists_nat_gt (C / |f r - g r|)
  let t := m + N + 1
  let n := r + t * (p * q)
  have ht : t ≤ n := le_trans (Nat.le_mul_of_pos_right t (Nat.mul_pos hp hq))
    (Nat.le_add_left _ _)
  have hmn : m < n := by dsimp [t] at ht; omega
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hmn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hf' : f n = f r := by
    dsimp [n]
    rw [Nat.mul_comm p q, ← Nat.mul_assoc, repeticionMalla ha]
  have hg' : g n = g r := by
    dsimp [n]
    rw [← Nat.mul_assoc, repeticionMalla hb]
  have upper : |f n - g n| ≤ C / (n:ℝ)^1 := hCn n (by dsimp [t] at ht; omega) hn
  rw [hf', hg', pow_one] at upper
  have lower := (div_lt_iff₀ gap).mp
    (lt_trans hm (show (m:ℝ) < n by exact_mod_cast hmn))
  rw [mul_comm] at lower
  exact (not_lt_of_ge ((le_div_iff₀ hn').mp upper)) lower

theorem unicidadCorte : UnicidadCorte := by
  intro u a b p q ha hb k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk hq
    apply igualdadCiclica (ha.1 k hk) (hb.1 k hq)
    obtain ⟨C, N, hC, hCn⟩ := recuperacionCorte (truncacionCorte ha hk)
    obtain ⟨D, M, hD, hDn⟩ := recuperacionCorte (truncacionCorte hb hq)
    refine ⟨C+D, max N M, add_nonneg hC hD, ?_⟩
    intro n hN hn
    have previos : (∑ i ∈ Finset.range k, a i n / (n:ℝ)^i) =
        ∑ i ∈ Finset.range k, b i n / (n:ℝ)^i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [ih i hi' (hi'.le.trans hk) (hi'.le.trans hq)]
    have eA := hCn n (le_trans (le_max_left _ _) hN) hn
    have eB := hDn n (le_trans (le_max_right _ _) hN) hn
    rw [previos] at eA
    rw [pow_one, add_div, abs_le]
    obtain ⟨loA, upA⟩ := abs_le.mp eA
    obtain ⟨loB, upB⟩ := abs_le.mp eB
    constructor <;> linarith only [loA, upA, loB, upB]

/-- Para el coeficiente i de la fila j se usa el corte de precisión i.
La unicidad lo identifica con el de cualquier corte más largo. -/
theorem compatible : Compatibilidad := by
  intro u hu
  have cortes (j p : ℕ) : ∃ a, 1 ≤ j → Corte (u j) a p := by
    by_cases hj : 1 ≤ j
    · obtain ⟨a, ha⟩ := hu j hj p
      exact ⟨a, fun _ => ha⟩
    · exact ⟨fun _ _ => 0, fun h => False.elim (hj h)⟩
  let b := fun j p => Classical.choose (cortes j p)
  have hb (j p : ℕ) (hj : 1 ≤ j) : Corte (u j) (b j p) p :=
    Classical.choose_spec (cortes j p) hj
  let A := fun j i => b j i i
  refine ⟨A, ?_⟩
  intro j hj p
  have hp := hb j p hj
  have eq (i : ℕ) (hi : i ≤ p) : A j i = b j p i :=
    unicidadCorte (hb j i hj) hp i le_rfl hi
  have sumas : sumaMalla (A j) p = sumaMalla (b j p) p := by
    funext n
    unfold sumaMalla
    refine Finset.sum_congr rfl ?_
    intro i hi
    rw [eq i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
  refine ⟨fun i hi => (hb j i hj).1 i le_rfl, ?_⟩
  rw [sumas]
  exact hp.2

end ReinasExistencia
