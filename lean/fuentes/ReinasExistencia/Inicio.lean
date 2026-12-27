import ReinasExistencia.EnunciadosInicio
import ReinasExistencia.Compatibilidad

namespace ReinasExistencia

theorem inicio : Inicio := by
  intro u a t ha ht
  -- Basta la tasa con ε = 1 para comparar el primer corte con la constante.
  let b : ℕ → ℕ → ℝ := fun _ _ => t
  have hb : Corte u b 0 := by
    obtain ⟨N, hN⟩ := ht 1 one_pos
    refine ⟨fun _ _ => ⟨1, one_pos, fun _ => rfl⟩, 1, N, zero_le_one, ?_⟩
    intro n hNn hn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have h := hN n hNn hn
    rw [abs_mul, abs_of_pos hn', mul_comm] at h
    simpa [sumaMalla, b] using (le_div_iff₀ hn').mpr h
  have h0 (n : ℕ) : a 0 n = t :=
    congrFun (unicidadCorte ha hb 0 (Nat.zero_le _) le_rfl) n
  -- Si el término lineal fuese no nulo en r, su valor se repetiría
  -- donde tanto el residuo reescalado como la cota C/n ya son pequeños.
  have h1 (r : ℕ) : a 1 r = 0 := by
    obtain ⟨p, hp, hper⟩ := ha.1 1 le_rfl
    obtain ⟨C, N, _, hC⟩ := recuperacionCorte ha
    by_contra hne
    have gap : 0 < |a 1 r| := abs_pos.mpr hne
    let ε := |a 1 r| / 3
    have he : 0 < ε := div_pos gap (by norm_num)
    obtain ⟨M, hM⟩ := ht ε he
    obtain ⟨m, hm⟩ := exists_nat_gt (C / ε)
    let k := m + M + N + 1
    let n := r + k * p
    have hk : k ≤ n := le_trans (Nat.le_mul_of_pos_right k hp) (Nat.le_add_left _ _)
    have hmn : m < n := by dsimp [k] at hk; omega
    have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le m) hmn
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hc : C / (n:ℝ) < ε := by
      rw [div_lt_iff₀ hn', mul_comm]
      exact (div_lt_iff₀ he).mp (lt_trans hm (show (m:ℝ) < n by exact_mod_cast hmn))
    have hrep : a 1 n = a 1 r := repeticionMalla hper k r
    have hres : |(n:ℝ) * (u n - t) - a 1 r| ≤ C / n := by
      simpa [h0, hrep] using hC n (by dsimp [k] at hk; omega) hn
    have hpl := hM n (by dsimp [k] at hk; omega) hn
    have hgap : |a 1 r| ≤ ε + C / n := by
      rw [abs_le]
      obtain ⟨hl, hu⟩ := abs_le.mp hpl
      obtain ⟨hl', hu'⟩ := abs_le.mp hres
      constructor <;> linarith only [hl, hu, hl', hu']
    dsimp [ε] at hc hgap
    linarith only [gap, hc, hgap]
  refine ⟨h0, h1, ?_⟩
  have hs (n : ℕ) : sumaMalla a 1 n = t := by
    simp [sumaMalla, Finset.sum_range_succ, h0, h1]
  simpa only [hs] using ha.2

end ReinasExistencia
