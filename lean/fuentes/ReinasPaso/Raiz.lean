import ReinasPaso.RaizFinitaMeta

namespace ReinasPaso
open ReinasOperador ReinasEstabilidad ReinasEnergia ReinasExistencia ReinasAnaliticas Finset
noncomputable section
set_option maxHeartbeats 1800000

/-- La diferencia entre dos cortes consecutivos es una sola fila neta. -/
theorem recorteInicial : LeyRecorteInicial := by
  intro P det B T J hJ
  induction J, hJ using Nat.le_induction with
  | base =>
    intro _
    exact ⟨0,0,le_rfl,by simp⟩
  | succ k hk ih =>
    intro h
    have prev := ih (fun i hi hik => h i hi (by omega))
    have sig := h (k+1) (by omega) le_rfl
    have eq : (fun n => inicial P det B T (k+1) n - inicial P det B T 2 n) =
        (fun n => (inicial P det B T k n - inicial P det B T 2 n) +
          (B (k+1) n - T (k+1) n)) := by
      funext n
      unfold inicial
      rw [sum_range_succ _ (k+1)]
      ring
    rw [eq]
    exact sumarError prev sig

/-- Se corta la raíz en dos antes de aplicar Stirling y la expansión estacionaria. -/
theorem raizDesdeOrigen : LeyRaizDesdeOrigen := by
  intro p P det B T J E L b hJ hr ho
  obtain ⟨⟨m,hm⟩,he⟩ := hr
  have hc := recorteInicial (P:=P) (det:=det) hJ he
  obtain ⟨C,N,hC,hN⟩ := sumarError hc (sumarError ho (stirlingPi 2 (by decide)))
  refine ⟨C,max m N,hC,?_⟩
  intro n hn hp
  obtain ⟨hi,hT⟩ := hm n (le_of_max_le_left hn) hp
  have eq := cancelacionRaiz P det principalExacto coefStirling (estacionarios E L b)
    B T 2 n hp hT
  have id : p n - logPredictor P det E L b n - parcial (junta (estacionarios E L b) B) 2 n =
      (inicial P det B T J n - inicial P det B T 2 n) +
      ((principal P det principalExacto B T n - logPredictor P det E L b n -
        parcial (estacionarios E L b) 2 n) + residuoStirling principalExacto coefStirling 2 n) := by
    rw [hi]
    linear_combination eq
  dsimp only
  rw [id]
  exact hN n (le_of_max_le_right hn) hp

/-- Las torres de las filas altas sólo intervienen en una cota absoluta.
La serie de coeficientes estacionarios se trunca en la segunda fila. -/
theorem inicioNeto : LeyInicioNeto := by
  intro p P det B T J hJ hr hex
  obtain ⟨m,hm⟩ := hr
  refine ⟨⟨m,?_⟩,?_⟩
  · intro n hn hp
    obtain ⟨hi,hT⟩ := hm n hn hp
    exact ⟨hi,fun i hic => hT i (hic.trans_le hJ)⟩
  intro i hi hij
  obtain ⟨C,N,hC,hN⟩ := hex i hi hij
  refine ⟨C + |coefStirling i|,max m N,by positivity,?_⟩
  intro n hn hp
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have hpow : 0 < (n:ℝ)^i := pow_pos (zero_lt_one.trans_le h1) _
  have hT := (hm n (le_of_max_le_left hn) hp).2 (i-1) (by omega)
  rw [Nat.sub_add_cancel (show 1 ≤ i by omega)] at hT
  have hu := hN n (le_of_max_le_right hn) hp
  rw [pow_zero,div_one] at hu
  refine le_trans (b:=(C + |coefStirling i|) / (n:ℝ)^i) ?_
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h1 hi))
  rw [le_div_iff₀ hpow,mul_comm,← abs_of_pos hpow,← abs_mul,mul_sub,hT,
    mul_div_cancel₀ _ hpow.ne']
  exact (abs_sub _ _).trans (add_le_add hu le_rfl)

theorem raizDosCorta : LeyRaizDosCorta := by
  intro p P det M₂ B T J E L b hJ hr ha hE hL hb he
  exact raizDesdeOrigen hJ ⟨hr,he⟩ (origen (P:=P) (arranque ha) (sumaPorRadio hE)
    (sumaPorRadio hL) (sumaPorRadio hb) 2)

theorem raizDos : LeyRaizDos := by
  intro p P det M₂ B T J E L b hJ hr ha hE hL hb hex
  obtain ⟨hT,he⟩ := inicioNeto hJ hr hex
  exact raizDosCorta hJ hT ha hE hL hb he

/-- Un polo de orden i consume i potencias del resto. La identidad exacta
de origen absorbe los coeficientes constantes antes de esta estimación. -/
theorem origenFinito : LeyOrigenFinito := by
  intro P det M₂ B T E L b ha hr
  have polo (i : ℕ) {f : ℕ → ℝ} (h : ErrorO (3+i) f) :
      ErrorO 3 (fun n => -((n:ℝ)^i) * f n) := by
    obtain ⟨C,N,hC,hN⟩ := h
    refine ⟨C,N,hC,?_⟩
    intro n hn hp
    have hpow : 0 < (n:ℝ)^i := pow_pos (by exact_mod_cast hp) _
    rw [abs_mul,abs_neg,abs_of_pos hpow]
    refine (mul_le_mul_of_nonneg_left (hN n hn hp) hpow.le).trans ?_
    rw [pow_add,← div_div,mul_div_cancel₀ _ hpow.ne']
  obtain ⟨hE,hL,hb⟩ := hr
  obtain ⟨C,N,hC,hN⟩ := sumarError (sumarError (polo 1 hE) (polo 2 hL)) hb
  obtain ⟨m,hm⟩ := Filter.eventually_atTop.1 ha
  refine ⟨C,max m N,hC,?_⟩
  intro n hn hp
  obtain ⟨hd,hB,hT,hj,h₀,h₁,h₂⟩ := hm n (le_of_max_le_left hn)
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hp
  dsimp only
  rw [exactaOrigen b 2 n hn' hd hB hT hj h₀ h₁ h₂,sub_eq_add_neg,← neg_mul]
  simpa only [pow_one] using hN n (le_of_max_le_right hn) hp

theorem raizNeta : LeyRaizNeta := by
  intro p P det M₂ B T J E L b hJ hr ha h
  exact raizDesdeOrigen hJ hr (origenFinito (P:=P) (arranque ha) h)

theorem raizFinita : LeyRaizFinita := by
  intro p P det M₂ B T J E L b hJ hr ha h hex
  exact raizNeta hJ (inicioNeto hJ hr hex) ha h

end
end ReinasPaso
