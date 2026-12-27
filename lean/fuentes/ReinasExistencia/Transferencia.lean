import ReinasExistencia.EnunciadosTransferencia
import ReinasExistencia.Tablero
import ReinasExistencia.Parada
import ReinasExistencia.Flujo
import ReinasExistencia.Cola

namespace ReinasExistencia
open ReinasAnaliticas Finset
open scoped Classical

/-- La identidad de recuento precede al paso al logaritmo. No se divide
por el número de soluciones ni se toma el logaritmo de una hoja muerta. -/
theorem finita : LeyFinita := by
  intro n r δ η b ε h he hs hd hb
  have hfilas : ∀ t < r.T, ∀ i ∈ r.s t,
      |fila r t i - 1| ≤ ε / (2 * ((r.T:ℝ)+1)) := by
    intro t ht i hi
    exact (h.filas t ht i hi).trans (div_le_div_of_nonneg_right hd (by positivity))
  have w := controlFlujo r.T r.s r.P r.padre r.p ε he hs r.origen r.sube hfilas
  rw [particion (r.s r.T) r.π r.cubre]
  apply controlParada (r.s r.T) (masa r.π) (r.P r.T) r.H r.p ε he hs
      (fun i _ => masa_no_neg r.π i) w
      (fun i hi hH => (h.buenas i hi hH).trans hd)
  apply le_trans _ hb
  apply le_trans _ (mul_le_mul_of_nonneg_right h.rara (by positivity : 0 ≤ 1 + Real.exp b))
  unfold excepcion
  rw [sum_mul]
  refine sum_le_sum (fun i hi => ?_)
  by_cases hH : r.H i
  · simp [hH]
  · rw [if_neg hH, if_neg hH]
    exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (h.malas i hi hH))
      (Real.exp_pos _).le

private theorem retorna {ℓ : ℕ → ℝ} {u : ℕ → ℕ → ℝ}
    (h : Local ℓ u) (K : ℕ) (hk : 1 ≤ K) :
    ∃ (L : ℝ) (M : ℕ), 0 ≤ L ∧ ∀ n : ℕ, M ≤ n → 0 < n →
      0 < Q n ∧ |residuoLog Q ℓ n - parcial u K n| ≤ L / (n:ℝ)^(K+1) := by
  obtain ⟨C,A,c,b,N,hC,hA,hc,hb,hn⟩ := h K hk
  obtain ⟨D,J,hD,hJ⟩ := colaSublineal (K+1) A c hA hc b hb
  obtain ⟨m,hm⟩ := exists_nat_gt (8*(C+D))
  refine ⟨8*(C+D)+C, N+J+m, by positivity, ?_⟩
  intro n hM hp
  have hx : 0 < (n:ℝ) := by exact_mod_cast hp
  have hpow := pow_pos hx (K+1)
  obtain ⟨r,hr,hp0⟩ := hn n (by omega) hp
  let ε := (C+D)/(n:ℝ)^(K+1)
  have small : ε ≤ 1/8 := by
    have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hp
    have h2 : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
    have h3 : (n:ℝ) ≤ (n:ℝ)^(K+1) := by
      simpa only [pow_one] using pow_le_pow_right₀ h1 (show 1 ≤ K+1 by omega)
    apply (div_le_iff₀ hpow).mpr
    linarith only [hm,h2,h3]
  have hd : C/(n:ℝ)^(K+1) ≤ ε :=
    div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) hpow.le
  have tail : A * Real.exp (-c*(n:ℝ)) * (1 + Real.exp (b n)) ≤ ε :=
    (le_abs_self _).trans ((hJ n (by omega) hp).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hC) hpow.le))
  obtain ⟨hq,hlog⟩ := finita r hr ((by positivity : 0 ≤ C/(n:ℝ)^(K+1)).trans hd)
    small hd tail
  refine ⟨hq, ?_⟩
  unfold residuoLog
  rw [show Real.log (Q n) - ℓ n - parcial u K n =
        Real.log (Q n) - r.p + (r.p - ℓ n - parcial u K n) by ring]
  calc
    _ ≤ _ := abs_add_le _ _
    _ ≤ 8*ε + C/(n:ℝ)^(K+1) := add_le_add hlog hp0
    _ = _ := by unfold ε; ring

theorem transferencia : LeyTransferencia := by
  intro ℓ u h
  constructor
  · obtain ⟨_,N,_,hN⟩ := retorna h 1 (by decide)
    exact ⟨N+1,fun n hn => (hN n (by omega) (by omega)).1⟩
  · intro k hk
    obtain ⟨L,M,hL,hM⟩ := retorna h k hk
    exact ⟨L,M,hL,fun n hn hp => (hM n hn hp).2⟩

end ReinasExistencia
