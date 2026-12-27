import ReinasExistencia.EnunciadosRuta
import ReinasExistencia.Existencia
import ReinasExistencia.Log

namespace ReinasExistencia
open ReinasAnaliticas Finset
open scoped Classical

private theorem debilita {f : ℕ → ℝ} {k : ℕ} (h : ErrorO (k+1) f) : ErrorO k f := by
  obtain ⟨C,N,hC,hN⟩ := h
  refine ⟨C,N,hC,?_⟩
  intro n hn hp
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  exact (hN n hn hp).trans (div_le_div_of_nonneg_left hC (by positivity)
    (pow_le_pow_right₀ h1 (Nat.le_succ _)))

theorem filaAcotada {u : ℕ → ℕ → ℝ} (hm : Mallas u) (j : ℕ) (hj : 1 ≤ j) :
    ErrorO 0 (u j) := by
  obtain ⟨a,ha,e⟩ := hm j hj 0
  obtain ⟨B,hB,hb⟩ := cotaCiclica (ha 0 le_rfl)
  have f : ErrorO 0 (a 0) := ⟨B,0,hB,fun n _ _ => by simpa using hb n⟩
  have q := sumarError (debilita e) f
  simpa [sumaMalla] using q

/-- El potencial F de la raíz permanece fijo durante toda la retirada. -/
private theorem recorta (F : ℕ → ℝ) {u : ℕ → ℕ → ℝ} (hm : Mallas u)
    (K J : ℕ) (hKJ : K ≤ J)
    (h : ErrorO (J+1) (fun n => F n - parcial u J n)) :
    ErrorO (K+1) (fun n => F n - parcial u K n) := by
  induction hKJ with
  | refl => exact h
  | @step k _ ih =>
    apply ih
    have he := desplazar (filaAcotada hm (k+1) (by omega)) (k+1)
    rw [zero_add] at he
    have hr := sumarError (debilita h) he
    have id : (fun n => F n - parcial u (k+1) n + u (k+1) n / (n:ℝ)^(k+1)) =
              (fun n => F n - parcial u k n) := by
      funext n
      unfold parcial
      rw [sum_range_succ]
      ring
    rw [id] at hr
    exact hr

theorem retirada : LeyRetirada := by
  intro M ℓ u hr hm J K hk hj
  exact recorta (fun n => (M J n).p - ℓ n) hm K J hj (hr J (by omega))

private theorem terminal {n : ℕ} (r : Recorrido n) {δ : ℝ} (hb : PrefijosBuenos r δ)
    (hd : δ ≤ 1/2) (i : r.ι) (hi : i ∈ r.s r.T) (h : r.H i) :
    |llegada r i - 1| ≤ 2*δ := by
  obtain ⟨I,z,_,eq,pos,hlog⟩ := hb i hi h
  have id : masa r.π i = terminan I z := by
    unfold masa terminaciones terminan
    have same : (soluciones n).filter (fun x => r.π x = i) =
        (soluciones n).filter (fun x => ∀ a ∈ I, x a = z a) := by
      ext x
      simp only [mem_filter]
      exact and_congr_right (fun hsol => eq x (mem_filter.mp hsol).2)
    rw [same]
  unfold llegada
  rw [id]
  exact deslogPeso pos hd hlog

theorem reduccion : LeyReduccion := by
  intro M ℓ u hr routes hm K hK
  obtain ⟨J,C,A,c,b,N,hJ,hC,hA,hc,hb,hN⟩ := routes K hK
  obtain ⟨D,L,hD,hL⟩ := retirada M ℓ u hr hm J K hK hJ
  obtain ⟨m,hmm⟩ := exists_nat_gt (2*C)
  refine ⟨4*C+D,A,c,b,N+L+m,by positivity,hA,hc,hb,?_⟩
  intro n hn hp
  obtain ⟨_,ht,hw,hg,he,hb'⟩ := hN n (by omega) hp
  have hx : 0 < (n:ℝ) := by exact_mod_cast hp
  have hx1 : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have hmn : (m:ℝ) ≤ n := by exact_mod_cast (show m ≤ n by omega)
  have small (k : ℕ) (hk : 1 ≤ k) : C/(n:ℝ)^k ≤ 1/2 := by
    have hh : (n:ℝ) ≤ (n:ℝ)^k := by simpa using pow_le_pow_right₀ hx1 hk
    rw [div_le_iff₀ (pow_pos hx k)]
    linarith only [hmm,hmn,hh]
  refine ⟨M J n, ⟨?_,?_,he,hb'⟩,?_⟩
  · intro t ht' i hi
    obtain ⟨pos,hlog⟩ := hw t ht' i hi
    apply (deslog pos (small (K+2) (by omega)) hlog).trans
    have lt : ((M J n).T:ℝ)+1 ≤ n := by exact_mod_cast ht
    calc
      2*(C/(n:ℝ)^(K+2)) = (4*C/(n:ℝ)^(K+1)) / (2*(n:ℝ)) := by
        rw [show K+2 = K+1+1 by rfl, pow_succ]
        field_simp
        ring
      _ ≤ _ := by
        apply (div_le_div_of_nonneg_left (by positivity : 0 ≤ 4*C/(n:ℝ)^(K+1))
          (by positivity : 0 < 2 * (((M J n).T:ℝ)+1)) (by linarith only [lt] :
            2*(((M J n).T:ℝ)+1) ≤ 2*(n:ℝ))).trans
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right (le_add_of_nonneg_right hD) (by positivity))
          (by positivity)
  · intro i hi hgood
    apply (terminal (M J n) hg (small (K+1) (by omega)) i hi hgood).trans
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [hC,hD]) (by positivity)
  · exact (hL n (by omega) hp).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity))

theorem ordenFijo : LeyOrdenFijo := by
  intro M ℓ u hr rutas hu
  exact reinas ℓ u (reduccion M ℓ u hr rutas (eliminacion u hu)) hu

end ReinasExistencia
