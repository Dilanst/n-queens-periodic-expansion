import ReinasPaso.CierreMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000


theorem escalaDos {n : ℕ} {C : ℝ} (hn : 0 < n) (h : 0 ≤ C)
    (hc : 8*C ≤ (n:ℝ)) : 0 ≤ C/(n:ℝ)^3 ∧ C/(n:ℝ)^3 ≤ 1/8 := by
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h3 := le_self_pow₀ h1 (show 3 ≠ 0 by decide)
  exact ⟨by positivity, (div_le_iff₀ (by positivity : 0 < (n:ℝ)^3)).mpr (by linarith)⟩

theorem pasoBueno {n : ℕ} {r : Recorrido n} {δ : ℝ}
    (h : PrefijosBuenos r δ) (hs : δ ≤ 1/2) :
    ∀ i ∈ r.s r.T, r.H i → |llegada r i - 1| ≤ 2 * δ := by
  intro i hi hh
  obtain ⟨I,z,_,he,hp,hd⟩ := h i hi hh
  have hm : masa r.π i = terminan I z := by
    unfold masa terminaciones terminan
    congr 1
    congr 1
    exact filter_congr (fun x hx => he x (mem_filter.mp hx).2)
  rw [llegada,hm]
  exact deslogPeso hp hs hd

theorem controlDos {n : ℕ} {r : Recorrido n} {C η b : ℝ}
    (hc : 0 ≤ C) (ht : r.T < n) (hs : C/(n:ℝ)^3 ≤ 1/2)
    (hw : ∀ t < r.T, ∀ j ∈ r.s t, 0 < fila r t j ∧ |Real.log (fila r t j)| ≤ C/(n:ℝ)^4)
    (hg : PrefijosBuenos r (C/(n:ℝ)^3)) (he : excepcion r ≤ η)
    (hb : ∀ j ∈ r.s r.T, ¬ r.H j → llegada r j ≤ Real.exp b) :
    Control r (4*C/(n:ℝ)^3) η b := by
  have hn : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hp : (0:ℝ) < n := zero_lt_one.trans_le hn
  refine ⟨?_,?_,he,hb⟩
  · intro t h i hi
    obtain ⟨pos,hw'⟩ := hw t h i hi
    have h4 : C/(n:ℝ)^4 ≤ C/(n:ℝ)^3 := div_le_div_of_nonneg_left hc
      (by positivity) (pow_le_pow_right₀ hn (by decide : 3 ≤ 4))
    apply (deslog pos (h4.trans hs) hw').trans
    rw [show 2*(C/(n:ℝ)^4) = 4*C/(n:ℝ)^3/(2*n) by field_simp; ring]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast ht : (r.T:ℝ)+1 ≤ n) (by norm_num))
  · intro i hi hh
    apply (pasoBueno hg hs i hi hh).trans
    rw [←mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem pasaDos : LeyPasaDos := by
  rintro D J ⟨C,A,c,b,N,hC,hA,hc,hb,hD⟩
  obtain ⟨L,K,hL,hk⟩ := colaSublineal 3 A c hA hc b hb
  obtain ⟨m,hm⟩ := exists_nat_gt (8*(4*C+L))
  have hu (n : ℕ) (hn : N+K+m+1 ≤ n) :
      0 < Q n ∧ |Real.log (Q n) - (D J n).p| ≤ 8*(4*C+L)/(n:ℝ)^3 := by
    have hp : 0<n := by omega
    obtain ⟨ho,hx⟩ := hD n (by omega) hp
    obtain ⟨i,hi,hi',he⟩ := OrdenSeleccion (D J n) ho
    obtain ⟨_,ht,hw,hg,ha⟩ := hx i hi hi'
    have hc' := hm.le.trans (show (m:ℝ) ≤ n by exact_mod_cast (by omega : m ≤ n))
    obtain ⟨h0,hs⟩ := escalaDos hp (show 0 ≤ 4*C+L by positivity) hc'
    have h4 : 4*C/(n:ℝ)^3 ≤ (4*C+L)/(n:ℝ)^3 :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    have ht' := (le_abs_self _).trans ((hk n (by omega) hp).trans
      (div_le_div_of_nonneg_right (by linarith : L ≤ 4*C+L) (by positivity)))
    have hs' : C/(n:ℝ)^3 ≤ 1/2 :=
      (div_le_div_of_nonneg_right (by linarith : C ≤ 4*C) (by positivity)).trans
        (h4.trans (hs.trans (by norm_num)))
    have hr := finita _ (controlDos hC ht hs' hw hg he ha) h0 hs h4 ht'
    rw [(D J n).raiz i hi,←mul_div_assoc] at hr
    exact hr
  exact ⟨⟨_,fun n h => (hu n h).1⟩,⟨8*(4*C+L),N+K+m+1,by positivity,fun n h _ => (hu n h).2⟩⟩

theorem uneDos : LeyUneDos := by
  intro D J ℓ u hv hr
  obtain ⟨hp,he⟩ := pasaDos hv
  refine ⟨hp,?_⟩
  unfold RaizDos at hr
  have e := sumarError he hr
  rw [show (fun n => residuoLog Q ℓ n - parcial u 2 n) =
    (fun n => (Real.log (Q n) - (D J n).p) + ((D J n).p - ℓ n - parcial u 2 n)) by
      funext n; unfold residuoLog; ring]
  exact e

theorem extrae : LeyExtrae := by
  intro ℓ u x y ht h1 h2
  exact ⟨ht.1,limiteDos ht.2 h1 h2⟩

end
end ReinasPaso
