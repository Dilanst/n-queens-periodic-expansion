import ReinasNewton.Cambio
import ReinasNewton.Clases
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

theorem pasaCorte {f g : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {q : ℕ}
    (he : ErrorO (q+1) (fun n => f n-g n)) (h : Corte g a q) : Corte f a q := by
  refine ⟨h.1,?_⟩
  simpa only [sub_add_sub_cancel] using sumarError he h.2

theorem vistaExacta {x : Tabla n} (hx : Exacta x) (hn : 0 < n) (k : Fin (2*n)) :
    vista k (fun i => Real.exp (levanta x i)) = 1 := by
  have hr : (0:ℝ) < n := by exact_mod_cast hn
  change ReinasEquilibrio.fibra x idD k / (n:ℝ) + Real.exp (x.d k) = 1
  rw [div_add' _ _ _ hr.ne',div_eq_iff hr.ne',one_mul,mul_comm _ (n:ℝ)]
  exact hx.d k

theorem igualdadD {F : Perfil} {Y : Caminos} (hy : valida F Y) (b : CorteD)
    (X : ∀ n, Tabla n) (hX : ∀ n ≥ 128, Exacta (X n)) (hn : 128 ≤ n) :
    cambioExacto b X Y n = respuesta b Y n := by
  have hp : 0 < n := by omega
  unfold cambioExacto respuesta toma
  split
  · rw [vistaResta,vistaExacta (hX n hn) hp,vistaLineal hp (hy n hp) 0]
  rfl

theorem tableroD : LeyTableroD := by
  intro F Y hf hg hy b
  obtain ⟨_,a,_,hc,hz⟩ := respuestaD hf hg hy b
  let c := recortaD b (1-F.resta b.x) a
  have h0 : ∀ n, c 0 n = 0 := fun n => (hz n).1
  refine ⟨c,hz,fun q => ⟨hc q,ramaConstante (hc q) h0⟩,?_,?_⟩
  · intro k q hq
    obtain ⟨N,_,h⟩ := controlFuerte hf hg hy
    obtain ⟨C,hC,hk⟩ := h k
    have he : ErrorO (q+1) (fun n => cambio b Y (k+1) n - respuesta b Y n) := by
      refine ⟨C,N,hC,?_⟩
      intro n hn hp
      have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hp
      obtain ⟨hL,hU⟩ := hk b n hn
      simp only [abs_of_nonneg hL]
      exact hU.trans (div_le_div_of_nonneg_left hC (by positivity)
        (pow_le_pow_right₀ hn' (Nat.succ_le_of_lt hq)))
    have hcut := pasaCorte he (hc q)
    exact ⟨hcut,ramaConstante hcut h0⟩
  · intro X hx q
    have he : ErrorO (q+1) (fun n => cambioExacto b X Y n - respuesta b Y n) := by
      refine ⟨0,128,le_rfl,?_⟩
      intro n hn _
      simp only [igualdadD hy b X hx hn,sub_self,abs_zero,zero_div,le_refl]
    have hcut := pasaCorte he (hc q)
    exact ⟨hcut,ramaConstante hcut h0⟩

theorem periodicaD : LeyPeriodicaD := by
  intro F Y hf hg hy b
  obtain ⟨c,h₀,h₁,h₂,_⟩ := tableroD hf hg hy b
  exact ⟨c,h₀,fun q => (h₁ q).1,fun k q h => (h₂ k q (h.trans_le (umbralSalto k))).1⟩

theorem realizaD : LeyRealizaD := by
  obtain ⟨F,X,_,hf,hg,_,hx⟩ := casoFisico
  have hz (n : ℕ) : ∃ Y, 0 < n → Trayecto F n Y := by
    by_cases hp : 0 < n
    · obtain ⟨Y,h,_⟩ := trayecto F n hp
      exact ⟨Y,fun _ => h⟩
    exact ⟨0,fun h => (hp h).elim⟩
  choose Y hY using hz
  exact ⟨F,Y,X,hf,hg,hY,fun n h => (hx n h).1,tableroD hf hg hY⟩

end
end ReinasNewton
