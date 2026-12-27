import ReinasTrayecto.SalidaMeta
import ReinasTrayecto.Proceso
namespace ReinasTrayecto
open ReinasPaso ReinasMascara
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}

theorem corta : LeyCorta := by
  intro n π z b ρ α hn hb hb1 hρ hα h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hc : ⌈b*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left hn'.le hb1.le)
  have heq : n - parada b n = ⌈b*(n:ℝ)⌉₊ := Nat.sub_sub_self hc
  have hlow : b*n ≤ ((n-parada b n : ℕ):ℝ) := by
    rw [heq]
    exact Nat.le_ceil _
  have hhigh : ((n-parada b n : ℕ):ℝ) ≤ b*n+1 := by
    rw [heq]
    exact (Nat.ceil_lt_add_one (mul_pos hb hn').le).le
  intro j hj hj'
  obtain ⟨l,I,F,u,hf,hu,hs⟩ := h j hj hj'
  exact (longitudLlegada _ univ I F hn hb hρ hlow hhigh (fun _ _ => mem_univ _) hf
    (objetivosOblicua _ _ u _ (fun k _ => hu k) hs)).trans hα

theorem baja : LeyBaja := by
  intro n t π z q C c γ α hc hp h j hj hj'
  have hq : ∀ S ∈ tramoD π t z j, q S ≤ C/((n-t:ℕ):ℝ) := by
    intro S hS
    obtain ⟨hmem,h4,_⟩ := mem_filter.mp hS
    obtain ⟨hsub,hs⟩ := memAtomo.mp hmem
    rcases hs with ⟨u,v,rfl⟩|⟨k,_,_,rfl⟩
    · exact hp.dif u v hsub
    · simp at h4
  have hall := fun (D : Peso) => cargaOblicua _ q D hc (h j hj hj') hq
  exact ⟨(hall (fun S => 2*q S) (fun _ _ => le_rfl)).1,fun D hd => (hall D hd).2⟩

theorem localDesde : LeyLocal := by
  intro n J X b ρ α C c γ U fuera L η δ B hn hb hb1 hρ hC h1 ht hα hZ h
  refine ⟨h1,ht,?_⟩
  intro π
  refine ⟨?_,?_,?_⟩
  · intro t ht' z hz hs hf
    have hu : t < n := lt_trans ht' ht
    rw [sumaFisica _ _ _ hu _ hz]
    exact h.paso π t hu ht' z hz hs (lt_of_not_ge hf)
  · rintro ⟨t,z⟩ ha ⟨he,hd⟩
    change t = parada b n at he
    subst t
    change X.desvio π (parada b n) z < ρ at hd
    have hz : ParcialLegal π (parada b n) z := (memTramo.mp ha).2.1
    have hg := (hZ.interior π _ le_rfl z hz (by linarith)).1
    have hs := corta hn hb hb1 hρ.le hα (h.diagonal π z hz hd)
    obtain ⟨hlo,hhi⟩ := h.llegada π z hz hd hs (baja hC hg hs)
    have hl : LegalEn (filasRuta π (parada b n)) z := hz.2
    have hp := (Real.exp_pos _).trans_le hlo
    rw [residualDe,←terminanMascara hl]
    refine ⟨hp,abs_le.mpr ⟨?_,?_⟩⟩
    · have h0 := (Real.le_log_iff_exp_le hp).mpr hlo
      linarith only [h0]
    · have h0 := (Real.log_le_iff_le_exp hp).mpr hhi
      linarith only [h0]
  · rintro ⟨t,z⟩ ha hbad
    obtain ⟨ht',hz,hs,hf⟩ := memTramo.mp ha
    change t ≤ parada b n at ht'
    change ParcialLegal π t z at hz
    have hd : ρ ≤ X.desvio π t z := by
      rcases hf with he|hge
      · change t = parada b n at he
        subst t
        exact le_of_not_gt (fun hlt => hbad ⟨rfl,hlt⟩)
      · exact hge
    have hu : X.desvio π t z < 2*ρ := by
      cases t with
      | zero =>
        have := hZ.inicio π z hz
        linarith
      | succ t =>
        have hd' : X.desvio π t (restringe π t z) < ρ :=
          lt_of_not_ge (hs t (Nat.lt_succ_self t))
        have hh := hZ.salto π t ht' z hz
        linarith
    have hl : LegalEn (filasRuta π t) z := hz.2
    rw [residualDe,←terminanMascara hl]
    apply (mul_le_mul_of_nonneg_right (h.salida π t ht' z hz hd hu) (Real.exp_pos _).le).trans
    rw [←Real.exp_add,add_comm _ B,add_assoc,add_neg_cancel,add_zero]

end
end ReinasTrayecto
