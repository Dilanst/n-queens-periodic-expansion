import ReinasTerna.Relativa

/-! La carga logarítmica en dos casillas es una consecuencia del paso físico.
La entrada de la casilla añadida se cancela antes de acotar. -/
namespace ReinasTerna.Pares
open Finset ReinasExtraccion ReinasEmpareja ReinasNexos
open ReinasEmpareja.Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {s : ℕ} {A T U V W : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
    {P : Finset (Sitio s) → ℝ} {L C σ K α : ℝ} {x : Sitio s}

open ReinasInserta ReinasRamas.Perdidas Relativa
variable {u v : Fin s → ℝ}

theorem logPaso {x y ε : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hp : 0 ≤ ε) (he : ε ≤ 1/2) (hd : |x-y| ≤ ε*y) :
    |Real.log x - Real.log y| ≤ 2*ε := by
  rw [← Real.log_div hx.ne' hy.ne']
  rcases le_total (x/y) 1 with h|h
  · exact Escala.logCerca hp he ((le_div_iff₀ hy).mpr (by linarith only [(abs_le.mp hd).1])) h
  rw [abs_of_nonneg (Real.log_nonneg h)]
  have hh : x/y ≤ 1+ε := (div_le_iff₀ hy).mpr (by linarith only [(abs_le.mp hd).2])
  linarith only [hp,hh,Real.log_le_sub_one_of_pos (div_pos hx hy)]

theorem incremento (h : Ley M P L C) (eq : Escala.Equilibrio A C σ M u v)
    (hn : x ∉ T) (ha : insert x T ⊆ A) (he : ejesLibres (insert x T))
    (hl : 2*L*((T.card:ℝ)+1) ≤ (s:ℝ)) :
    |Real.log (P (insert x T)) - (Real.log (M x.1 x.2) + Real.log (P T))| ≤
        2*(L*((T.card:ℝ)+1)/s) := by
  have hs := h.tam
  have hp := h.pos
  have hsmall : L*((T.card:ℝ)+1) < (s:ℝ) := by linarith only [hl,hs]
  have h1 := enMascara h he (by rw [card_insert_of_not_mem hn,Nat.cast_succ];exact hsmall) ha eq
  have h0 := enMascara h (DosGrupos.restringe he (subset_insert _ _))
    (by linarith only [hp,hsmall]) ((subset_insert _ _).trans ha) eq
  have hm : 0 < M x.1 x.2 := by
    refine lt_of_le_of_ne (h.sitio _ _).1 ?_
    intro hz
    have ht := eq.2.2.2.1 x.1 x.2
    rw [if_pos (ha (mem_insert_self _ _)),← hz,mul_zero] at ht
    exact one_ne_zero ht
  rw [← Real.log_mul hm.ne' h0.ne']
  exact logPaso h1 (mul_pos hm h0) (by positivity)
    ((div_le_iff₀ hs).mpr (by linarith only [hl])) (h.paso hn he hsmall.le)

theorem forma {κ : Type} {x y : κ} (hxy : x ≠ y) (f : Finset κ → ℝ) :
    diferenciaActiva f {x,y} = f {x,y} - f {y} - (f {x} - f ∅) := by
  have hx : x ∉ ({y} : Finset _) := by simpa using hxy
  rw [diferenciaInserta hx]
  have hy := diferenciaInserta (Finset.not_mem_empty y) (fun S => f (insert x S) - f S)
  simpa [diferenciaActiva] using hy

theorem dos (h : Ley M P L C) (eq : Escala.Equilibrio A C σ M u v)
    (ht : T ⊆ A) (he : ejesLibres T) (hl : 2*L*T.card ≤ (s:ℝ)) (hn : T.card = 2) :
    |diferenciaActiva (fun S => Real.log (P S)) T| ≤ 6*(L/s) := by
  obtain ⟨x,y,hxy,rfl⟩ := card_eq_two.mp hn
  rw [hn,Nat.cast_ofNat] at hl
  have hx : x ∉ ({y} : Finset _) := by simpa using hxy
  have hs : ({x} : Finset _) ⊆ ({x,y} : Finset _) := by simp
  have h1 := incremento h eq hx ht he (by norm_num; linarith only [hl])
  have h2 := incremento h eq (Finset.not_mem_empty x) (hs.trans ht) (DosGrupos.restringe he hs)
    (by simp; linarith only [hl,h.pos])
  have hf := forma hxy (fun S => Real.log (P S))
  rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Sitio s))] at hf
  rw [hf]
  change |Real.log (P {x,y}) - Real.log (P {y}) - (Real.log (P {x}) - Real.log (P ∅))| ≤ _
  let a := Real.log (M x.1 x.2)
  rw [show Real.log (P {x,y}) - Real.log (P {y}) - (Real.log (P {x}) - Real.log (P ∅)) =
      (Real.log (P {x,y}) - (a + Real.log (P {y}))) -
        (Real.log (P {x}) - (a + Real.log (P ∅))) by ring]
  refine (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq ?_)
  simp only [card_singleton,card_empty,Nat.cast_one,Nat.cast_zero]
  ring

end
end ReinasTerna.Pares
