import ReinasNexos.Mezcla
import ReinasNexos.Doble

/-! Dos componentes separadas de tamaños arbitrarios. Cada indicador
de legalidad aporta a lo sumo dos por sitio. El factor 1/s adicional
lo paga la covarianza de sus dos prescripciones. -/
namespace ReinasNexos.Tercera
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Local (Sitio Cotas)
open Mezcla
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {s : ℕ} {A U : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
    {M : Fin s → Fin s → ℝ} {P v : Finset (Sitio s) → ℝ}
    {K C α ζ t L X Y : ℝ} {H : Finset (Finset (Sitio s))}

def DesdeTres (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (ζ t L : ℝ) : Prop :=
  ∀ v, Representa A D M v → ∀ U ∈ Radio.cortas A ζ, residual D U →
    ∀ H ⊆ Bosque.piezas D A, 3 ≤ H.card → H.biUnion id = U → Familias.Separadas D H →
      Cola.cargo v U ≤ ((H.card-1).factorial : ℝ) * (L/s)^(H.card-1) * (t/s)^U.card

theorem dos (h : Cotas A D M P C K α) (hy : Symmetric D)
    (hp : ∀ {V W : Finset (Sitio s)}, Disjoint V W → ejesLibres (V ∪ W) →
      |P (V ∪ W) - P V * P W| ≤ Y/s * (X/s)^(V ∪ W).card)
    (hv : Representa A D M v) (hr : ejesLibres U)
    (hh : H ⊆ Bosque.piezas D A) (hn : H.card = 2)
    (he : H.biUnion id = U) (hs : Familias.Separadas D H) :
    Cola.cargo v U ≤ (Y/s) * (4*Real.exp 1*X/s)^U.card := by
  obtain ⟨V,W,hne,rfl⟩ := card_eq_two.mp hn
  have hV : V ∈ ({V,W} : Finset _) := by simp
  have hW : W ∈ ({V,W} : Finset _) := by simp
  have hsep := hs V hV W hW hne
  have hd : Disjoint V W :=
    disjoint_left.mpr fun i hi hj => (hsep i hi i hj).1 rfl
  have heq : V ∪ W = U := by simpa using he
  rw [← heq] at hr ⊢
  obtain ⟨ha,hq,hc⟩ := mem_filter.mp (hh hV)
  obtain ⟨hb,hr',hk⟩ := mem_filter.mp (hh hW)
  have hx : ¬ Factores.choque (Vecinos.incompatible D) V W := by
    rintro ⟨i,hi,j,hj,hij⟩
    obtain ⟨hneq,hnd⟩ := hsep i hi j hj
    rcases hij with hf|hg|hdg
    · exact hneq (hr.1 (mem_union_left _ hi) (mem_union_right _ hj) hf)
    · exact hneq (hr.2 (mem_union_left _ hi) (mem_union_right _ hj) hg)
    exact hnd hdg
  have hcov := Doble.fisica h hy hv (mem_powerset.mp ha) (mem_powerset.mp hb)
    (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (Conexas.amplia hc) (Conexas.amplia hk) hx
  have hlegal := mul_le_mul (Oblicuas.cota D V) (Oblicuas.cota D W)
    (abs_nonneg _) (by positivity)
  rw [← pow_add,← card_union_of_disjoint hd] at hlegal
  rw [Cola.cargo,hcov,abs_mul,abs_mul]
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul hlegal (hp hd hr) (abs_nonneg _) (by positivity)) (by positivity)).trans_eq ?_
  rw [show 4*Real.exp 1*X/(s:ℝ) = (2*Real.exp 1)*2*(X/s) by ring]
  simp only [mul_pow]
  ring

theorem suma (h : Cotas A D M P C K α) (hy : Symmetric D) (hY : 0 < Y) (hX : 0 < X)
    (hp : ∀ {V W : Finset (Sitio s)}, Disjoint V W → ejesLibres (V ∪ W) →
      |P (V ∪ W) - P V * P W| ≤ Y/s * (X/s)^(V ∪ W).card)
    (hl : 0 < L) (ht : 0 < t) (h3 : DesdeTres A D M ζ t L) :
    Puntual A D M ζ (max (4*Real.exp 1*X) t) (max Y L) := by
  intro v hv U hu hr H hh hn he hs
  by_cases hc : 3 ≤ H.card
  · refine (h3 v hv U hu hr H hh hc he hs).trans ?_
    gcongr <;> exact le_max_right _ _
  have h2 : H.card = 2 := by omega
  have hb := dos h hy hp hv hr.2.2.1 hh h2 he hs
  rw [h2,show 2-1=(1:ℕ) by decide,Nat.factorial_one,Nat.cast_one,one_mul,pow_one]
  refine hb.trans ?_
  have hn' : 0 ≤ (s:ℝ) := Nat.cast_nonneg s
  have hx' : 0 ≤ 4*Real.exp 1*X/s := by positivity
  exact mul_le_mul (div_le_div_of_nonneg_right (le_max_left Y L) hn')
    (pow_le_pow_left₀ hx' (div_le_div_of_nonneg_right (le_max_left _ t) hn') _)
    (pow_nonneg hx' _) (div_nonneg (hY.le.trans (le_max_left Y L)) hn')

end
end ReinasNexos.Tercera
