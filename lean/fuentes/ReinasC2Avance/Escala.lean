import ReinasC2Paso

/-! Una única elección de carga, posterior a la elección del grado y del
radio. Las constantes escalares se fijan antes de conocer la máscara. -/
namespace ReinasC2Avance.Escala
open Filter ReinasC2Paso ReinasCierreDos ReinasUnion
open ReinasC2Paso.Aplicacion
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 3500

def Bajo (P : ℝ → ℕ → Prop) : Prop :=
  ∃ t : ℝ, 0 < t ∧ ∀ α : ℝ, 0 < α → α ≤ t → ∀ᶠ s : ℕ in atTop, P α s

theorem junta {P Q : ℝ → ℕ → Prop} (hp : Bajo P) (hq : Bajo Q) :
    Bajo (fun α s => P α s ∧ Q α s) := by
  obtain ⟨p,pp,hp⟩ := hp
  obtain ⟨q,pq,hq⟩ := hq
  refine ⟨min p q,lt_min pp pq,?_⟩
  intro α hα ha
  exact (hp α hα (le_min_iff.mp ha).1).and (hq α hα (le_min_iff.mp ha).2)

theorem afin (u v : ℝ) {r : ℝ} (hr : 0 < r) :
    Bajo (fun α s => v + u*α*s ≤ r*s) := by
  refine ⟨r/(2*(|u|+1)),by positivity,?_⟩
  intro α hα ha
  have hu : u*α ≤ r/2 := by
    have h := (le_div_iff₀ (by positivity : 0 < 2*(|u|+1))).mp ha
    linarith only [h, hα, mul_le_mul_of_nonneg_right (le_abs_self u) hα.le]
  obtain ⟨s₀,hs⟩ := exists_nat_gt (2*v/r)
  filter_upwards [eventually_ge_atTop s₀] with s h
  have hh := (div_lt_iff₀ hr).mp (hs.trans_le (Nat.cast_le.mpr h))
  linarith only [hh,mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) s)]

def canon (a C : ℝ) := 4 * Arbol.escala a ^ 2 * C

theorem recta (a C α : ℝ) (s : ℕ) :
    Paso.gasto s (α*C) a = canon a C * α * s := by
  unfold Paso.gasto canon
  ring

def tasa (κ : ℝ) := Real.log 2 * κ / 2
def grado (κ : ℝ) (s : ℕ) := ⌊κ*s⌋₊

theorem tasaPos {κ : ℝ} (hk : 0 < κ) : 0 < tasa κ := by
  have : 0 < Real.log 2 := Real.log_pos (by norm_num)
  unfold tasa
  positivity

/-- La pérdida del redondeo se absorbe con el primer índice omitido. -/
theorem geometrica (κ : ℝ) (s : ℕ) :
    (1/2:ℝ)^(grado κ s+1) * Real.exp (tasa κ*s) ≤ Real.exp (-(tasa κ)*s) := by
  have hlog := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hp : κ*(s:ℝ) < (grado κ s : ℝ) + 1 := Nat.lt_floor_add_one _
  have ht : Real.exp (-Real.log 2) = (1/2:ℝ) := by
    rw [Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 2),one_div]
  rw [← ht, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
  push_cast
  unfold tasa
  linarith only [mul_lt_mul_of_pos_left hp hlog]

theorem mitad {z x : ℝ} (h : x+1 ≤ z) : Real.exp x ≤ Real.exp z / 2 := by
  have he : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
  rw [le_div_iff₀ (by norm_num : (0:ℝ) < 2)]
  exact (mul_le_mul_of_nonneg_left he (Real.exp_pos x).le).trans
    (by rw [← Real.exp_add];exact Real.exp_le_exp.mpr h)

structure Datos where
  L : ℝ
  D : ℝ
  c : ℝ
  hL : 0 ≤ L

/-- kappa es una fracción del tamaño, fijada antes de la carga. -/
structure Apto (C : ℝ) (R : Datos) (κ a γ u α : ℝ) (s : ℕ) : Prop where
  pos : 0 < s
  campo : R.L/s*(1+2*masa s (α*C)) ≤ 1
  contra : R.L/s*Campo.pendiente (masa s (α*C)) ≤ 1/2
  taylor : 4*Real.exp (R.D+R.c+1)^2 * (exponente s (α*C) + grado κ s) ≤ s
  momento : 36*Real.exp (R.D+R.c+1)^2 * (exponente s (α*C) + 1) ≤ s
  pago : 1 + 4*masa s (α*C) - cola s (α*C) u ≤ min a (min γ (tasa κ)) * s

/-- Primero la escala de Taylor. Luego el radio, el corte de borrados
y los dos exponentes. Sólo al final se exige carga pequeña. -/
theorem elige (C : ℝ) (R : Datos) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ κ : ℝ, 0 < κ → κ ≤ δ →
    ∀ a γ u : ℝ, 0 < a → 0 < γ → Bajo (Apto C R κ a γ u) := by
  obtain ⟨δ,hδ,hT⟩ := Paso.elige (R.D+R.c)
  refine ⟨δ,hδ,?_⟩
  intro κ hk hk' a γ u ha hg
  let q := canon (4+1) C
  have h₁ := afin (2*R.L*q) R.L (show (0:ℝ) < 1 by norm_num)
  have h₂ := afin (R.L*2*Real.exp 1*4*Real.exp 2*q) (R.L*2*Real.exp 1)
    (show (0:ℝ) < 1/2 by norm_num)
  have h₃ := afin (4*Real.exp 2*q) 1 hδ
  have h₄ := afin (4*q + canon (1+u) C + 2*canon (1+1) C) 3
    (lt_min ha (lt_min hg (tasaPos hk)))
  obtain ⟨t,ht,hh⟩ := junta h₁ (junta h₂ (junta h₃ h₄))
  refine ⟨t,ht,?_⟩
  intro α hα hα'
  filter_upwards [hh α hα hα',eventually_gt_atTop (0:ℕ)] with s hs hs'
  obtain ⟨j₁,j₂,j₃,j₄⟩ := hs
  have hm : 0 < (s:ℝ) := Nat.cast_pos.mpr hs'
  have eq : masa s (α*C) = q*α*s := recta _ _ _ _
  have j : exponente s (α*C) + 1 ≤ δ*s := by
    unfold exponente
    rw [eq]
    linarith only [j₃]
  have hp : (grado κ s:ℝ) ≤ δ*s := (Nat.floor_le (by positivity : 0 ≤ κ*(s:ℝ))).trans
    (mul_le_mul_of_nonneg_right hk' hm.le)
  obtain ⟨t₁,t₂⟩ := hT _ _ hm j _ hp
  refine ⟨hs',?_,?_,t₁,t₂,?_⟩
  · rw [eq,div_mul_eq_mul_div,div_le_iff₀ hm]
    linarith only [j₁]
  · unfold Campo.pendiente
    rw [eq,div_mul_eq_mul_div,div_le_iff₀ hm]
    linarith only [j₂]
  · unfold cola
    rw [eq,recta,recta]
    linarith only [j₄]

end
end ReinasC2Avance.Escala
