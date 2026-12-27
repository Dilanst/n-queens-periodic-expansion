import ReinasTerna.Triple
import ReinasTerna.Variacion

/-! El precio para tres componentes queda reducido a una variación de
covarianza. El resto del presupuesto sólo se pide desde cuatro. -/
namespace ReinasTerna.Pago
open Finset ReinasExtraccion ReinasEmpareja ReinasNexos
open ReinasEmpareja.Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {s : ℕ} {A T U V W : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
    {P : Finset (Sitio s) → ℝ} {L C σ K α : ℝ} {x : Sitio s}

open ReinasInserta ReinasRecorte Mezcla Variacion
variable {D : Sitio s → Sitio s → Prop} {v : Finset (Sitio s) → ℝ} {ζ X Y : ℝ}
    {H : Finset (Finset (Sitio s))}

theorem libre (hs : Familias.Separadas D H) (hu : U ∈ H) (hv : V ∈ H) (hne : U ≠ V)
    (he : ejesLibres (H.biUnion id)) :
    Disjoint U V ∧ ¬Factores.choque (Vecinos.incompatible D) U V := by
  have hh := hs U hu V hv hne
  refine ⟨disjoint_left.mpr fun i hi hj => (hh i hi i hj).1 rfl,?_⟩
  rintro ⟨i,hi,j,hj,ha⟩
  have hi' : i ∈ H.biUnion id := mem_biUnion.mpr ⟨U,hu,hi⟩
  have hj' : j ∈ H.biUnion id := mem_biUnion.mpr ⟨V,hv,hj⟩
  obtain ⟨hno,hd⟩ := hh i hi j hj
  rcases ha with hf|hg|hdg
  · exact hno (he.1 hi' hj' hf)
  · exact hno (he.2 hi' hj' hg)
  exact hd hdg

def Cambio (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (P : Finset (Sitio s) → ℝ) (ζ X Y : ℝ) : Prop :=
  ∀ U V W : Finset (Sitio s), U ≠ V → U ≠ W → V ≠ W →
    ({U,V,W} : Finset _) ⊆ Bosque.piezas D A → Familias.Separadas D {U,V,W} →
    U ∪ V ∪ W ∈ Radio.cortas A ζ → ejesLibres (U ∪ V ∪ W) →
    |cambio P U V W| ≤ (Y/s)^2 * (X/s)^(U ∪ V ∪ W).card

def Cuatro (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (ζ t Y : ℝ) : Prop :=
  ∀ v, Representa A D M v → ∀ S ∈ Radio.cortas A ζ, residual D S →
    ∀ H ⊆ Bosque.piezas D A, 4 ≤ H.card → H.biUnion id = S → Familias.Separadas D H →
      Cola.cargo v S ≤ ((H.card-1).factorial : ℝ) * (Y/s)^(H.card-1) * (t/s)^S.card

theorem reduce (h : Cotas A D M P C K α) (hy : Symmetric D) (l : Relativa.Ley M P L C)
    (hY : L ≤ Y) (hX : 32*C ≤ X) (hz : L*ζ ≤ 1) (hr : Cambio A D P ζ X Y)
    (h4 : Cuatro A D M ζ (4*Real.exp 1*X) Y) :
    Tercera.DesdeTres A D M ζ (4*Real.exp 1*X) Y := by
  intro v hv S hS hs H hh hn he hd
  by_cases ha : 4 ≤ H.card
  · exact h4 v hv S hS hs H hh ha he hd
  have h3 : H.card = 3 := by omega
  have hejes : ejesLibres (H.biUnion id) := by rw [he];exact hs.2.2.1
  obtain ⟨U,V,W,hUV,hUW,hVW,rfl⟩ := card_eq_three.mp h3
  have hu : U ∈ ({U,V,W} : Finset _) := by simp
  have hvm : V ∈ ({U,V,W} : Finset _) := by simp
  have hw : W ∈ ({U,V,W} : Finset _) := by simp
  obtain ⟨du,nu⟩ := libre hd hu hvm hUV hejes
  obtain ⟨dv,nv⟩ := libre hd hu hw hUW hejes
  obtain ⟨dw,nw⟩ := libre hd hvm hw hVW hejes
  have dis : Disjoint (U ∪ V) W := disjoint_union_left.mpr ⟨dv,dw⟩
  have eq : U ∪ V ∪ W = S := by simpa [union_assoc] using he
  rw [← eq] at hS hs ⊢
  obtain ⟨h₁,q₁,c₁⟩ := mem_filter.mp (hh hu)
  obtain ⟨h₂,q₂,c₂⟩ := mem_filter.mp (hh hvm)
  obtain ⟨h₃,q₃,c₃⟩ := mem_filter.mp (hh hw)
  have hi := Triple.fisica h hy hv (mem_powerset.mp h₁) (mem_powerset.mp h₂)
    (mem_powerset.mp h₃) (card_pos.mp (by omega)) (card_pos.mp (by omega)) (card_pos.mp (by omega))
    (Conexas.amplia c₁) (Conexas.amplia c₂) (Conexas.amplia c₃) nu nv nw
  have e := hs.2.2.1
  have hsmall : L*(U ∪ V ∪ W).card ≤ (s:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (mem_filter.mp hS).2.le l.pos.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hz
  have har := segunda l du dis.symm e hsmall
  have hp := l.pos
  have hc := l.techo
  have hbound : |tercera P U V W| ≤ 2*((Y/s)^2 * (X/s)^(U ∪ V ∪ W).card) := by
    rw [two_mul]
    have had : |tercera P U V W| ≤ |tercera P U V W - cambio P U V W| + |cambio P U V W| :=
      by simpa only [sub_add_cancel] using abs_add_le (tercera P U V W - cambio P U V W) (cambio P U V W)
    refine had.trans (add_le_add (har.trans ?_) (hr U V W hUV hUW hVW hh hd hS e))
    exact mul_le_mul (pow_le_pow_left₀ (by positivity)
      (div_le_div_of_nonneg_right hY (Nat.cast_nonneg s)) _)
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hX (Nat.cast_nonneg s)) _)
      (by positivity) (sq_nonneg _)
  have hlegal := mul_le_mul
    (mul_le_mul (Oblicuas.cota D U) (Oblicuas.cota D V) (abs_nonneg _) (by positivity))
    (Oblicuas.cota D W) (abs_nonneg _) (by positivity)
  rw [← pow_add,← pow_add,← card_union_of_disjoint du,← card_union_of_disjoint dis] at hlegal
  rw [Cola.cargo,hi,abs_mul,abs_mul,abs_mul,h3,
    show 3-1=(2:ℕ) by decide,show (Nat.factorial 2:ℝ) = 2 by norm_num [Nat.factorial]]
  refine (mul_le_mul_of_nonneg_left (mul_le_mul hlegal hbound (abs_nonneg _) (by positivity))
    (by positivity)).trans_eq ?_
  rw [show 4*Real.exp 1*X/(s:ℝ) = (2*Real.exp 1)*2*(X/s) by ring]
  simp only [mul_pow]
  ring

end
end ReinasTerna.Pago
