import ReinasNexos
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum

/-! Paso de las diferencias de logaritmos en casillas a las diferencias
en bloques. La agrupación no cobra dos veces el soporte de una palabra. -/
namespace ReinasTerna.Casillas
open Finset ReinasInserta ReinasRecorte ReinasNexos
open scoped Classical
noncomputable section
set_option maxHeartbeats 2900000

variable {κ ι : Type} {A : Finset κ} {Γ : Finset (Finset ι)} {R : ℝ}

def enlaces (A : Finset κ) := A.powerset.filter fun T => 2 ≤ T.card

theorem comprime (A : Finset κ) (r : κ → ι) (G : Finset κ → ℝ)
    (hg : ∀ I ∈ Γ, 2 ≤ I.card) (hr : 1 ≤ R) :
    Palabras.costo Γ R (porFilas A r G) ≤ Palabras.costo (enlaces A) R G := by
  have he : porFilas A r G = Palabras.serie A.powerset (fun T => T.image r)
      (diferenciaActiva G) := funext fun Y => porFilasEq A r G Y
  have hp := zero_le_one.trans hr
  rw [he]
  unfold Palabras.costo
  calc
    _ ≤ ∑ I ∈ Γ, ∑ T ∈ A.powerset,
        if T.image r = I then |diferenciaActiva G T| * R^(T.card-1) else 0 := by
      refine sum_le_sum fun I _ => ?_
      rw [Palabras.letra]
      refine (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      rw [sum_mul]
      refine sum_le_sum fun T _ => ?_
      by_cases ht : T.image r = I
      · subst I
        simp only [if_true]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr
          (Nat.sub_le_sub_right card_image_le 1)) (abs_nonneg _)
      simp [ht]
    _ ≤ _ := by
      rw [sum_comm]
      unfold enlaces
      rw [sum_filter]
      refine sum_le_sum fun T _ => ?_
      rw [sum_ite_eq]
      by_cases ht : T.image r ∈ Γ
      · rw [if_pos ht,if_pos ((hg _ ht).trans card_image_le)]
      rw [if_neg ht]
      split <;> positivity

theorem etiqueta {H : Finset (Finset κ)} {D : κ → κ → Prop}
    (hd : Familias.Separadas D H) :
    ∃ r : κ → Finset κ, ∀ J ⊆ H, (H.biUnion id).filter (fun x => r x ∈ J) = J.biUnion id := by
  have sel (x : κ) : ∃ S : Finset κ, ∀ V ∈ H, x ∈ V → S = V := by
    by_cases h : ∃ S ∈ H, x ∈ S
    · obtain ⟨S,hS,hx⟩ := h
      refine ⟨S,?_⟩
      intro V hv hV
      exact Classical.byContradiction fun hn => (hd S hS V hv hn x hx x hV).1 rfl
    exact ⟨∅,fun V hv hx => (h ⟨V,hv,hx⟩).elim⟩
  choose r hr using sel
  refine ⟨r,?_⟩
  intro J hj
  ext x
  constructor
  · intro hx
    obtain ⟨hu,hh⟩ := mem_filter.mp hx
    obtain ⟨S,hs,hx⟩ := mem_biUnion.mp hu
    rw [hr x S hs hx] at hh
    exact mem_biUnion.mpr ⟨S,hh,hx⟩
  intro hx
  obtain ⟨S,hs,hx⟩ := mem_biUnion.mp hx
  exact mem_filter.mpr ⟨mem_biUnion.mpr ⟨S,hj hs,hx⟩,(hr x S (hj hs) hx).symm ▸ hs⟩

theorem agrupa {H : Finset (Finset κ)} {D : κ → κ → Prop}
    (hd : Familias.Separadas D H) (hr : 1 ≤ R) (G : Finset κ → ℝ) :
    Palabras.costo (enlaces H) R (fun J => G (J.biUnion id)) ≤
    Palabras.costo (enlaces (H.biUnion id)) R G := by
  obtain ⟨r,he⟩ := etiqueta hd
  refine le_trans ?_ (comprime (H.biUnion id) r G (Γ:=enlaces H)
    (fun _ hi => (mem_filter.mp hi).2) hr)
  apply le_of_eq
  apply sum_congr rfl
  intro I hi
  have hh : I ⊆ H := mem_powerset.mp (mem_filter.mp hi).1
  have hdiff : diferenciaActiva (fun J => G (J.biUnion id)) I =
      diferenciaActiva (porFilas (H.biUnion id) r G) I := by
    refine sum_congr rfl fun J hj => ?_
    unfold porFilas
    refine congrArg (fun S => (-1:ℝ)^(I.card-J.card) * G S) ?_
    have e := he J ((mem_powerset.mp hj).trans hh)
    ext x
    have hv := Finset.ext_iff.mp e x
    simp only [mem_filter] at hv ⊢
    exact hv.symm
  rw [hdiff]

theorem geometrica (n : ℕ) :
    (∑ j ∈ range (n+1), if 2 ≤ j then (1/2:ℝ)^(j-1) else 0) + (1/2:ℝ)^(n-1) ≤ 1 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,Nat.add_sub_cancel]
    by_cases hn : 2 ≤ n+1
    · rw [if_pos hn]
      have hpow : (1/2:ℝ)^n = (1/2:ℝ)^(n-1) * (1/2) := by
        rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
      linarith only [ih,hpow]
    have hz : n = 0 := by omega
    subst n
    norm_num

/-- Se puede pedir una sola cota por subconjunto de casillas.
El coste del cambio a todos los grupos es un factor dos en el radio. -/
theorem factorial {a b : ℝ} {G : Finset κ → ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hr : 1 ≤ R) (hsmall : (A.card:ℝ)*b*R ≤ 1/2)
    (hg : ∀ T ⊆ A, 2 ≤ T.card →
      |diferenciaActiva G T| ≤ a * (T.card.factorial:ℝ) * b^(T.card-1)) :
    Palabras.costo (enlaces A) R G ≤ a*A.card := by
  have hp := zero_le_one.trans hr
  let f (j : ℕ) : ℝ := if 2 ≤ j then a*(j.factorial:ℝ) * b^(j-1)*R^(j-1) else 0
  calc
    _ ≤ ∑ T ∈ A.powerset, f T.card := by
      unfold Palabras.costo enlaces
      rw [sum_filter]
      refine sum_le_sum fun T ht => ?_
      unfold f
      split
      · exact mul_le_mul_of_nonneg_right (hg T (mem_powerset.mp ht) (by assumption)) (by positivity)
      exact le_rfl
    _ = ∑ j ∈ range (A.card+1), (A.card.choose j:ℝ) * f j := by
      rw [sum_powerset_apply_card]
      simp only [nsmul_eq_mul]
    _ ≤ ∑ j ∈ range (A.card+1), (a*A.card) *
        (if 2 ≤ j then (1/2:ℝ)^(j-1) else 0) := by
      refine sum_le_sum fun j _ => ?_
      unfold f
      by_cases hj : 2 ≤ j
      · rw [if_pos hj,if_pos hj]
        have hf : 0 < (j.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos j
        have hh := (le_div_iff₀ hf).mp (Nat.choose_le_pow_div (α:=ℝ) j A.card)
        calc
          _ = ((A.card.choose j:ℝ) * j.factorial) * (a * (b*R)^(j-1)) := by rw [mul_pow]; ring
          _ ≤ (A.card:ℝ)^j * (a * (b*R)^(j-1)) :=
            mul_le_mul_of_nonneg_right hh (by positivity)
          _ = a*A.card * ((A.card:ℝ)*b*R)^(j-1) := by
            have hq : (A.card:ℝ)^j = (A.card:ℝ)^(j-1)*A.card :=
              by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ j)]
            rw [hq,mul_pow (↑A.card * b) R,mul_pow (↑A.card) b]
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hsmall _) (by positivity)
      simp [hj]
    _ ≤ _ := by
      rw [← mul_sum]
      apply mul_le_of_le_one_right (by positivity)
      exact (le_add_of_nonneg_right (by positivity : 0 ≤ (1/2:ℝ)^(A.card-1))).trans (geometrica _)

end
end ReinasTerna.Casillas
