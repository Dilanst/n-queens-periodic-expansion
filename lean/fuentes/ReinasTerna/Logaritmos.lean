import ReinasTerna.Casillas
import ReinasTerna.Pares

/-! El precio sobre las componentes se comprueba en la función de
prescripciones de casillas. Sólo se piden diferencias desde tres casillas. -/
namespace ReinasTerna.Logaritmos
open Finset ReinasExtraccion ReinasEmpareja ReinasNexos
open ReinasEmpareja.Local (Sitio Cotas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {s : ℕ} {A T U V W : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
    {P : Finset (Sitio s) → ℝ} {L C σ K α : ℝ} {x : Sitio s}

open ReinasInserta ReinasRecorte Mezcla Presion
variable {D : Sitio s → Sitio s → Prop} {ζ a : ℝ} {u v : Fin s → ℝ}

/-- Criterio local en casillas. Ninguna actividad física ni partición entra aquí. -/
def Menores (A : Finset (Sitio s)) (P : Finset (Sitio s) → ℝ) (ζ a L : ℝ) : Prop :=
  ∀ T ⊆ A, ejesLibres T → (T.card:ℝ) < ζ*s → 3 ≤ T.card →
    |diferenciaActiva (fun S => Real.log (P S)) T| ≤
      a * (T.card.factorial:ℝ) * (L/s)^(T.card-1)

/-- Identificación para las familias de componentes desconectadas. -/
def Redes (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (P : Finset (Sitio s) → ℝ) (ζ : ℝ) : Prop :=
  ∀ w, Representa A D M w → ∀ U ∈ Radio.cortas A ζ, residual D U →
    ∀ H ⊆ Bosque.piezas D A, 3 ≤ H.card → H.biUnion id = U → Familias.Separadas D H →
      w U = diferenciaActiva (Oblicuas.legal D) U * (∏ V ∈ H, P V) * red P H

theorem fisica (h : Relativa.Ley M P L C) (eq : Escala.Equilibrio A C σ M u v)
    (ha : 3 ≤ a) (hz : 2*L*ζ ≤ 1) (hm : Menores A P ζ a L)
    (hr : Redes A D M P ζ) : Fisica A D M P ζ a (2*L) := by
  intro w hw S hS hs H hh hn he hd
  have hp := h.pos
  have ht := h.tam
  have hcard := (mem_filter.mp hS).2
  have hsub := (Factores.pertenece.mp (Radio.dentro A ζ hS)).2
  have hejes := hs.2.2.1
  have hsmall : 2*L*S.card < (s:ℝ) := by
    refine (mul_lt_mul_of_pos_left hcard (by positivity : 0 < 2*L)).trans_le ?_
    rw [← mul_assoc]
    exact mul_le_of_le_one_left ht.le hz
  have hlen : 0 < (S.card:ℝ) := by exact_mod_cast lt_of_lt_of_le (by decide : 0 < 4) hs.2.2.2
  have hden : 0 < 2*L*S.card := by positivity
  have hR : 1 ≤ (s:ℝ)/(2*L*S.card) := (one_le_div hden).mpr hsmall.le
  refine ⟨?_,hr w hw S hS hs H hh hn he hd,?_⟩
  · intro J hJ
    have hj : J.biUnion id ⊆ S := by
      rw [← he]
      intro x hx
      obtain ⟨V,hv,hx'⟩ := mem_biUnion.mp hx
      exact mem_biUnion.mpr ⟨V,hJ hv,hx'⟩
    have hlt := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hj) :
      ((J.biUnion id).card:ℝ) ≤ S.card) hp.le
    exact Relativa.enMascara h (DosGrupos.restringe hejes hj)
      (by linarith only [hlt,hsmall,ht]) (hj.trans hsub) eq
  have hg := Casillas.agrupa hd hR (fun T => Real.log (P T))
  rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
    (fun i j => Classical.propDecidable (i = j)) (inferInstance : DecidableEq (Sitio s))] at hg
  rw [he] at hg
  change Palabras.costo (Casillas.enlaces H) ((s:ℝ)/(2*L*S.card)) (fun J => Real.log (P (J.biUnion id))) ≤ _
  refine hg.trans (Casillas.factorial (by linarith : 0 ≤ a)
    (by positivity : 0 ≤ L/s) hR ?_ ?_)
  · apply le_of_eq
    field_simp
    <;> ring
  intro T ht' h2
  have hb := DosGrupos.restringe hejes ht'
  have hq : (T.card:ℝ) ≤ S.card := Nat.cast_le.mpr (card_le_card ht')
  by_cases h3 : 3 ≤ T.card
  · exact hm T (ht'.trans hsub) hb (hq.trans_lt hcard) h3
  have h₂ := Pares.dos h eq (ht'.trans hsub) hb
    ((mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 2*L)).trans hsmall.le) (by omega)
  refine h₂.trans ?_
  rw [show T.card = 2 by omega,show 2-1=(1:ℕ) by decide,pow_one,
    show (Nat.factorial 2:ℝ) = 2 by norm_num [Nat.factorial]]
  exact mul_le_mul_of_nonneg_right (by linarith only [ha]) (by positivity)

theorem precio (h : Relativa.Ley M P L C) (eq : Escala.Equilibrio A C σ M u v)
    (hc : Cotas A D M P C K α) (hk : 0 < K)
    (ha : 3 ≤ a) (hz : 2*L*ζ ≤ 1) (hm : Menores A P ζ a L)
    (hr : Redes A D M P ζ) :
    Tercera.DesdeTres A D M ζ (Polimeros.escala K 1 * Real.exp (a+1)) (2*L) :=
  Presion.puntual hc hk (mul_pos (by norm_num) h.pos) hz (fisica h eq ha hz hm hr)

end
end ReinasTerna.Logaritmos
