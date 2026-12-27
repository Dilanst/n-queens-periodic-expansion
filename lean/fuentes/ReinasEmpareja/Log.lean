import ReinasEmpareja.Recorte

/-! Paso del recorte de la masa de las oblicuas a la norma del logaritmo
en una máscara. Se separa la cara vacía antes de estimar la perturbación. -/
namespace ReinasEmpareja.Log
open Finset ReinasInserta ReinasRecorte ReinasExtraccion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {κ : Type} {s m : ℕ} {q δ : ℝ}

theorem sinConstante {f : Finset κ → ℝ} (hf : f ∅ = 1) (A : Finset κ) :
    normaSitios A (fun S => f S - 1) + 1 = normaSitios A f := by
  have he : (∅ : Finset κ) ∈ A.powerset := mem_powerset.mpr (empty_subset _)
  have hz (T : Finset κ) (ht : T ≠ ∅) :
      diferenciaActiva (fun _ => (1:ℝ)) T = 0 := by
    simpa [ht,Ne.symm ht] using diferenciaZeta (W:=T) (T:=∅) 1
  let g := fun S => f S - 1
  have hd (T : Finset κ) (ht : T ≠ ∅) : diferenciaActiva g T = diferenciaActiva f T := by
    calc
      _ = diferenciaActiva f T - diferenciaActiva (fun _ => (1:ℝ)) T := by
        simp only [g,diferenciaActiva,mul_sub,sum_sub_distrib]
      _ = _ := by rw [hz T ht,sub_zero]
  have hg : diferenciaActiva g ∅ = 0 := by simp [g,diferenciaActiva,hf]
  have ho : diferenciaActiva f ∅ = 1 := by simp [diferenciaActiva,hf]
  change normaSitios A g + 1 = _
  unfold normaSitios
  rw [← sum_erase_add _ (fun T : Finset κ => (2:ℝ)^T.card * |diferenciaActiva g T|) he,
      ← sum_erase_add _ (fun T : Finset κ => (2:ℝ)^T.card * |diferenciaActiva f T|) he,
      hg,ho,abs_zero,mul_zero,add_zero,abs_one,card_empty,pow_zero,one_mul]
  apply congrArg (· + 1)
  exact sum_congr rfl fun T ht => by rw [hd T (mem_erase.mp ht).1]

variable {M : Fin s → Fin s → ℝ} {A : Finset (Fin s × Fin s)}
  (D : Fin s × Fin s → Fin s × Fin s → Prop)

theorem vacio (hm : perHoja M ≠ 0) : activaMenor M (Oblicuas.legal D) ∅ = 1 := by
  simp only [activaMenor,filter_empty,Oblicuas.vacio,mul_one]
  exact div_self hm

/-- La misma cota puntual sirve para la suma completa y para la cola. -/
theorem coeficiente (hp : ∀ T ⊆ A, |pIncluye M T| ≤ q^T.card) :
    ∀ T ⊆ A, |diferenciaActiva (activaMenor M (Oblicuas.legal D)) T| ≤
      q^T.card * |diferenciaActiva (Oblicuas.legal D) T| := by
  intro T ht
  rw [diferenciaMenor,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (hp T ht) (abs_nonneg _)

theorem mayorante (hp : ∀ T ⊆ A, |pIncluye M T| ≤ q^T.card) :
    normaSitios A (activaMenor M (Oblicuas.legal D)) ≤ Recorte.masa D (2*q) A := by
  unfold normaSitios Recorte.masa
  refine sum_le_sum fun T ht => ?_
  rw [mul_pow,mul_assoc]
  exact mul_le_mul_of_nonneg_left (coeficiente D hp T (mem_powerset.mp ht)) (by positivity)

theorem teorema (hm : perHoja M ≠ 0) (_hq : 0 ≤ q)
    (hp : ∀ T ⊆ A, |pIncluye M T| ≤ q^T.card) :
    normaSitios A (fun S => activaMenor M (Oblicuas.legal D) S - 1) ≤
      Recorte.masa D (2*q) A - 1 := by
  rw [le_sub_iff_add_le,sinConstante (vacio D hm)]
  exact mayorante D hp

theorem positivo (hm : perHoja M ≠ 0) (hq : 0 ≤ q)
    (hp : ∀ T ⊆ A, |pIncluye M T| ≤ q^T.card)
    (h : Recorte.masa D (2*q) A ≤ 1 + δ) (hδ : δ ≤ 1/2) :
    (∀ S ⊆ A, 0 < activaMenor M (Oblicuas.legal D) S) ∧
      normaSitios A (fun S => Real.log (activaMenor M (Oblicuas.legal D) S)) ≤ 2*δ := by
  let Z := activaMenor M (Oblicuas.legal D)
  have hb : normaSitios A (fun S => Z S - 1) ≤ δ :=
    (teorema D hm hq hp).trans (by linarith only [h])
  constructor
  · intro S hS
    change 0 < Z S
    have hl := (abs_le.mp ((evaluaSitios (fun S => Z S - 1) hS).trans (hb.trans hδ))).1
    linarith only [hl]
  · have he (S : Finset (Fin s × Fin s)) : 1 + (Z S - 1) = Z S := by ring
    simpa only [he] using normaSitios_log hb hδ

theorem carga (hm : perHoja M ≠ 0) (hq : 0 ≤ q)
    (hp : ∀ T ⊆ A, |pIncluye M T| ≤ q^T.card)
    (h : Recorte.masa D (2*q) A ≤ 1 + δ) (hδ : δ ≤ 1/2) (hm' : 0 < m) :
    Carga A (activaMenor M (Oblicuas.legal D)) m (2*δ+1) := by
  obtain ⟨hz,hb⟩ := positivo D hm hq hp h hδ
  exact ReinasRamas.Perdidas.desdeNorma hm' hz hb le_rfl

end
end ReinasEmpareja.Log
