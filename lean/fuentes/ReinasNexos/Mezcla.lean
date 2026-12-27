import ReinasNexos.Conexas
import ReinasNexos.Radio
import ReinasNexos.Aisladas
import ReinasNexos.Escala

namespace ReinasNexos.Mezcla
open Finset ReinasInserta ReinasRecorte ReinasEmpareja ReinasExtraccion
open Oblicuas (legal libre)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 1800


open Factores Cola Radio
open Local (Sitio Cotas)
open Vecinos (incompatible)

variable {s : ℕ} {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
  {M : Fin s → Fin s → ℝ} {P v : Finset (Sitio s) → ℝ}
  {ζ C K α : ℝ}

def reserva (ζ : ℝ) := min (1/8) (ζ/16)

def residual (D : Sitio s → Sitio s → Prop) (T : Finset (Sitio s)) : Prop :=
  ¬Bosque.conexa D T ∧ Aisladas.cubierta D T ∧ ejesLibres T ∧ 4 ≤ T.card

def Representa (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (v : Finset (Sitio s) → ℝ) :=
  ∀ S ⊆ A, valor (incompatible D) v (lista A) S = activaMenor M (legal D) S

def Carga (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (ζ : ℝ) :=
  ∀ v, Representa A D M v → ∀ j ∈ A,
    (∑ T ∈ cortas A ζ with j ∈ T ∧ residual D T, cargo v T) ≤ (reserva ζ / 2)/s

theorem hay (h : Cotas A D M P C K α) (hy : Symmetric D) :
    ∃ v, Representa A D M v :=
  Factores.exacta A (Vecinos.simetria hy) (fun _ => Or.inl rfl)
    (h.activacion (legal D) (Oblicuas.vacio D)).1

/-- La hipótesis posterior sobre v se comprueba en una única familia
de coeficientes en las caras no vacías. -/
theorem determina {κ : Type} {D : κ → κ → Prop} {A : Finset κ}
    {f v w : Finset κ → ℝ} (hy : Symmetric D) (hr : Reflexive D)
    (hv : ∀ S ⊆ A, valor D v (lista A) S = f S)
    (hw : ∀ S ⊆ A, valor D w (lista A) S = f S) :
    ∀ U ∈ lista A, v U = w U := by
  intro U
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    intro hU
    obtain ⟨hp,ha⟩ := pertenece.mp hU
    have hi : lista U ⊆ lista A := by
      intro S hs
      obtain ⟨he,hs'⟩ := pertenece.mp hs
      exact pertenece.mpr ⟨he,hs'.trans ha⟩
    have h₁ := restringe D v hi (fun _ h => (pertenece.mp h).1)
    have h₂ := restringe D w hi (fun _ h => (pertenece.mp h).1)
    have he := h₁.symm.trans ((hv U ha).trans ((hw U ha).symm.trans h₂))
    rw [cabeza hy hr v hp,cabeza hy hr w hp] at he
    have eq : valor D v ((lista U).erase U) U =
        valor D w ((lista U).erase U) U := by
      unfold valor Gas.Z
      refine sum_congr rfl fun T ht => congrArg (fun z : ℝ => legal (choque D) T * z) ?_
      refine prod_congr rfl fun B hb => ?_
      obtain ⟨hne,hm⟩ := mem_erase.mp (mem_powerset.mp ht hb)
      have hbw := ih B (Finset.ssubset_iff_subset_ne.mpr ⟨(pertenece.mp hm).2,hne⟩) (hi hm)
      unfold mon
      rw [hbw]
    rw [eq] at he
    exact add_left_cancel he

theorem unica {w : Finset (Sitio s) → ℝ} (hy : Symmetric D)
    (hv : Representa A D M v) (hw : Representa A D M w) :
    ∀ U ∈ lista A, v U = w U := by
  exact determina (Vecinos.simetria hy) (fun _ => Or.inl rfl) hv hw

theorem reparte (h : Cotas A D M P C K α) (hy : Symmetric D)
    (hf : Representa A D M v) (j : Sitio s) :
    (∑ T ∈ cortas A ζ with j ∈ T, cargo v T) =
    (∑ T ∈ cortas A ζ with j ∈ T ∧ Bosque.conexa D T, cargo v T) +
    (∑ T ∈ cortas A ζ with j ∈ T ∧ residual D T, cargo v T) := by
  simp only [sum_filter]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun T ht => ?_
  by_cases hj : j ∈ T
  · by_cases hc : Bosque.conexa D T
    · simp [hj,hc,residual]
    by_cases hv : v T = 0
    · simp [cargo,hv]
    have hT := (pertenece.mp (dentro A ζ ht)).2
    have ha := Aisladas.fisica h hy hf hT hv
    have hr : residual D T :=
      ⟨hc,ha,Aisladas.ejes h hf hT hv,Aisladas.minimo hy ha hc⟩
    simp [hj,hc,hr]
  simp [hj]

def Pequena (K ζ α : ℝ) :=
  α ≤ 1 ∧ Real.exp (4*α*Polimeros.escala K 1) ≤ 2 ∧
    8*α*(Polimeros.escala K 1)^2 ≤ reserva ζ/2

theorem umbral (hk : 0 < K) (hz : 0 < ζ) :
    ∃ a : ℝ, 0 < a ∧ ∀ α, α ≤ a → Pequena K ζ α := by
  let t := Polimeros.escala K 1
  have ht : 0 < t := by unfold t Polimeros.escala; positivity
  have hr : 0 < reserva ζ := lt_min (by norm_num) (by positivity)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min 1 (min (Real.log 2/(4*t)) ((reserva ζ/2)/(8*t^2))),
    lt_min zero_lt_one (lt_min (by positivity) (by positivity)),?_⟩
  intro α ha
  obtain ⟨ha₁,ha₂⟩ := le_min_iff.mp ha
  obtain ⟨he,hh⟩ := le_min_iff.mp ha₂
  refine ⟨ha₁,?_,?_⟩
  · rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    change 4*α*t ≤ _
    linarith [(le_div_iff₀ (by positivity : 0 < 4*t)).mp he]
  change 8*α*t^2 ≤ _
  linarith [(le_div_iff₀ (by positivity : 0 < 8*t^2)).mp hh]

theorem transfiere (h : Cotas A D M P C K α) (hy : Symmetric D)
    (hz : 0 < ζ) (hn : 8 ≤ ζ*s) (hp : Pequena K ζ α) (hc : Carga A D M ζ) :
    (∀ S ⊆ A, 0 < Larga.prefijo ζ s (activaMenor M (legal D)) S) ∧
    normaSitios A (fun S => Real.log
      (Larga.prefijo ζ s (activaMenor M (legal D)) S)) ≤ ζ*s/4 := by
  obtain ⟨v,hv⟩ := hay h hy
  have hs : 0 < (s:ℝ) := pos_of_mul_pos_right (by linarith : 0 < ζ*s) hz.le
  have hr : 0 < reserva ζ := lt_min (by norm_num) (by positivity)
  have h₁ : 8*reserva ζ ≤ 1 := by unfold reserva; linarith [min_le_left (1/8:ℝ) (ζ/16)]
  have h₂ : 16*reserva ζ ≤ ζ := by unfold reserva; linarith [min_le_right (1/8:ℝ) (ζ/16)]
  refine Radio.prefijo hs hp.1 hr.le h₁ hn h₂ h.grado hy hv ?_
  intro j hj
  rw [reparte h hy hv j]
  refine (add_le_add (Conexas.porRaiz h hv (dentro A ζ) hp.2.1 hj) (hc v hv j hj)).trans ?_
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by linarith [hp.2.2]) hs.le

/-- Una cota puntual sobre la actividad basta. El número de maneras de
elegir y ordenar los grupos se absorbe sin pedir otra cota del logaritmo. -/
def Puntual (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (ζ t L : ℝ) : Prop :=
  ∀ v, Representa A D M v → ∀ U ∈ cortas A ζ, residual D U →
    ∀ H ⊆ Bosque.piezas D A, 2 ≤ H.card → H.biUnion id = U → Familias.Separadas D H →
      cargo v U ≤ (((H.card-1).factorial : ℕ) : ℝ) * (L/s)^(H.card-1) * (t/s)^U.card

def RadioF (ζ t L α : ℝ) :=
  Real.exp (4*α*t) ≤ 2 ∧ L*(8*α*t^2) ≤ 1/2 ∧ 8*α*t^2 ≤ reserva ζ/2

theorem radioF {t L : ℝ} (ht : 0 < t) (hL : 0 < L) (hz : 0 < ζ) :
    ∃ a : ℝ, 0 < a ∧ ∀ α, α ≤ a → RadioF ζ t L α := by
  have hr : 0 < reserva ζ := lt_min (by norm_num) (by positivity)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨min (Real.log 2/(4*t)) (min ((1/2)/(8*L*t^2)) ((reserva ζ/2)/(8*t^2))),
    lt_min (by positivity) (lt_min (by positivity) (by positivity)),?_⟩
  intro α ha
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₂
  refine ⟨?_,?_,?_⟩
  · rw [← Real.le_log_iff_exp_le (by norm_num : (0:ℝ)<2)]
    linarith [(le_div_iff₀ (by positivity : 0 < 4*t)).mp h₁]
  · linarith [(le_div_iff₀ (by positivity : 0 < 8*L*t^2)).mp h₃]
  · linarith [(le_div_iff₀ (by positivity : 0 < 8*t^2)).mp h₄]

theorem agrega {t L : ℝ} (h : Cotas A D M P C K α) (hy : Symmetric D) (ha : 0 ≤ α)
    (ht : 0 < t) (hL : 0 < L) (hR : RadioF ζ t L α) (hu : Puntual A D M ζ t L) :
    Carga A D M ζ := by
  intro v hv j hj
  refine le_trans ?_ (div_le_div_of_nonneg_right hR.2.2 (Nat.cast_nonneg s))
  refine Familias.porRaiz h ha ht.le hL.le hR.1 hR.2.1 hj ?_
  intro U hx
  obtain ⟨hx',hj',hr⟩ := mem_filter.mp hx
  obtain ⟨H,hH,hn,he,hs⟩ := Familias.descompone hy (pertenece.mp (dentro A ζ hx')).2 hr.2.1 hr.1
  refine ⟨hj',H,hH,hn,he,?_⟩
  rw [Familias.precio_union hs he t L]
  exact hu v hv U hx' hr H hH hn he hs

end
end ReinasNexos.Mezcla
