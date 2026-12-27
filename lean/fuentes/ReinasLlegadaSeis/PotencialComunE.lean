import ReinasLlegadaSeis.PotencialComunD

/-!
# Potencial común · Parte E. Valor en las banderas y constante del permanente

En una bandera las masas del margen son reales y son las equilibradas de la cara (`pcBandera`), con potenciales
de línea x − log u, x − log v y x. La constante log(s!/sˢ) − log per M es O(s²) (`pcPermanente`).
-/

namespace ReinasLlegadaSeis
open Finset Metric Filter ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasC2Cierre ReinasFisica
open ReinasMascara (cuatro cardCuatro)
open ReinasEnergia (idD idA)
open ReinasC2Fisica
open ReinasRefina (ejesF ejesC)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {M : Fin s → Fin s → ℝ}
  {x : Mascaras.Estado n s} {C σ : ℝ} {u v : Fin s → ℝ} {Y : Finset (Fin s)}

theorem pcCelda (e : Fin s × Fin s) : Cara.celda R G Y e.1 e.2 =
    pcAtomo R G (if e.1 ∈ Y then .inl (.inr e) else .inl (.inl e)) := by
  unfold Cara.celda
  split_ifs <;> rfl

/-- Peso de cada átomo en la cara Y. -/
def pcPesoTipo (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) : Mascaras.Tipo n s → ℝ
  | .inl (.inl e) => if e ∈ A ∧ e.1 ∉ Y then 1 else 0
  | .inl (.inr e) => if e ∈ A ∧ e.1 ∈ Y then 1 else 0
  | .inr _ => 1

theorem pcPesoCara (hR : Function.Injective R) (hG : Function.Injective G) (t : Mascaras.Tipo n s) :
    pesoCara R G A Y (pcAtomo R G t) = pcPesoTipo A Y t := by
  have hi := pcAtomoInj hR hG
  have hobl (k : ℕ) (hk : k ∈ Cara.oblicuas n) : ∃ a : Mascaras.Ob n, pcAtomo R G (.inr a) = {k} := by
    have h : ({k} : Finset ℕ) ∈ fibrasFila (catalogoCara R G) (Cara.lineas R G) := by
      have hkL : k ∈ Cara.lineas R G := (Cara.ejes k).mpr (.inr (.inr hk))
      have hk' := mem_Ico.mp hk
      exact mem_filter.mpr ⟨enCatalogo.mpr (.inl (ReinasTrayecto.memAtomo.mpr
        ⟨singleton_subset_iff.mpr hkL,.inr ⟨k,hk'.1,hk'.2,rfl⟩⟩)),singleton_subset_iff.mpr hkL⟩
    rw [pcFibras,mem_image] at h
    obtain ⟨(e|e)|a,_,h⟩ := h
    · have h' : (R e.1).val ∈ ({k} : Finset ℕ) := by rw [← h]; simp [pcAtomo]
      have := (R e.1).isLt
      have := (mem_Ico.mp hk).1
      rw [mem_singleton] at h'
      omega
    · have h' := cardCuatro (R e.1) (G e.2)
      rw [show cuatro (R e.1) (G e.2) = {k} from h,card_singleton] at h'
      omega
    · exact ⟨a,h⟩
  unfold pesoCara
  rcases t with (e|e)|k
  · change _ = if e ∈ A ∧ e.1 ∉ Y then (1:ℝ) else 0
    refine if_congr ((Cara.enAtomo _).trans ⟨?_,fun h => .inl ⟨e.1,e.2,h.1,?_⟩⟩) rfl rfl
    · rintro (⟨i,j,hA,h⟩|⟨k,hk,h⟩)
      · rw [pcCelda (i,j)] at h
        have h' := hi h
        split_ifs at h' with hY
        · cases h'
        · cases h'
          exact ⟨hA,hY⟩
      · obtain ⟨a,ha⟩ := hobl k hk
        rw [← ha] at h
        cases hi h
    · rw [pcCelda,if_neg h.2]
  · change _ = if e ∈ A ∧ e.1 ∈ Y then (1:ℝ) else 0
    refine if_congr ((Cara.enAtomo _).trans ⟨?_,fun h => .inl ⟨e.1,e.2,h.1,?_⟩⟩) rfl rfl
    · rintro (⟨i,j,hA,h⟩|⟨k,hk,h⟩)
      · rw [pcCelda (i,j)] at h
        have h' := hi h
        split_ifs at h' with hY
        · cases h'
          exact ⟨hA,hY⟩
        · cases h'
      · obtain ⟨a,ha⟩ := hobl k hk
        rw [← ha] at h
        cases hi h
    · rw [pcCelda,if_pos h.2]
  · exact if_pos ((Cara.enAtomo _).mpr (.inr ⟨Mascaras.nombre k,mem_Ico.mpr (pcOblicua k),rfl⟩))

/-- Masa de la hoja en una casilla de la máscara. -/
theorem pcEscala (he : ReinasNexos.Escala.Equilibrio A C σ M u v) {e : Fin s × Fin s} (h : e ∈ A) :
    M e.1 e.2 = Real.exp (-(Real.log (u e.1) + Real.log (v e.2))) := by
  have hu := prod_ne_zero_iff.mp (left_ne_zero_of_mul he.2.2.2.2.ne') e.1 (mem_univ _)
  have hv := prod_ne_zero_iff.mp (right_ne_zero_of_mul he.2.2.2.2.ne') e.2 (mem_univ _)
  have hM := (Mascaras.soporte he e).mpr h
  have h1 := he.2.2.2.1 e.1 e.2
  rw [Prod.mk.eta,if_pos h] at h1
  have huv : 0 < u e.1 * v e.2 := by
    by_contra hn
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hn) hM.le
    linarith
  rw [← Real.log_mul hu hv,Real.exp_neg,Real.exp_log huv]
  exact (eq_inv_of_mul_eq_one_right h1.symm)

theorem pcCeroFuera (he : ReinasNexos.Escala.Equilibrio A C σ M u v) :
    ∀ e, e ∉ A → M e.1 e.2 = 0 := fun e h =>
  le_antisymm (not_lt.mp fun hp => h ((Mascaras.soporte he e).mp hp)) (he.1.entrada _ _).1

/-- Potencial de línea en una bandera. -/
def pcLinea (u v : Fin s → ℝ) (x : Mascaras.Estado n s) : PcLinea n s → ℝ
  | .inl (.inl i) => (x.1.1 i).re - Real.log (u i)
  | .inl (.inr j) => (x.1.2 j).re - Real.log (v j)
  | .inr k => (x.2 k).re

/-- En una bandera, las masas del margen son las equilibradas de la cara. -/
theorem pcBandera (hR : Function.Injective R) (hG : Function.Injective G)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (hx : ∀ a, Mascaras.expLinea R G x a = (Real.exp (Mascaras.lineas R G a x).re : ℂ))
    (hm : ∀ i ∈ Cara.lineas R G, ∑ a ∈ ramaFila (catalogoCara R G) (Cara.lineas R G) i,
      pcMasa M R G (bandera Y) x a = 1) :
    ∃ (q : Finset ℕ → ℝ) (l : ℕ → ℝ), (∀ a, (q a:ℂ) = pcMasa M R G (bandera Y) x a) ∧
      Masas (catalogoCara R G) (pesoCara R G A Y) (Cara.lineas R G) q ∧
      (∀ a ∈ fibrasFila (catalogoCara R G) (Cara.lineas R G), q a =
        pesoCara R G A Y a * Real.exp (∑ i ∈ a, l i)) ∧
      ∑ i ∈ Cara.lineas R G, l i = (∑ k, pcCoord x k).re - Real.log ((∏ i, u i) * ∏ j, v j) := by
  let l : ℕ → ℝ := Function.extend (pcNombre R G) (pcLinea u v x) (fun _ => 0)
  have hl (k : PcLinea n s) : l (pcNombre R G k) = pcLinea u v x k := (pcNombreInj hR hG).extend_apply _ _ k
  have hval (t : Mascaras.Tipo n s) : pcMasa M R G (bandera Y) x (pcAtomo R G t) =
      ((pesoCara R G A Y (pcAtomo R G t) * Real.exp (∑ i ∈ pcAtomo R G t, l i) : ℝ) : ℂ) := by
    rw [pcMasaValor hR hG,hx,pcPesoCara hR hG,pcLee]
    rcases t with (e|e)|k
    · have h1 := hl (.inl (.inl e.1))
      have h2 := hl (.inl (.inr e.2))
      simp only [pcNombre,pcLinea] at h1 h2
      have h3 : (Mascaras.lineas R G (.inl (.inl e)) x).re = (x.1.1 e.1).re + (x.1.2 e.2).re := rfl
      rw [h3]
      simp only [pcCoef,pcPesoTipo,h1,h2,bandera]
      by_cases hY : e.1 ∈ Y
      · simp [hY]
      by_cases hA : e ∈ A
      · rw [if_neg hY,if_pos ⟨hA,hY⟩,sub_zero,mul_one,one_mul,pcEscala he hA,← Complex.ofReal_mul,
          ← Real.exp_add]
        congr 2
        ring
      · simp [hA,pcCeroFuera he e hA]
    · have h1 := hl (.inl (.inl e.1))
      have h2 := hl (.inl (.inr e.2))
      have h4 := hl (.inr (.inl (idD (R e.1) (G e.2))))
      have h5 := hl (.inr (.inr (idA (R e.1) (G e.2))))
      simp only [pcNombre,pcLinea,Mascaras.nombre] at h1 h2 h4 h5
      have h3 : (Mascaras.lineas R G (.inl (.inr e)) x).re = (x.1.1 e.1).re + (x.1.2 e.2).re +
          ((x.2 (.inl (idD (R e.1) (G e.2)))).re + (x.2 (.inr (idA (R e.1) (G e.2)))).re) := rfl
      rw [h3]
      simp only [pcCoef,pcPesoTipo,h1,h2,h4,h5,bandera]
      by_cases hY : e.1 ∈ Y
      · by_cases hA : e ∈ A
        · rw [if_pos hY,if_pos ⟨hA,hY⟩,mul_one,one_mul,pcEscala he hA,← Complex.ofReal_mul,← Real.exp_add]
          congr 2
          ring
        · simp [hA,pcCeroFuera he e hA]
      · simp [hY]
    · have h1 := hl (.inr k)
      simp only [pcNombre,pcLinea] at h1
      simp only [pcCoef,pcPesoTipo,h1,one_mul]
      rfl
  let q : Finset ℕ → ℝ := fun a => (pcMasa M R G (bandera Y) x a).re
  have hq (a) : (q a:ℂ) = pcMasa M R G (bandera Y) x a := by
    by_cases ha : ∃ t, pcAtomo R G t = a
    · obtain ⟨t,rfl⟩ := ha
      simp only [q,hval,Complex.ofReal_re]
    · simp only [q,pcMasa]
      rw [Function.extend_apply' _ _ _ ha,Complex.zero_re,Complex.ofReal_zero]
  have hdual : ∀ a ∈ fibrasFila (catalogoCara R G) (Cara.lineas R G), q a =
      pesoCara R G A Y a * Real.exp (∑ i ∈ a, l i) := by
    intro a ha
    rw [pcFibras,mem_image] at ha
    obtain ⟨t,_,rfl⟩ := ha
    simp only [q,hval,Complex.ofReal_re]
  refine ⟨q,l,hq,⟨fun a ha => ?_,⟨l,hdual⟩,fun i hi => ?_⟩,hdual,?_⟩
  · have ha' : ¬ ∃ t, pcAtomo R G t = a := by
      rintro ⟨t,rfl⟩
      exact ha (by rw [pcFibras]; exact mem_image_of_mem _ (mem_univ t))
    simp only [q,pcMasa]
    rw [Function.extend_apply' _ _ _ ha',Complex.zero_re]
  · have h := hm i hi
    simp only [← hq] at h
    exact_mod_cast h
  · rw [pcSumaLineas hR hG]
    simp only [hl]
    have hu := prod_ne_zero_iff.mp (left_ne_zero_of_mul he.2.2.2.2.ne')
    have hv := prod_ne_zero_iff.mp (right_ne_zero_of_mul he.2.2.2.2.ne')
    rw [Real.log_mul (left_ne_zero_of_mul he.2.2.2.2.ne') (right_ne_zero_of_mul he.2.2.2.2.ne'),
      Real.log_prod _ _ hu,Real.log_prod _ _ hv,Complex.re_sum]
    simp only [Fintype.sum_sum_type,pcLinea,pcCoord,sum_sub_distrib]
    ring

/-- La constante de normalización, con una cota muy holgada. -/
theorem pcPermanente (hC : 1 ≤ C) (hσ : σ < 1) : ∃ T : ℝ, 0 ≤ T ∧ ∀ᶠ s : ℕ in atTop,
    ∀ (A : Finset (Fin s × Fin s)) (M : Fin s → Fin s → ℝ) (u v : Fin s → ℝ),
      ReinasNexos.Escala.Equilibrio A C σ M u v →
      |logUnif s - Real.log (perHoja M)| ≤ T*(s:ℝ)^2 := by
  obtain ⟨t,H,r,_,hH,hr,h⟩ := ReinasContraccion.Junta.gamma hC hσ
  refine ⟨H+2,by linarith,?_⟩
  filter_upwards [h,ReinasRetorno.Menores.umbral H hr] with s hs ht
  intro A M u v he
  have hp := ReinasSaldo.Torres.pisoFisico he hσ (hs A M u v t le_rfl he).1 ht (le_refl (H+2))
  have hs0 := he.1.tam
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast hs0
  have hs2 : (1:ℝ) ≤ (s:ℝ)^2 := one_le_pow₀ hs1
  have hpos := (Real.exp_pos _).trans_le hp
  have hlog := Real.log_le_log (Real.exp_pos _) hp
  rw [Real.log_exp] at hlog
  rw [ReinasSaldo.Torres.factor hs0 hpos,abs_sub_comm,add_sub_cancel_left]
  have hup : Real.log (Hhoja M) ≤ (s:ℝ)^2 := by
    have h1 := ReinasSaldo.Torres.factor hs0 hpos
    have h2 : perHoja M ≤ 1 := by
      have h3 : ∀ i j, 0 ≤ M i j := fun i j => (he.1.entrada i j).1
      calc
        perHoja M ≤ ∑ p : Fin s → Fin s, ∏ i, M i (p i) := by
          have hi : Function.Injective (fun σ : Equiv.Perm (Fin s) => (σ : Fin s → Fin s)) :=
            DFunLike.coe_injective
          unfold perHoja
          rw [← sum_image (g:=fun σ : Equiv.Perm (Fin s) => (σ : Fin s → Fin s))
            (f:=fun p : Fin s → Fin s => ∏ i, M i (p i)) (fun a _ b _ h => hi h)]
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => prod_nonneg fun _ _ => h3 _ _
        _ = ∏ i, ∑ j, M i j := by rw [prod_univ_sum,Fintype.piFinset_univ]
        _ = 1 := by simp [he.2.1]
    have h3 : perHoja M = Real.exp (logUnif s) * Hhoja M := by simpa using normalizaHoja hs0 M 0
    have h4 : 0 ≤ perHoja M := by rw [h3]; positivity
    have h5 := Real.log_nonpos h4 h2
    have h6 : -(s:ℝ)^2 ≤ logUnif s := by
      have h7 : (0:ℝ) < (s:ℝ)^s := by positivity
      have h8 : (1:ℝ) ≤ s.factorial := by exact_mod_cast s.factorial_pos
      unfold logUnif
      rw [Real.log_div (by positivity) h7.ne',Real.log_pow]
      have h9 := Real.log_nonneg h8
      have h10 : Real.log s ≤ s := (Real.log_le_sub_one_of_pos (by linarith)).trans (sub_one_lt _).le
      have h11 : (s:ℝ)*Real.log s ≤ (s:ℝ)*s := mul_le_mul_of_nonneg_left h10 (by linarith)
      nlinarith
    linarith
  rw [abs_le]
  constructor
  · nlinarith
  · nlinarith

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.pcBandera
#print axioms ReinasLlegadaSeis.pcPermanente
