import ReinasMascara.MarcoMetaV2
import ReinasMascara.Transito
import ReinasMascara.Minimo
import ReinasMascara.Gap
import ReinasMascara.Unica
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {r s : ℕ} {a : Fin s → Finset (Fin r)} {I : Finset (Fin s)} {J : Finset (Fin r)}
  {x : Fin s → ℝ} {v g : Fin r → ℝ} {δ γ : ℝ}

variable {q p : Fin s → ℝ} {z : Fin r → ℝ} {O : Finset (Fin r)} {c g₀ : ℝ}

theorem balanza : LeyBalanza := balanzaDesdeMinimo minimo
theorem pesos : LeyPesos := pesosDesdeBalanza balanza
theorem holgura : LeyHolgura := holguraDesdeBalanza balanza

theorem bandaPadre (hd : 0 ≤ δ) (hc : 0 < c) (hl : 0 < g₀)
    (h : Regular a q z O δ c g₀) : Banda a univ univ q z δ (pleno c g₀) := by
  have hp := fun i => (h.pos i).le
  have ha (i) : (a i).card ≤ 4 := by have := h.grado i; omega
  have hf (i) (hi : 2 ≤ (a i).card) : q i ≤ δ := h.dif i ((h.grado i).resolve_left (by omega))
  refine ⟨fun i _ => hp i,fun i _ => ha i,fun _ _ => subset_univ _,fun i _ => h.nula i,
    h.sim,?_,fun j _ k _ => cruces hd hf h.unica j k,?_⟩
  · intro j hj
    have hj' : margen a univ q j = 1 := h.eq j hj
    rw [hj']
    exact ⟨sub_le_self _ hd, le_rfl⟩
  · exact gapCompleto hc hl hp ha h.eq (gapVacantes hp h.vac) h.axial

theorem semillaCerca (hd : 0 ≤ δ) (hd' : δ ≤ 1/6)
    (h : Regular a q z O δ c g₀) : proporcional (semilla a q) q δ := by
  intro i
  have hp := (h.pos i).le
  unfold semilla
  split
  next he =>
    have hh := h.dif i he
    have h3 : 1-3*δ ≤ (1-q i)^3 := by
      have he' : 0 ≤ (q i)^2 * (3-q i) := mul_nonneg (sq_nonneg _) (by linarith)
      linarith only [he',hh]
    have h4 : (1-q i)^3 ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    rw [mul_comm (q i)]
    exact ⟨mul_le_mul_of_nonneg_right h3 hp,mul_le_of_le_one_left hp h4⟩
  next => exact ⟨mul_le_of_le_one_left hp (by linarith),le_rfl⟩

theorem sumaCampos (u v : Fin r → ℝ) (i : Fin s) :
    lectura a (u+v) i = lectura a u i + lectura a v i := by
  simp only [lectura,Pi.add_apply,sum_add_distrib]

theorem sobrevive {e i : Fin s} (hi : i ∈ (retirados a e)ᶜ) : a i ⊆ (a e)ᶜ := by
  have hd : Disjoint (a i) (a e) := by simpa [retirados] using hi
  exact fun _ hm => mem_compl.mpr (disjoint_left.mp hd hm)

theorem enVivos {e i : Fin s} (hi : i ∈ (retirados a e)ᶜ) (v : Fin r → ℝ) :
    salto a e v i = lectura a v i := by
  have hs : a i \ a e = a i := by
    ext j
    exact mem_sdiff.trans ⟨And.left,fun h => ⟨h,mem_compl.mp (sobrevive hi h)⟩⟩
  rw [salto,hs,lectura]

theorem mueveEquilibrio {e : Fin s} (v : Fin r → ℝ)
    (he : equilibrioEn a (retirados a e)ᶜ (cambia a p v) (a e)ᶜ) :
    equilibrioEn a (retirados a e)ᶜ (fun i => p i * Real.exp (salto a e v i)) (a e)ᶜ := by
  intro j hj
  refine Eq.trans (sum_congr rfl ?_) (he j hj)
  intro i hi
  change p i * Real.exp (salto a e v i) = _
  rw [enVivos (mem_filter.mp hi).1,cambia]

theorem aControl {n : ℕ} {C : ℝ} (hr : r ≤ 6*n) (hC : 0 < C)
    (hc : 0 < c) (hl : 0 < g₀) (hN : dominio C (pleno c g₀) n)
    (h : Regular a q z O (C/(n:ℝ)) c g₀) :
    Control a q z (tope C (pleno c g₀) / (n:ℝ)) := by
  have hn := hN.1
  have hp : 0 < pleno c g₀ := by unfold pleno; positivity
  have hd : 0 ≤ C/(n:ℝ) := by positivity
  have hb := bandaPadre hd hc hl h
  obtain ⟨u,_,_,he,hp',hcomp,hratio⟩ :=
    pesos hr hC hp hN hb h.eq (semillaCerca hd hN.2.1 h)
  let y := cambia a (semilla a q) u
  obtain ⟨w,hw⟩ := h.estacionaria
  refine ⟨y,w+u,?_,he,?_,?_⟩
  · intro i
    rw [sumaCampos,Real.exp_add,←hw]
    rfl
  · intro i
    exact (hratio i (h.pos i)).trans
      (div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_left _ _)) (by positivity))
  · intro e h4
    have hj : y e ≤ 2*C/n := by
      rw [mul_div_assoc]
      exact (hcomp e).2.trans (mul_le_mul_of_nonneg_left (h.dif _ h4) (by norm_num))
    obtain ⟨v,hg,hv,hy⟩ := holgura (e:=e) hr hC hp hN hp' he h4
    refine ⟨hj.trans (div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _))
      (by positivity)),v,hg,fun i => hp'.pos i (mem_univ _),fun i => hb.corta i (mem_univ _),
      h4,fun i hi => h.unica i e hi,he,mueveEquilibrio v hy,?_⟩
    exact fun j _ => (hv j).trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

theorem uniforme : LeyUniforme := by
  intro C c g₀ hC hc hl
  have hp : 0 < pleno c g₀ := by unfold pleno; positivity
  obtain ⟨N,hN⟩ := umbral hC hp
  refine ⟨tope C (pleno c g₀),N,?_,?_⟩
  · exact lt_of_lt_of_le (by positivity : 0 < 2*C)
      ((le_max_left _ _).trans (le_max_left _ _))
  · intro n hn _ r s a q z O hr h
    exact aControl hr hC hc hl (hN n hn) h

theorem accionAnterior {w : Fin r → ℝ} (h : ∀ i, p i = Real.exp (lectura a w i))
    (he : equilibrioEn a univ p univ) : esAccion a univ univ (accionPadre p w) := by
  refine ⟨w,?_,?_⟩
  · rw [←funext h]; exact he
  · simp only [canon,accionPadre,h,card_univ,Fintype.card_fin]

theorem accionPosterior {w : Fin r → ℝ} {e : Fin s}
    (h : ∀ i, p i = Real.exp (lectura a w i)) (he : Equilibra a e v p δ) :
    esAccion a (retirados a e)ᶜ (a e)ᶜ (accionHijo a e v p w) := by
  have eq (i : Fin s) (hi : i ∈ (retirados a e)ᶜ) :
      Real.exp (lectura a (w+v) i) = p i * Real.exp (salto a e v i) := by
    rw [sumaCampos,Real.exp_add,h,enVivos hi]
  refine ⟨w+v,?_,?_⟩
  · intro j hj
    refine Eq.trans (sum_congr rfl ?_) (he.2.2.2.2.2.1 j hj)
    exact fun i hi => eq i (mem_filter.mp hi).1
  · unfold accionHijo canon
    rw [sum_congr rfl eq]
    rfl

theorem incremento : LeyIncremento := by
  intro r s a q z ε e h hq he
  obtain ⟨p,w,hw,hp,hr,hy⟩ := h
  obtain ⟨hl,v,_,hv⟩ := hy e he
  have ha := accionAnterior hw hp
  have hb := accionPosterior hw hv
  have hi := accionDeCampos (w:=w) hv (hw e) hq hl (hr e)
  refine ⟨_,_,ha,hb,hi,?_⟩
  intro A' B' ha' hb'
  rw [unicaAccion (fun _ _ => subset_univ _) ha' ha,
      unicaAccion (fun _ hi => sobrevive hi) hb' hb]
  exact hi

end
end ReinasMascara
