import ReinasLlegadaSeis.RamaPesosA

/-!
# Rama con pesos · Parte B. Potencial de una sola rama

Un `DatosRama` cualquiera, sea del padre o de una hija, con trayectoria real en el segmento, difusión e inversa
acotada en el tubo (`Listo`). La ley de pesos da entonces un potencial holomorfo en el tubo que realiza la
máscara, vale `punto` en uno y difiere de la constante plana y de la acción en una cantidad acotada (`rpRama`).
Como padre e hijas se tratan con el mismo lema, no hace falta ninguna estructura común de motores.
-/

namespace ReinasLlegadaSeis
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasRefina (DatosRama ejesF ejesC)
open ReinasMetas.Exterior (Margen viva activa sitio soporte restringe separadas cardinal origenVivo fondoGram
  pocasLineas)
open ReinasDoble.Equilibrio
open ReinasDiscos (extiendeCero)
open ReinasFibras.Tubo
open ReinasMascara (cardCuatro)
open ReinasRamas.Fisica (maximo cambiaIndices bordeProy)
open ReinasFirmada (realizaRamaPositiva)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {n s p J : ℕ} {b B K A r : ℝ} {D L R C : Finset ℕ} {w : Finset ℕ → ℂ → ℂ}
  {Y : DatosRama n s J p b B K r D L R C w}

/-- Pesos reales y no negativos en el segmento. -/
def rpRecta (w : Finset ℕ → ℂ → ℂ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1, ∀ a, ∃ c : ℝ, 0 ≤ c ∧ w a t = c

theorem rpEnTubo (hr : 0 < r) (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) 1) : (t:ℂ) ∈ tubo r :=
  ⟨t,ht,Metric.mem_closedBall_self (mul_nonneg (by norm_num) hr.le)⟩

theorem rpUno (hr : 0 < r) : (1:ℂ) ∈ tubo r := by simpa using rpEnTubo hr 1 ⟨zero_le_one,le_rfl⟩

theorem rpCero (hr : 0 < r) : (0:ℂ) ∈ tubo r := by simpa using rpEnTubo hr 0 ⟨le_rfl,zero_le_one⟩

/-- Rama del logaritmo en el tubo, desde la recta real de pesos no negativos. -/
theorem rpLogRama (h : Listo Y A) (hw : rpRecta w) : ∃ c, LogRama Y c := by
  let G := gramAxial (catalogo n D) L R C s Y.x
  let f := fun z => (G z).det / 2
  have hf : DifferentiableOn ℂ f (tubo r) :=
    (detHolomorfo (G:=G) (gramHolomorfa R C s fun a _ => h.2.1 a)).div_const _
  have hn (z) (hz : z ∈ tubo r) : f z ≠ 0 := div_ne_zero (h.2.2 z hz).2.2.1 (by norm_num)
  have hd (z : ℂ) : detRama Y z = (G z).det := detSoporte n Y.H Y.x z
  have h0 : f 0 = 1 := by
    unfold f
    rw [← hd,detRama,soporteGram,fondoGram n Y.H (origenVivo Y.ho)]
    have hu := ReinasDiscos.fondoTorresCompleto (soporte n L) (soporte n R) (soporte n C)
      (by exact_mod_cast Y.hs : (0:ℝ)<s) (restringe n Y.H.filas) (restringe n Y.H.cols)
      (separadas n Y.H.separa) (by rw [cardinal,Y.H.nr]) (by rw [cardinal,Y.H.nc])
    rw [hu.1,div_self (by norm_num)]
  obtain ⟨g,hg,he,hg₀,hg₁⟩ := logRadial Y.e.positiva hf hn h0
  have hi := rpEnTubo Y.e.positiva
  have hreal : ∀ t ∈ Set.Icc (0:ℝ) 1, conj (f t) = f t := by
    intro t ht
    have h₁ := realPorMargen (h.2.2 t (hi t ht)).1 Y.hcal (hw t ht) (fasePequena h (hi t ht))
    unfold f G
    rw [map_div₀,map_ofNat,detReal R C s h₁]
  have hlog (z) (hz : z ∈ tubo r) : Real.log ‖f z‖ = Real.log ‖detRama Y z‖ - Real.log 2 := by
    rw [hd]
    unfold f
    rw [norm_div,Complex.norm_ofNat,Real.log_div (norm_ne_zero_iff.mpr
      (show (G z).det ≠ 0 from (h.2.2 z hz).2.2.1)) (by norm_num)]
  refine ⟨fun z => -g z / 2,hg.neg.div_const _,?_,?_,?_,?_⟩
  · filter_upwards [hg₀] with z hz
    rw [hz,hd]
  · intro z hz
    rw [show -2 * (-g z / 2) = g z by ring,he z hz,hd]
  · intro z hz
    rw [← hlog z hz,← he z hz,Complex.norm_exp,Real.log_exp]
    simp [Complex.div_re]
  rw [hg₁ hreal,← hlog 1 (rpUno Y.e.positiva)]
  push_cast
  ring

/-- Difusión de las masas de la rama en el tubo. -/
def rpDifunde (Y : DatosRama n s J p b B K r D L R C w) : Prop :=
  ∀ z ∈ tubo r, ∀ a ∈ fibrasFila (catalogo n D) L, 1 < a.card → ‖Y.x a z‖ ≤ 5*(2*B)/s

theorem rpCotaDet (h : Listo Y A) (hf : rpDifunde Y) (hA : 2 ≤ A) (hB : 1 ≤ B) {z : ℂ} (hz : z ∈ tubo r) :
    |2 * Real.log ‖detRama Y z‖| ≤ presupuesto A K B := by
  have hs' : (0:ℝ) < s := by exact_mod_cast Y.hs
  have hb := zero_le_one.trans hB
  obtain ⟨hm,_,hn,hi⟩ := h.2.2 z hz
  rw [detRama,detSoporte n Y.H]
  refine dosLados hn (by positivity : 0 ≤ 11*(2*B)/s)
    (onceEntradas R C (Subset.refl (catalogo n D)) hm (by linarith : 1 ≤ 2*B) (hf z hz)) hi (by linarith) ?_
  rw [Fintype.card_coe]
  exact (mul_le_mul_of_nonneg_right Y.ht (by positivity : 0 ≤ 11*(2*B)/s)).trans_eq
    (by rw [mul_assoc,mul_div_cancel₀ _ hs'.ne'])

theorem rpControl (h : Listo Y A) (hf : rpDifunde Y) (hB : 1 ≤ B) {z : ℂ} (hz : z ∈ tubo r) :
    ReinasRamas.Catalogo.Control (maximo A K B) (sitios Y) (aristas Y) z := by
  have hs' : (0:ℝ) < s := by exact_mod_cast Y.hs
  have hK : K ≤ maximo A K B := le_max_left _ _
  have hp := Y.hk.trans hK
  refine ⟨hp,show 1 ≤ (s:ℝ) by exact_mod_cast (show 1 ≤ s from Y.hs),
    Y.hn.trans (mul_le_mul_of_nonneg_right hK hs'.le),
    fun F => (pocasLineas n Y.ht F).trans (mul_le_mul_of_nonneg_right hK hs'.le),?_,?_⟩
  · intro F i j
    change ‖∑ u : Unit, (sitio (catalogo n D) L (viva L Y.x) F i j u z -
      sitio (catalogo n D) L (viva L Y.x) F i j u 0)‖ ≤ maximo A K B/(s:ℝ)
    rw [Fintype.sum_unique]
    unfold sitio
    split
    · rename_i he
      rw [activa he]
      have hh' : 1 < (ReinasMascara.cuatro i j).card := by rw [cardCuatro]; decide
      refine (norm_sub_le _ _).trans ((add_le_add (hf z hz _ he hh')
        (hf 0 (rpCero Y.e.positiva) _ he hh')).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) hs'.le
    · simp only [sub_self,norm_zero]
      exact div_nonneg (zero_le_one.trans hp) hs'.le
  · intro i j
    obtain ⟨hm',_,hn,hi⟩ := h.2.2 z hz
    have hb := zero_le_one.trans hB
    have hi' := entradasInversa hn (by positivity : 0 ≤ 11*(2*B)/s)
      (onceEntradas R C (Subset.refl (catalogo n D)) hm' (by linarith : 1 ≤ 2*B) (hf z hz)) hi
    rw [← renombra n Y.H Y.x z] at hi'
    have hW := cambiaIndices _ _ hi'
    change ‖extiendeCero (soporte n L) _ i j‖ ≤ maximo A K B/(s:ℝ)
    unfold extiendeCero
    split_ifs with hiS hjS
    · rw [Matrix.add_apply]
      refine (norm_add_le _ _).trans ((add_le_add (hW _ _) (bordeProy _ _ _ _ _ _)).trans ?_)
      rw [← mul_div_assoc,← add_div]
      exact div_le_div_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) hs'.le
    all_goals rw [norm_zero]; exact div_nonneg (zero_le_one.trans hp) hs'.le

/-- Aportación acotada del determinante y de los lazos. -/
def rpResto (A K B : ℝ) (J : ℕ) : ℝ :=
  presupuesto A K B / 4 + 1/2 + 2 * ReinasRamas.Catalogo.precio (maximo A K B) J

/-- La ley de pesos convierte los datos de la rama en un potencial del tubo. -/
theorem rpRama (hl : LeyPesosRama) (hR : R = ejesF n L) (hC : C = ejesC n L) (h : Listo Y A) (hw : rpRecta w)
    (hf : rpDifunde Y) (hA : 2 ≤ A) (hB : 1 ≤ B) :
    ∃ f : ℂ → ℂ, DifferentiableOn ℂ f (tubo r) ∧ Realiza (catalogo n D) L w f r b K J n ∧ f 1 = punto Y ∧
      ∀ z ∈ tubo r, |(f z - (logPlano s + (localAccion Y z - localAccion Y 0) -
        ReinasCorrespondencia.sumaCampo L Y.v z)).re| ≤ rpResto A K B J := by
  obtain ⟨c,hc⟩ := rpLogRama h hw
  have h1 := (ReinasC2Absorcion.ramaIff Y).mp (hl Y hR hC)
  have h2 := (ReinasRamas.Balance.localIff Y).mp
    ((ReinasC2Pesos.Ramas.localIff Y).mp ((ReinasC2Pesos.viaRama Y).mp h1))
  refine ⟨potencial Y c,potencialRegular h hc,realizaRamaPositiva Y hR hC (positivaGermen hc h2),extremo hc,?_⟩
  intro z hz
  have e : potencial Y c z - (logPlano s + (localAccion Y z - localAccion Y 0) -
      ReinasCorrespondencia.sumaCampo L Y.v z) = c z + lazos Y z := by
    rw [potencial,ceroLog hc]
    ring
  have h3 := abs_le.mp (rpCotaDet h hf hA hB hz)
  have h4 : ‖lazos Y z‖ ≤ 2 * ReinasRamas.Catalogo.precio (maximo A K B) J := by
    unfold lazos
    refine ((norm_sub_le _ _).trans (add_le_add (ReinasRamas.Catalogo.todos (rpControl h hf hB hz) J)
      (ReinasRamas.Catalogo.todos (rpControl h hf hB (rpCero Y.e.positiva)) J))).trans_eq ?_
    ring
  have h5 := abs_le.mp ((Complex.abs_re_le_norm _).trans h4)
  have h6 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have h7 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  rw [e,Complex.add_re,hc.parteReal z hz,rpResto]
  exact abs_le.mpr ⟨by linarith only [h3.2,h5.1,h7],by linarith only [h3.1,h5.2,h6]⟩

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.rpRama
