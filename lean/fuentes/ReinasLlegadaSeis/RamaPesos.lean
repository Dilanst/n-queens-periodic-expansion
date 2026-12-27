import ReinasLlegadaSeis.RamaPesosC

/-!
# Ley L6 · Rama de una fila en una máscara con pesos

* `rpDatos`: datos de rama del padre y de cada hija, listos en todo el tubo.
* `rpCampo`: con la ley de pesos, `CampoLocal` y las razones de pesos de todas las opciones de la fila.
* `rpUmbral`: tamaños que se piden a n, una vez fijados K y J.
* `rpLey`: la ley `LeyRamaPesos`. K₀ sale sólo de b; el paso r y el número p, de K, B y γ; la cota
  final, además, de J.
-/

namespace ReinasLlegadaSeis
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasRefina (DatosRama ejesF ejesC Escala escalaComun)
open ReinasDoble.Equilibrio (tamanio bordesComunes umbralHija cotaCorreccion)
open ReinasFibras.Tubo
open ReinasFirmada (entorno entornoDiscos entornoAcotado costeTubo costeMinimo filasHija columnasHija)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {n s j p J : ℕ} {b B K r γ : ℝ} {D L : Finset ℕ} {q ω : Finset ℕ → ℝ}

/-- Tamaños de la máscara: valen para el padre y para las hijas. -/
def rpTamanos (n s J : ℕ) (b K : ℝ) (L : Finset ℕ) : Prop :=
  ∀ a : ℕ, s-1 ≤ a → 0 < a ∧ b*(n:ℝ) ≤ (a:ℝ) ∧ ordenInsercion J n ≤ a ∧ (n:ℝ) ≤ K*a ∧ (L.card:ℝ) ≤ K*a

theorem rpDentro (hr : 4*r ≤ 1/(32*costeTubo B K γ)) (hB : 1 ≤ B) (hk : 0 ≤ K) (hg : 0 < γ) :
    tubo r ⊆ entorno (costeTubo B K γ) := by
  rintro z ⟨u,hu,hz⟩
  exact entornoDiscos hr (lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (costeMinimo hB hk hg)) u hu hz

theorem rpDatosPadre (h : rpBase n s D L q B γ) (hB : 1 ≤ B) (hk : 1 ≤ K) (e : Escala B K r p) (hs : 1 < s)
    (ht : 4915200*B ≤ s) (htam : rpTamanos n s J b K L) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hr : 4*r ≤ 1/(32*costeTubo B K γ)) :
    ∃ Z : DatosRama n s J p b B K r D L (ejesF n L) (ejesC n L) (rpVia n s (catalogo n D) L q),
      Z.v = (fun _ _ => 0) ∧ Z.x = rpVia n s (catalogo n D) L q ∧ Listo Z (costeTubo B K γ) ∧ rpDifunde Z := by
  have hk' := zero_le_one.trans hk
  have hb := zero_le_one.trans hB
  have hA := costeMinimo hB hk' hg
  obtain ⟨ho,hcal,hm,_⟩ := rpPadre h hB
  obtain ⟨hp,_⟩ := bordesComunes h.fondo (Subset.refl _) (Subset.refl _) h.pos h.eq hB h.dif hs ht
  obtain ⟨hs₁,hb₁,hor,hn,hL⟩ := htam s (Nat.sub_le _ _)
  have hd := rpDentro hr hB hk' hg
  refine ⟨⟨rpVia n s (catalogo n D) L q,fun _ _ => 0,hs₁,hb₁,hor,hk,hn,hL,h.fondo,ho,
    fun _ _ => analyticAt_const,hcal,Eventually.of_forall hm,hp,e,fun _ => by norm_num⟩,rfl,rfl,?_,?_⟩
  · refine ⟨fun _ => differentiableOn_const _,fun a => rpRegular _ a _,fun z hz => ?_⟩
    obtain ⟨h1,h2⟩ := rpTramo h hB hs₁ hk' hL hg hg' z (hd hz)
    exact ⟨hm z,fun _ => by norm_num,h1,fun i => (h2 i).trans (by linarith)⟩
  · intro z hz a ha hc
    refine ((rpCotas h hB (entornoAcotado hA z (hd hz))).1 a ha hc).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem rpDatosHija (h : rpBase n s D L q B γ) (hB : 1 ≤ B) (hk : 1 ≤ K) (e : Escala B K r p) (hs : 1 < s)
    (htam : rpTamanos n s J b K L) (hg : 0 < γ) (hg' : γ ≤ 1)
    (hu : 76800*(2*(2*costeTubo B K γ))^2*B ≤ s) (hr : 4*r ≤ 1/(32*costeTubo B K γ)) (hj : j ∈ ejesF n L)
    {d : Finset ℕ} (hd : d ∈ ramaFila (catalogo n D) L j) :
    ∃ X : DatosRama n (s-1) J p b B K r D (L \ d) (ejesF n (L \ d)) (ejesC n (L \ d))
        (rpVia n s (catalogo n D) L q),
      Listo X (costeTubo B K γ) ∧ rpDifunde X ∧
        ∀ z ∈ tubo r, ∀ i, ‖X.v i z‖ ≤ 80*(2*(2*costeTubo B K γ))*B/s := by
  have hk' := zero_le_one.trans hk
  have hb := zero_le_one.trans hB
  have hA := costeMinimo hB hk' hg
  obtain ⟨_,_,_,_,hL⟩ := htam s (Nat.sub_le _ _)
  obtain ⟨hs₂,hb₂,hor,hn,hL₂⟩ := htam (s-1) le_rfl
  have hin := rpDentro hr hB hk' hg
  have hh := (umbralHija hs hB (by linarith : 1 ≤ 2*(2*costeTubo B K γ)) hu).1
  obtain ⟨v,y,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ := rpHija h hB hs hj hd hk' hL hg hg' hu
  have hfon := fondoHija h.fondo hj hd
  rw [filasHija,columnasHija] at h₀ h₆ hfon
  have hc : ((L \ d).card:ℝ) ≤ K*((s-1:ℕ):ℝ) :=
    le_trans (by exact_mod_cast (card_le_card (sdiff_subset : L \ d ⊆ L))) hL₂
  have hv : ∀ z ∈ tubo r, ∀ i, ‖v i z‖ ≤ 1/8 := fun z hz i =>
    ((h₆.2.2 z (hin hz)).2.1 i).trans (by linarith only [hh])
  refine ⟨⟨y,v,hs₂,hb₂,hor,hk,hn,hc,hfon,h₀,h₁,h₂,h₃,h₄,e,h₅⟩,?_,?_,fun z hz => (h₆.2.2 z (hin hz)).2.1⟩
  · refine ⟨fun i => (h₆.1 i).mono hin,fun a => (h₆.2.1 a).mono hin,fun z hz => ?_⟩
    obtain ⟨hm,_,hdet,hinv⟩ := h₆.2.2 z (hin hz)
    exact ⟨hm,hv z hz,hdet,hinv⟩
  · intro z hz a ha hcard
    have ha' : a ∈ fibrasFila (catalogo n D) L :=
      mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans sdiff_subset⟩
    change ‖y a z‖ ≤ _
    rw [h₂ a ha z]
    have h7 := cotaCorreccion (w:=rpVia n s (catalogo n D) L q) (v:=fun t i => v i t) (z:=z)
      (by norm_num : 8*((1:ℝ)/8) ≤ 1) (hv z hz) (tamanio (Subset.refl (catalogo n D)) (mem_filter.mp ha).1)
    refine h7.trans ((mul_le_mul_of_nonneg_left ((rpCotas h hB (entornoAcotado hA z (hin hz))).1 a ha' hcard)
      (by norm_num : (0:ℝ) ≤ 2)).trans ?_)
    rw [← mul_div_assoc,show 2*(5*B) = 5*(2*B) by ring]
    exact div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast hs₂) (by exact_mod_cast Nat.sub_le _ _)

/-- Construcción local de una fila, con la ley de pesos. -/
theorem rpCampo (hl : LeyPesosRama) (h : rpBase n s D L q B γ) (hω : ∀ a, 0 ≤ ω a) {u : ℕ → ℝ}
    (hq : ∀ a ∈ fibrasFila (catalogo n D) L, q a = ω a * Real.exp (∑ i ∈ a, u i)) (hB : 1 ≤ B) (hk : 1 ≤ K)
    (e : Escala B K r p) (hs : 1 < s) (ht : 4915200*B ≤ s) (htam : rpTamanos n s J b K L) (hg : 0 < γ)
    (hg' : γ ≤ 1) (hu : 76800*(2*(2*costeTubo B K γ))^2*B ≤ s) (hr : 4*r ≤ 1/(32*costeTubo B K γ))
    (hj : j ∈ ejesF n L) :
    ∃ W F, CampoLocal n J p b (baseDiagramas*K^18) (5*Real.exp (rpCoste (costeTubo B K γ) K B J))
        (catalogo n D) L j W F ∧
      ∀ d ∈ ramaFila (catalogo n D) L j, pesoMascara L W F d 1 =
        ((ω d * Real.exp (potPesos J n (catalogo n D) ω (L \ d) -
          potPesos J n (catalogo n D) ω L) : ℝ) : ℂ) := by
  have hk' := zero_le_one.trans hk
  have hA := costeMinimo hB hk' hg
  have hin := rpDentro hr hB hk' hg
  have hjL : j ∈ L := (enFilas.mp hj).1
  let W := rpVia n s (catalogo n D) L q
  have hw : rpRecta W := fun t ht a => rpReal h ht a
  have hW : ∀ a ∈ fibrasFila (catalogo n D) L, W a 1 = (q a:ℂ) := rpExtremo _
  have hcot : ∀ z ∈ tubo r, ∀ i ∈ L, ∑ a ∈ ramaFila (catalogo n D) L i, ‖W a z‖ ≤ 5 := fun z hz =>
    (rpCotas h hB (entornoAcotado hA z (hin hz))).2
  obtain ⟨Z,hZv,hZx,hZ,hZd⟩ := rpDatosPadre h hB hk e hs ht htam hg hg' hr
  obtain ⟨f,hf,hfr,hf1,hfc⟩ := rpRama hl rfl rfl hZ hw hZd hA hB
  have hhija : ∀ d ∈ ramaFila (catalogo n D) L j, ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (tubo r) ∧
      Realiza (catalogo n D) (L \ d) W g r b K J n ∧
      g 1 = ((potPesos J n (catalogo n D) ω (L \ d) + ∑ i ∈ L \ d, u i : ℝ) : ℂ) ∧
      ∀ z ∈ tubo r, (g z - f z).re ≤ rpCoste (costeTubo B K γ) K B J := by
    intro d hd
    have hsub : fibrasFila (catalogo n D) (L \ d) ⊆ fibrasFila (catalogo n D) L := fun a ha =>
      mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans sdiff_subset⟩
    obtain ⟨X,hX,hXd,hXv⟩ := rpDatosHija h hB hk e hs htam hg hg' hu hr hj hd
    obtain ⟨g,hg0,hgr,hg1,hgc⟩ := rpRama hl rfl rfl hX hw hXd hA hB
    refine ⟨g,hg0,hgr,?_,?_⟩
    · rw [hg1]
      exact rpFinal hX hw rfl rfl hω (fun a ha => hW a (hsub ha)) fun a ha => hq a (hsub ha)
    · exact rpVariacion hZv hZx hB hA hs
        (tamanio (Subset.refl (catalogo n D)) (mem_filter.mp (mem_filter.mp hd).1).1) hX hcot hXv hfc hgc
  have hf2 := hf1.trans (rpFinal hZ hw rfl rfl hω hW hq)
  choose! g hg0 hgr hg1 hgc using hhija
  let F : Finset ℕ → ℂ → ℂ := fun P => if P = L then f else g (L \ P)
  have hF0 : F L = f := if_pos rfl
  have hF : ∀ d ∈ ramaFila (catalogo n D) L j, F (L \ d) = g d := by
    intro d hd
    have h1 : d ⊆ L := (mem_filter.mp (mem_filter.mp hd).1).2
    have h2 : L \ d ≠ L := fun he => (mem_sdiff.mp (he.symm ▸ hjL : j ∈ L \ d)).2 (mem_filter.mp hd).2
    simp only [F,if_neg h2,Finset.sdiff_sdiff_eq_self h1]
  refine ⟨W,F,⟨5,rpCoste (costeTubo B K γ) K B J,r,K,rfl,hk,e.positiva.le,le_rfl,?_,
    fun a _ => rpAnalitica _ a 0,noVacioCatalogo n D,?_,?_⟩,?_⟩
  · refine caminoPorSegmento e.positiva e.pasos fun t ht => ?_
    have hs' : Metric.closedBall (t:ℂ) (4*r) ⊆ tubo r := fun _ hz => ⟨t,ht,hz⟩
    refine ⟨by rw [hF0]; exact hf.mono hs',fun d hd => ⟨rpRegular _ d _,?_⟩,fun z hz =>
      ⟨hcot z (hs' hz) j hjL,fun d hd => ?_⟩⟩
    · rw [hF d hd]
      exact (hg0 d hd).mono hs'
    · rw [hF0,hF d hd]
      exact hgc d hd z (hs' hz)
  · rw [hF0]
    exact hfr
  · intro d hd
    rw [hF d hd]
    exact hgr d hd
  · intro d hd
    have h1 := (mem_filter.mp hd).1
    have h2 : ∑ i ∈ L, u i = ∑ i ∈ L \ d, u i + ∑ i ∈ d, u i := (sum_sdiff (mem_filter.mp h1).2).symm
    rw [pesoMascara,hF0,hF d hd,hg1 d hd,hf2,hW d h1,hq d h1,← Complex.ofReal_sub,← Complex.ofReal_exp,
      ← Complex.ofReal_mul,mul_assoc,← Real.exp_add,h2]
    congr 3
    ring

/-- Umbral de n, ya elegidos K, el orden J y la cota T que se pide al número de filas. -/
theorem rpUmbral (hb : 0 < b) (hb' : b < 1) (hK : 12/b ≤ K) (J : ℕ) (T : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℕ, 3/4*b*(n:ℝ) ≤ s → 1 < s ∧ T ≤ s ∧
      ∀ L : Finset ℕ, L.card ≤ 6*n → rpTamanos n s J (b/2) K L := by
  obtain ⟨m,hm⟩ := exists_nat_ge ((8 + 2*|T|)/b)
  filter_upwards [umbralOrdenInsercion (half_pos hb) (le_refl 0) J,eventually_ge_atTop m] with n hu hn
  intro s hs
  have h1 : 8 + 2*|T| ≤ b*n := by
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp (hm.trans (by exact_mod_cast hn))
  have hT := le_abs_self T
  have hT' := abs_nonneg T
  have hs1 : (1:ℝ) < s := by linarith
  refine ⟨by exact_mod_cast hs1,by linarith,fun L hL a ha => ?_⟩
  have ha' : (s:ℝ) - 1 ≤ a := by
    have : (s:ℝ) ≤ (a:ℝ) + 1 := by exact_mod_cast (show s ≤ a+1 by omega)
    linarith
  have h2 : b/2*(n:ℝ) ≤ a := by linarith
  obtain ⟨h3,h4,_⟩ := hu a h2
  have h5 : (ordenInsercion J n:ℝ) ≤ a := by nlinarith [sq_nonneg ((ordenInsercion J n:ℝ)-1/2)]
  have h6 : 6*(n:ℝ) ≤ K*a := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hK (by linarith : (0:ℝ) ≤ a))
    rw [div_mul_eq_mul_div,le_div_iff₀ hb]
    linarith
  have h7 : (L.card:ℝ) ≤ 6*(n:ℝ) := by exact_mod_cast hL
  have h8 : (0:ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨by exact_mod_cast (by linarith : (0:ℝ) < a),h2,by exact_mod_cast h5,by linarith,h7.trans h6⟩

/-- Del enunciado a los datos de la trayectoria. -/
theorem rpDeMasas {w : Finset ℕ → ℝ} (hw : ∀ a, 0 ≤ w a)
    (H : FondoAxial (catalogo n D) L (ejesF n L) (ejesC n L) (talla n L)) (hm : Masas (catalogo n D) w L q)
    (hc : CotasMasas n (catalogo n D) L B γ q) : rpBase n (talla n L) D L q B γ := by
  obtain ⟨u,hu⟩ := hm.dual
  refine ⟨H,fun a ha => ?_,hm.eq,hc.dif,?_⟩
  · rw [hu a ha]
    exact mul_nonneg (hw a) (Real.exp_pos _).le
  · have he : rpGram n (talla n L) (catalogo n D) L q 1 = ReinasDoble.Equilibrio.gramAxial (catalogo n D) L
        (ejesF n L) (ejesC n L) (talla n L) (fun a _ => (q a : ℂ)) 0 := by
      apply Matrix.ext
      intro i k
      unfold rpGram ReinasDoble.Equilibrio.gramAxial ReinasDoble.Equilibrio.entrada
      congr 1
      exact sum_congr rfl fun a ha => by rw [rpExtremo _ a (mem_filter.mp ha).1]
    rw [he]
    exact hc.brecha

/-- Ley L6. -/
theorem rpLey : LeyRamaPesos := by
  intro hl b hb hb' B γ hB hg hg'
  have hK1 : 12 ≤ 12/b := (le_div_iff₀ hb).mpr (by linarith)
  refine ⟨12/b,by linarith,fun K hK => ?_⟩
  have hk2 : 2 ≤ K := by linarith
  have hk : 1 ≤ K := by linarith
  have hA := costeMinimo hB (zero_le_one.trans hk) hg
  obtain ⟨r,p,e,hr⟩ := escalaComun hB hk2 (by positivity : 0 < 1/(32*costeTubo B K γ))
  refine ⟨p,fun J _ => ⟨5*Real.exp (rpCoste (costeTubo B K γ) K B J),?_⟩⟩
  filter_upwards [rpUmbral hb hb' hK J (max (4915200*B) (76800*(2*(2*costeTubo B K γ))^2*B))] with n hn
  intro D L w q j hw _ H ht hm hc hj
  obtain ⟨h1,h2,h3⟩ := hn (talla n L) ht
  obtain ⟨h4,h5⟩ := max_le_iff.mp h2
  obtain ⟨u,hu⟩ := hm.dual
  exact rpCampo hl (rpDeMasas hw H hm hc) hw hu hB hk e h1 h4 (h3 L (rpSeis H)) hg hg' h5 hr hj

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.rpLey
