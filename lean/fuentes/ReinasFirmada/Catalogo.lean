import ReinasFirmada.Camino

/-! El catálogo se solicita sólo tras fijar el motor que continúa en el tubo.
Se aplica la evaluación de la primera marca de ReinasMetas.Ejes al
padre y a todas las máscaras hijas. -/
namespace ReinasFirmada
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}



variable {γ A : ℝ}

def Positiva (A₀ : DatosRama n s J p b B K r D L R C w) (f : ℂ → ℂ) : Prop :=
    let U := catalogo n D
    let N := ordenInsercion J n
    let T := tablero n s L
    let S := soporte n L
    let A := soporte n R
    let E := soporte n C
    let I := fibrasFila U L
    let y := viva L A₀.x
    let X := sitio (n:=n) U L y
    let ht₀ : 1 ≤ T.s := by change 1 ≤ (s:ℝ); exact_mod_cast (show 1 ≤ s from A₀.hs)
    let ha : (A.card:ℝ) = T.s := by change ((soporte n R).card:ℝ) = s; rw [cardinal,A₀.H.nr]
    let he : (E.card:ℝ) = T.s := by change ((soporte n C).card:ℝ) = s; rw [cardinal,A₀.H.nc]
    let M := desdeCampos T (s:=s) rfl ht₀ A₀.hn (pocasLineas n A₀.ht) A₀.hk
      (separadas n A₀.H.separa) ha.le he.le A₀.h.radio A₀.e.positiva.le A₀.e.radio
      (mul_nonneg (zero_le_one.trans A₀.hk) (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) A₀.h.cota))
      A₀.e.baja A₀.e.alta
      I (columnasGram (columna n) y)
      (incidencias A₀.hs A₀.hk A₀.ht (Subset.refl U) (bordeVivo A₀.h))
      (univ : Finset Unit) X (regularSitio (bordeVivo A₀.h)) (cotaSitio A₀.hk (bordeVivo A₀.h)) N
    let a : SitiosZ M.T := fun F i j z => ∑ u : Unit, (X F i j u z - X F i j u 0)
    let W := gramCorregida S A E T.s I (columna n) y
    let d : AristasZ := fun i j z => extiendeCero S (1 - (W z)⁻¹ + proyeccion S A E T.s) i j
    let c : ℂ → ℂ := fun z => -Complex.log ((W z).det / 2) / 2
    PendientePositivo M (bruta U L y (ReinasCorrespondencia.accion U y) (cuentaFila R) r) N
      (gradoAux N J) ∧ f =ᶠ[𝓝 0] (fun z =>
        potencialZ s J (ReinasCorrespondencia.accion U y) c a d z - ReinasCorrespondencia.sumaCampo L A₀.v z)

theorem realizaRamaPositiva (A : DatosRama n s J p b B K r D L R C w)
    (hr : R = ejesF n L) (hc : C = ejesC n L) {f : ℂ → ℂ}
    (h : Positiva A f) : Realiza (catalogo n D) L w f r b K J n :=
  realizaGermen h.2 (ReinasMetas.Ejes.realizaReducida A.hs A.hb A.hor A.hk A.hn A.ht
    (Subset.refl (catalogo n D)) A.H hr hc A.ho A.hv A.hcal A.hm A.h A.e.positiva.le
    A.e.radio A.e.baja A.e.alta A.e.disco h.1)

theorem filasHija (n : ℕ) (L d : Finset ℕ) : ejesF n L ∩ (L \ d) = ejesF n (L \ d) := by
  ext i
  simp only [ejesF,mem_inter,enFilas,mem_sdiff]
  tauto

theorem columnasHija (n : ℕ) (L d : Finset ℕ) : ejesC n L ∩ (L \ d) = ejesC n (L \ d) := by
  ext i
  simp only [ejesC,mem_inter,enColumnas,mem_sdiff]
  tauto

def TieneTubo (Z : MotoresFila n s j J p b B K r L) (A : ℝ) : Prop :=
  Z.padre.x = via n s L ∧
  (∀ u ∈ Set.Icc (0:ℝ) 1, Metric.closedBall (u:ℂ) (4*r) ⊆ entorno A) ∧
  (∀ z ∈ entorno A, (fisica n s L z).det ≠ 0 ∧ filasC (fisica n s L z)⁻¹ (2*A)) ∧
  ∀ d, ∀ hd : d ∈ opciones n L j,
    RegularEn n (s-1) L (L \ d) (ejesF n L ∩ (L \ d)) (ejesC n L ∩ (L \ d))
      (Z.hija d hd).x (Z.hija d hd).v A B s

theorem motoresConTubo (hB : 1 ≤ B) (hk : 1 ≤ K) (e : Escala B K r p)
    (hj : j ∈ ejesF n L)
    (H : FondoAxial (catalogo n L) L (ejesF n L) (ejesC n L) s)
    (hw : PesosFila n s L B) (hs : 1 < s) (ht : 4915200*B ≤ s)
    (htam : ∀ a : ℕ, s-1 ≤ a → 0 < a ∧ b*(n:ℝ) ≤ (a:ℝ) ∧ ordenInsercion J n ≤ a ∧
        (n:ℝ) ≤ K*a ∧ (L.card:ℝ) ≤ K*a)
    (hg : 0 < γ) (hg' : γ ≤ 1) (ha : LlegaConBrecha n s L γ)
    (hu : 76800*(2*(2*costeTubo B K γ))^2*B ≤ s)
    (hr : 4*r ≤ 1/(32*costeTubo B K γ)) :
    ∃ Z : MotoresFila n s j J p b B K r L, TieneTubo Z (costeTubo B K γ) := by
  let A := costeTubo B K γ
  have hy := soportePadre n L
  obtain ⟨hp,_⟩ := bordesComunes H (Subset.refl (catalogo n L)) hy hw.pos hw.eq hB hw.dif hs ht
  obtain ⟨ho,hcal,hm,_⟩ := equilibrioPadre H hy hw.pos hw.eq hB hw.dif
  obtain ⟨hs₁,hb,hor,hn,hL⟩ := htam s (Nat.sub_le _ _)
  obtain ⟨hs₂,hb',hor',hn',hL'⟩ := htam (s-1) le_rfl
  have hk' := zero_le_one.trans hk
  have hA : 0 < A := lt_of_lt_of_le (by norm_num : (0:ℝ)<2) (costeMinimo hB hk' hg)
  have hh : ∀ d ∈ opciones n L j,
      ∃ Y : DatosRama n (s-1) J p b B K r L (L \ d)
        (ejesF n L ∩ (L \ d)) (ejesC n L ∩ (L \ d)) (via n s L),
        RegularEn n (s-1) L (L \ d) (ejesF n L ∩ (L \ d)) (ejesC n L ∩ (L \ d))
          Y.x Y.v A B s := by
    intro d hd
    obtain ⟨v,y,h₀,h₁,h₂,h₃,h₄,h₅,h₆⟩ :=
      tramoHija H hw hB hs hj hd hk' hL hg hg' ha hu
    have hc : ((L \ d).card:ℝ) ≤ K*((s-1:ℕ):ℝ) :=
      le_trans (by exact_mod_cast (card_le_card (sdiff_subset : L \ d ⊆ L))) hL'
    exact ⟨⟨y,v,hs₂,hb',hor',hk,hn',hc,fondoHija H hj hd,h₀,h₁,h₂,h₃,h₄,e,h₅⟩,h₆⟩
  exact ⟨⟨⟨via n s L,fun _ _ => 0,hs₁,hb,hor,hk,hn,hL,H,ho,fun _ _ => analyticAt_const,
    hcal,Eventually.of_forall hm,hp,e,fun _ => by norm_num⟩,rfl,fun d hd => (hh d hd).choose⟩,
    rfl,entornoDiscos hr hA,tramoComplejo H hw hB hs₁ hk' hL hg hg' ha,
    fun d hd => (hh d hd).choose_spec⟩

/-- Retirando el calibre, sólo se requiere la continuación de los
potenciales calculados con los pesos reequilibrados. -/
def SobrePesos (Z : MotoresFila n s j J p b B K r L) (F : Finset ℕ → ℂ → ℂ)
    (c : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1,
    let U := Metric.closedBall (t:ℂ) (4*r)
    DifferentiableOn ℂ (F L) U ∧
    ∀ d, ∀ hd : d ∈ opciones n L j,
      let G := fun z => F (L \ d) z + ReinasCorrespondencia.sumaCampo (L \ d) (Z.hija d hd).v z
      DifferentiableOn ℂ G U ∧ ∀ z ∈ U, (G z - F L z).re ≤ c

def costeCalibre (K A B : ℝ) := K * (80*(2*(2*A))*B)

theorem retiraCalibre {c : ℝ} (hB : 1 ≤ B) (hA : 2 ≤ A)
    {Z : MotoresFila n s j J p b B K r L}
    (hZ : TieneTubo Z A) (h : SobrePesos Z F c) :
    ContinuaFila n j L F r (c + costeCalibre K A B) := by
  have hs := Z.padre.hs
  have hb := zero_le_one.trans hB
  have ha : 0 ≤ A := by linarith
  intro t ht
  obtain ⟨hf,hg⟩ := h t ht
  refine ⟨hf,?_⟩
  intro d hd
  let M := L \ d
  let v := (Z.hija d hd).v
  let G := fun z => F M z + ReinasCorrespondencia.sumaCampo M v z
  have he := hZ.2.2.2 d hd
  have hu := hZ.2.1 t ht
  have hv : DifferentiableOn ℂ (ReinasCorrespondencia.sumaCampo M v) (Metric.closedBall (t:ℂ) (4*r)) :=
    by
      unfold ReinasCorrespondencia.sumaCampo
      exact DifferentiableOn.sum fun i _ => (he.1 i).mono hu
  constructor
  · have heq : F M = fun z => G z - ReinasCorrespondencia.sumaCampo M v z := by
      funext z
      exact (add_sub_cancel_right (F M z) _).symm
    change DifferentiableOn ℂ (F M) _
    rw [heq]
    exact (hg d hd).1.sub hv
  intro z hz
  have hb' : ‖ReinasCorrespondencia.sumaCampo M v z‖ ≤ costeCalibre K A B := by
    have h₁ : (M.card:ℝ) ≤ K*s :=
      le_trans (by exact_mod_cast (card_le_card (sdiff_subset : M ⊆ L))) Z.padre.ht
    have h₂ : ∀ i ∈ M, ‖v i z‖ ≤ 80*(2*(2*A))*B/s :=
      fun i _ => (he.2.2 z (hu hz)).2.1 i
    unfold ReinasCorrespondencia.sumaCampo costeCalibre
    refine (norm_sum_le _ _).trans ((sum_le_sum h₂).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right h₁ (by positivity : 0 ≤ 80*(2*(2*A))*B/s)).trans_eq
      (by rw [mul_assoc K (s:ℝ),mul_div_cancel₀ _ (by positivity : (s:ℝ) ≠ 0)])
  have h₁ : (G z - F L z).re ≤ c := (hg d hd).2 z hz
  have h₂ := (Complex.re_le_norm (-(ReinasCorrespondencia.sumaCampo M v z))).trans
    ((norm_neg _).le.trans hb')
  change (F M z - F L z).re ≤ _
  simp only [G,Complex.sub_re,Complex.add_re,Complex.neg_re] at h₁ h₂ ⊢
  linarith only [h₁,h₂]

def CatalogoTubo (n t J p j : ℕ) (L : Finset ℕ) (b B K r A c : ℝ) : Prop :=
  ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A → ∃ F : Finset ℕ → ℂ → ℂ,
    Positiva Z.padre (F L) ∧
    (∀ d, ∀ hd : d ∈ opciones n L j, Positiva (Z.hija d hd) (F (L \ d))) ∧
    SobrePesos Z F c ∧ ExtremosFila n t J j L F

theorem campoTubo {c : ℝ} (Z : MotoresFila n (n-t) j J p b B K r L)
    (hA : 2 ≤ A) (hZ : TieneTubo Z A) (hB : 1 ≤ B) (hj : j ∈ L)
    (hw : PesosFila n (n-t) L B) (h : CatalogoTubo n t J p j L b B K r A c) :
    ∃ (F : Finset ℕ → ℂ → ℂ) (u : ℕ → ℂ),
      CampoLocal n J p b (baseDiagramas*K^18) (5*Real.exp (c + costeCalibre K A B)) (catalogo n L) L j
        (via n (n-t) L) F ∧
      F L 1 = (potencialMascara Λlazos J n L (n-t) : ℂ) + ∑ l ∈ L, u l ∧
      ∀ d ∈ opciones n L j, d ∈ atomos n L →
        (masaPoisson n L d:ℂ) = Complex.exp (∑ l ∈ d, u l) ∧
        F (L \ d) 1 = (potencialMascara Λlazos J n (L \ d) (n-(t+1)) : ℂ) +
          ∑ l ∈ L \ d, u l := by
  obtain ⟨F,hp,hd,hc,ht⟩ := h Z hZ
  obtain ⟨u,hu⟩ := hw.dual
  refine ⟨F,fun i => (u i : ℂ),?_,?_,?_⟩
  · exact ⟨5,c + costeCalibre K A B,r,K,rfl,Z.padre.hk,Z.padre.e.positiva.le,le_rfl,
      caminoFila hB hj Z.padre.H hw Z.padre.e (retiraCalibre hB hA hZ hc),
      fun a _ => analiticoRecorrido (atomos n L) (ejesF n L) (ejesC n L) (n-t) (masaPoisson n L) a 0,noVacioCatalogo n L,
      realizaRamaPositiva Z.padre rfl rfl hp,
      fun d h => realizaRamaPositiva (Z.hija d h) (filasHija n L d) (columnasHija n L d) (hd d h)⟩
  · rw [ht.1,dualLog hw hu,Complex.ofReal_sum]
  · intro d h₁ h₂
    constructor
    · rw [hu d h₂,Complex.ofReal_exp,Complex.ofReal_sum]
    · rw [ht.2 d h₁ h₂,dualLog hw hu,hu d h₂,Real.log_exp,
        ← sum_sdiff (f:=u) (memAtomo.mp h₂).1,add_sub_cancel_right,Complex.ofReal_sum]

/-- El tamaño del tubo y la malla se eligen antes de J. No se piden
estimaciones de inversas ni de calibres en la hipótesis de cierre. -/
def RestoTubo : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ B : ℝ, 1 ≤ B → ∀ A : ℝ, 2 ≤ A → ∃ δ : ℝ, 0 < δ ∧
    ∀ (r : ℝ) (p : ℕ), Escala B (6/b) r p → 4*r ≤ δ → ∀ J : ℕ, 3 ≤ J →
    ∃ a : ℝ, 0 < a ∧ ∀ ρ, 0 < ρ → ρ ≤ a →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ c : ℝ, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        PesosFila n (n-t) (vivas π t z) B →
        CatalogoTubo n t J p (π ⟨t,h⟩).val (vivas π t z) b B (6/b) r A c

theorem exteriorDeTubo (h : RestoTubo) : ExteriorCampos := by
  intro b hb hb'
  obtain ⟨B,hB,hP⟩ := poissonUniforme
  obtain ⟨γ,hg,hg',hQ⟩ := brechaFisica
  have hk : 2 ≤ 6/b := (le_div_iff₀ hb).mpr (by linarith)
  let A := costeTubo B (6/b) γ
  have hA : 2 ≤ A := costeMinimo hB (by positivity) hg
  have hA₀ : 0 < A := by linarith
  obtain ⟨δ,hδ,h⟩ := h b hb hb' B hB A hA
  obtain ⟨r,p,e,he⟩ := escalaComun hB hk (lt_min hδ (by positivity : 0 < 1/(32*A)))
  obtain ⟨a,ha,h₁⟩ := hP b hb hb'
  obtain ⟨a',ha',h₂⟩ := hQ b hb hb'
  refine ⟨p,?_⟩
  intro J hJ
  obtain ⟨a₃,ha₃,h₃⟩ := h r p e (le_min_iff.mp he).1 J hJ
  let W := max B (76800*(2*(2*A))^2*B/4915200)
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (corteComun (B:=W) hb hb' J)
  refine ⟨min a (min a' a₃),lt_min ha (lt_min ha' ha₃),?_⟩
  intro ρ hρ hρ'
  obtain ⟨hρ₁,hρ₂⟩ := le_min_iff.mp hρ'
  obtain ⟨m₁,hm₁⟩ := h₁ ρ hρ hρ₁
  obtain ⟨m₂,hm₂⟩ := h₂ ρ hρ (le_min_iff.mp hρ₂).1
  obtain ⟨m₃,hm₃⟩ := h₃ ρ hρ (le_min_iff.mp hρ₂).2
  refine ⟨m₁+m₂+m₃,?_⟩
  intro m hm
  obtain ⟨N₁,hN₁⟩ := hm₁ m (by omega)
  obtain ⟨N₂,hN₂⟩ := hm₂ m (by omega)
  obtain ⟨c,N₃,hN₃⟩ := hm₃ m (by omega)
  refine ⟨b,baseDiagramas*(6/b)^18,5*Real.exp (c + costeCalibre (6/b) A B),
    hb,by positivity,N₀+N₁+N₂+N₃,?_⟩
  intro n hn hn' π t ht hs z hz hx hdev
  have hw := hN₁ n (by omega) hn' π t hs z hz hdev
  have hg₁ := hN₂ n (by omega) hn' π t hs z hz hdev
  have hq := hN₃ n (by omega) hn' π t ht hs z hz hx hdev hw
  have hj := ReinasTrayecto.activa π ht z
  have hf : (π ⟨t,ht⟩).val ∈ ejesF n (vivas π t z) :=
    enFilas.mpr ⟨hj,(π ⟨t,ht⟩).isLt⟩
  obtain ⟨hs₁,hs₂,h₄⟩ := hN₀ n (by omega) π t hs z
  have hx₁ : 4915200*B ≤ ((n-t:ℕ):ℝ) :=
    (mul_le_mul_of_nonneg_left (show B ≤ W from le_max_left _ _) (by norm_num)).trans hs₂
  have hx₂ : 76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) := by
    have hm' : 76800*(2*(2*A))^2*B/4915200 ≤ W := le_max_right _ _
    linarith only [hs₂,hm']
  obtain ⟨Z,hZ⟩ := motoresConTubo hB (by linarith : 1 ≤ 6/b) e hf (fondoExterior ht.le hz)
    hw hs₁ hx₁ h₄ hg hg' hg₁ hx₂ (le_min_iff.mp he).2
  obtain ⟨F,u,hF⟩ := campoTubo Z hA hZ hB hj hw hq
  exact ⟨masaPoisson n (vivas π t z),F,u,hF⟩

theorem filaDeTubo (h : RestoTubo) : FilaCuarta 3 :=
  filaCuartaDeMascaras (exteriorListo (preparaExterior (exteriorDeTubo h)))

end
end ReinasFirmada
