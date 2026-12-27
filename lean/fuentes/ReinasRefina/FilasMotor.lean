import ReinasRefina.Filas

/-! El motor se forma con los pesos de Poisson del padre en todas las
ramas. El recorte sólo necesita el germen del potencial continuado. -/
namespace ReinasRefina
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (bordesComunes radioHijas cotasFisicas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}


structure DatosRama (n s J p : ℕ) (b B K r : ℝ) (D L R C : Finset ℕ)
    (w : Finset ℕ → ℂ → ℂ) where
  x : Finset ℕ → ℂ → ℂ
  v : ℕ → ℂ → ℂ
  hs : 0 < s
  hb : b*(n:ℝ) ≤ s
  hor : ordenInsercion J n ≤ s
  hk : 1 ≤ K
  hn : (n:ℝ) ≤ K*s
  ht : (L.card:ℝ) ≤ K*s
  H : FondoAxial (catalogo n D) L R C s
  ho : OrigenPlano (catalogo n D) L R C s x
  hv : ∀ i ∈ L, AnalyticAt ℂ (v i) 0
  hcal : Calibre (catalogo n D) L w x v
  hm : ∀ᶠ z in 𝓝 (0:ℂ), Margen (catalogo n D) L x z
  h : Borde (catalogo n D) L x s (1/64) (20*B)
  e : Escala B K r p
  /-- Descarta las traslaciones de las líneas por períodos de la exponencial. -/
  pequena : ∀ i, ‖v i 0‖ ≤ 1/8

def DatosRama.Coteja (A₀ : DatosRama n s J p b B K r D L R C w) (f : ℂ → ℂ) : Prop :=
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
    PendienteFisico M (bruta U L y (ReinasCorrespondencia.accion U y) (cuentaFila R) r) N
      (gradoAux N J) ∧ f =ᶠ[𝓝 0] (fun z =>
        potencialZ s J (ReinasCorrespondencia.accion U y) c a d z - sumaCampo L A₀.v z)

theorem realizaRama (A : DatosRama n s J p b B K r D L R C w) {f : ℂ → ℂ}
    (h : A.Coteja f) : Realiza (catalogo n D) L w f r b K J n :=
  realizaGermen h.2 (realizaFisica A.hs A.hb A.hor A.hk A.hn A.ht
    (Subset.refl (catalogo n D)) A.H A.ho A.hv A.hcal A.hm A.h A.e.positiva.le
    A.e.radio A.e.baja A.e.alta A.e.disco h.1)

abbrev ejesF (n : ℕ) (L : Finset ℕ) := ReinasCorrespondencia.filas n L
abbrev ejesC (n : ℕ) (L : Finset ℕ) := ReinasCorrespondencia.columnas n L
abbrev opciones (n : ℕ) (L : Finset ℕ) (j : ℕ) := ramaFila (catalogo n L) L j

structure MotoresFila (n s j J p : ℕ) (b B K r : ℝ) (L : Finset ℕ) where
  padre : DatosRama n s J p b B K r L L (ejesF n L) (ejesC n L) (via n s L)
  padreCero : padre.v = fun _ _ => 0
  hija : ∀ d ∈ opciones n L j, DatosRama n (s-1) J p b B K r L (L \ d)
    (ejesF n L ∩ (L \ d)) (ejesC n L ∩ (L \ d)) (via n s L)

theorem motores (hB : 1 ≤ B) (hk : 1 ≤ K) (e : Escala B K r p)
    (hj : j ∈ ejesF n L)
    (H : FondoAxial (catalogo n L) L (ejesF n L) (ejesC n L) s)
    (hw : PesosFila n s L B) (hs : 1 < s) (ht : 4915200*B ≤ s)
    (htam : ∀ a : ℕ, s-1 ≤ a → 0 < a ∧ b*(n:ℝ) ≤ (a:ℝ) ∧ ordenInsercion J n ≤ a ∧
        (n:ℝ) ≤ K*a ∧ (L.card:ℝ) ≤ K*a) :
    Nonempty (MotoresFila n s j J p b B K r L) := by
  have hy := soportePadre n L
  obtain ⟨hp,_⟩ := bordesComunes H (Subset.refl (catalogo n L)) hy hw.pos hw.eq hB hw.dif hs ht
  obtain ⟨ho,hcal,hm,_⟩ := equilibrioPadre H hy hw.pos hw.eq hB hw.dif
  obtain ⟨hs₁,hb,hor,hn,hL⟩ := htam s (Nat.sub_le _ _)
  obtain ⟨hs₂,hb',hor',hn',hL'⟩ := htam (s-1) le_rfl
  have hh : ∀ d ∈ opciones n L j,
      Nonempty (DatosRama n (s-1) J p b B K r L (L \ d)
        (ejesF n L ∩ (L \ d)) (ejesC n L ∩ (L \ d)) (via n s L)) := by
    intro d hd
    obtain ⟨v,y,h₀,h₁,h₂,h₃,h₄,h₅⟩ :=
      radioHijas H (Subset.refl (catalogo n L)) hy hw.pos hw.eq hB hw.dif hj hd hs ht
    have h₆ (i) : ‖v i 0‖ ≤ 1/8 := by
      refine ((h₅ 0 (Metric.mem_ball_self (by norm_num))).2 i).trans ?_
      rw [div_le_iff₀ (by exact_mod_cast (show 0 < s by omega) : (0:ℝ) < s)]
      linarith only [ht,hB]
    have hc : ((L \ d).card:ℝ) ≤ K*((s-1:ℕ):ℝ) :=
      le_trans (by exact_mod_cast (card_le_card (sdiff_subset : L \ d ⊆ L))) hL'
    exact ⟨⟨y,v,hs₂,hb',hor',hk,hn',hc,fondoHija H hj hd,h₀,h₁,h₂,h₃,h₄,e,h₆⟩⟩
  exact ⟨⟨⟨via n s L,fun _ _ => 0,hs₁,hb,hor,hk,hn,hL,H,ho,fun _ _ => analyticAt_const,
    hcal,Eventually.of_forall hm,hp,e,fun _ => by norm_num⟩,rfl,fun d hd => Classical.choice (hh d hd)⟩⟩

theorem corteComun (hb : 0 < b) (hb' : b < 1) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (π : OrdenFila n) (t : ℕ), t < parada b n → ∀ z,
      1 < n-t ∧ 4915200*B ≤ ((n-t:ℕ):ℝ) ∧
      ∀ a : ℕ, n-t-1 ≤ a → 0 < a ∧ b*(n:ℝ) ≤ (a:ℝ) ∧ ordenInsercion J n ≤ a ∧
        (n:ℝ) ≤ (6/b)*a ∧ ((vivas π t z).card:ℝ) ≤ (6/b)*a := by
  obtain ⟨m,hm⟩ := exists_nat_ge (4915200*B/b)
  filter_upwards [umbralComun hb hb' J,eventually_ge_atTop m] with n hn hnm
  intro π t ht z
  have hs := hn t ht (n-t-1) le_rfl
  have hu : 4915200*B ≤ b*n := by
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp (hm.trans (by exact_mod_cast hnm))
  refine ⟨by omega,hu.trans (hn t ht (n-t) (by omega)).2.1,?_⟩
  intro a ha
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := hn t ht a ha
  exact ⟨h₁,h₂,h₃,h₄,le_trans (by exact_mod_cast seis π t z) h₅⟩

/-- Las únicas cotas de continuación son las de las diferencias. -/
def ContinuaFila (n j : ℕ) (L : Finset ℕ) (F : Finset ℕ → ℂ → ℂ) (r c : ℝ) : Prop :=
  ∀ t ∈ Set.Icc (0:ℝ) 1,
    let D := Metric.closedBall (t:ℂ) (4*r)
    DifferentiableOn ℂ (F L) D ∧
    ∀ d ∈ opciones n L j, DifferentiableOn ℂ (F (L \ d)) D ∧
      ∀ z ∈ D, (F (L \ d) z - F L z).re ≤ c

theorem caminoFila (hB : 1 ≤ B) (hj : j ∈ L)
    (H : FondoAxial (catalogo n L) L (ejesF n L) (ejesC n L) s)
    (hw : PesosFila n s L B) (e : Escala B K r p) {c : ℝ}
    (ha : ContinuaFila n j L F r c) :
    CaminoMascara (catalogo n L) L j (via n s L) F 5 c r p := by
  have hm : ∀ z, Margen (catalogo n L) L (via n s L) z :=
    (equilibrioPadre H (soportePadre n L) hw.pos hw.eq hB hw.dif).2.2.1
  refine caminoPorSegmento e.positiva e.pasos ?_
  intro u hu
  obtain ⟨hp,hd⟩ := ha u hu
  refine ⟨hp,fun d hd' => ⟨?_,(hd d hd').1⟩,?_⟩
  · intro z _
    exact (analiticoRecorrido (atomos n L) (ejesF n L) (ejesC n L) s (masaPoisson n L) d z).differentiableAt.differentiableWithinAt
  intro z hz
  have ht : ‖(u:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1];exact hu.2
  have hr := e.radio
  have he : ‖z‖ ≤ 2 := by
    have h₁ := Metric.mem_closedBall.mp hz
    rw [dist_eq_norm] at h₁
    have h₂ := norm_add_le (z-(u:ℂ)) (u:ℂ)
    rw [sub_add_cancel] at h₂
    linarith
  exact ⟨(cotasFisicas hw.pos hB hw.dif hm he).2 j hj,fun d h => (hd d h).2 z hz⟩

def promedioLog (n : ℕ) (L : Finset ℕ) :=
  ∑ a ∈ atomos n L, masaPoisson n L a * Real.log (masaPoisson n L a)

theorem dualLog (hw : PesosFila n s L B) {u : ℕ → ℝ}
    (hu : ∀ a ∈ atomos n L, masaPoisson n L a = Real.exp (∑ i ∈ a, u i)) :
    promedioLog n L = ∑ i ∈ L, u i := by
  unfold promedioLog
  have he (a) (ha : a ∈ atomos n L) : Real.log (masaPoisson n L a) =
      ∑ i ∈ L, if i ∈ a then u i else 0 := by
    have hf : L.filter (fun i => i ∈ a) = a := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun h => (memAtomo.mp ha).1 h)
    rw [hu a ha,Real.log_exp,← sum_filter,hf]
  refine Eq.trans (sum_congr rfl fun a ha => congrArg (masaPoisson n L a * ·) (he a ha)) ?_
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter,← sum_mul,hw.eq i hi,one_mul]

def ExtremosFila (n t J j : ℕ) (L : Finset ℕ) (F : Finset ℕ → ℂ → ℂ) : Prop :=
  F L 1 = (potencialMascara Λlazos J n L (n-t) : ℂ) + (promedioLog n L : ℂ) ∧
  ∀ d ∈ opciones n L j, d ∈ atomos n L →
    F (L \ d) 1 = (potencialMascara Λlazos J n (L \ d) (n-(t+1)) : ℂ) +
      ((promedioLog n L - Real.log (masaPoisson n L d) : ℝ) : ℂ)

def CotejoFila (n t J p j : ℕ) (L : Finset ℕ) (b B K r c : ℝ) : Prop :=
  ∀ Z : MotoresFila n (n-t) j J p b B K r L, ∃ F : Finset ℕ → ℂ → ℂ,
    Z.padre.Coteja (F L) ∧
    (∀ d, ∀ hd : d ∈ opciones n L j, (Z.hija d hd).Coteja (F (L \ d))) ∧
    ContinuaFila n j L F r c ∧ ExtremosFila n t J j L F

theorem campoFila {c : ℝ} (Z : MotoresFila n (n-t) j J p b B K r L)
    (hB : 1 ≤ B) (hj : j ∈ L)
    (hw : PesosFila n (n-t) L B) (h : CotejoFila n t J p j L b B K r c) :
    ∃ (F : Finset ℕ → ℂ → ℂ) (u : ℕ → ℂ),
      CampoLocal n J p b (baseDiagramas*K^18) (5*Real.exp c) (catalogo n L) L j
        (via n (n-t) L) F ∧
      F L 1 = (potencialMascara Λlazos J n L (n-t) : ℂ) + ∑ l ∈ L, u l ∧
      ∀ d ∈ opciones n L j, d ∈ atomos n L →
        (masaPoisson n L d:ℂ) = Complex.exp (∑ l ∈ d, u l) ∧
        F (L \ d) 1 = (potencialMascara Λlazos J n (L \ d) (n-(t+1)) : ℂ) +
          ∑ l ∈ L \ d, u l := by
  obtain ⟨F,hp,hd,hc,ht⟩ := h Z
  obtain ⟨u,hu⟩ := hw.dual
  refine ⟨F,fun i => (u i : ℂ),?_,?_,?_⟩
  · exact ⟨5,c,r,K,rfl,Z.padre.hk,Z.padre.e.positiva.le,le_rfl,
      caminoFila hB hj Z.padre.H hw Z.padre.e hc,
      fun a _ => analiticoRecorrido (atomos n L) (ejesF n L) (ejesC n L) (n-t) (masaPoisson n L) a 0,noVacioCatalogo n L,
      realizaRama Z.padre hp,fun d h => realizaRama (Z.hija d h) (hd d h)⟩
  · rw [ht.1,dualLog hw hu,Complex.ofReal_sum]
  · intro d h₁ h₂
    constructor
    · rw [hu d h₂,Complex.ofReal_exp,Complex.ofReal_sum]
    · rw [ht.2 d h₁ h₂,dualLog hw hu,hu d h₂,Real.log_exp,
        ← sum_sdiff (f:=u) (memAtomo.mp h₂).1,add_sub_cancel_right,Complex.ofReal_sum]

/-- El ancho se fija antes que J. El catálogo sólo se pide sobre los
motores físicos de la máscara visitada, en las configuraciones del tubo. -/
def RestoFilas : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ B : ℝ, 1 ≤ B → ∃ δ : ℝ, 0 < δ ∧
    ∀ (r : ℝ) (p : ℕ), Escala B (6/b) r p → 4*r ≤ δ → ∀ J : ℕ, 3 ≤ J →
    ∃ a : ℝ, 0 < a ∧ ∀ ρ, 0 < ρ → ρ ≤ a →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ c : ℝ, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        PesosFila n (n-t) (vivas π t z) B →
        CotejoFila n t J p (π ⟨t,h⟩).val (vivas π t z) b B (6/b) r c

theorem exteriorDeFilas (h : RestoFilas) : ExteriorCampos := by
  intro b hb hb'
  obtain ⟨B,hB,hP⟩ := poissonUniforme
  obtain ⟨δ,hδ,h⟩ := h b hb hb' B hB
  have hk : 2 ≤ 6/b := (le_div_iff₀ hb).mpr (by linarith)
  obtain ⟨r,p,e,he⟩ := escalaComun hB hk hδ
  obtain ⟨a,ha,hA⟩ := hP b hb hb'
  refine ⟨p,?_⟩
  intro J hJ
  obtain ⟨a',ha',hA'⟩ := h r p e he J hJ
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp (corteComun (B:=B) hb hb' J)
  refine ⟨min a a',lt_min ha ha',?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₁,hm₁⟩ := hA ρ hρ (le_min_iff.mp hρ').1
  obtain ⟨m₂,hm₂⟩ := hA' ρ hρ (le_min_iff.mp hρ').2
  refine ⟨max m₁ m₂,?_⟩
  intro m hm
  obtain ⟨N₁,hN₁⟩ := hm₁ m (le_of_max_le_left hm)
  obtain ⟨c,N₂,hN₂⟩ := hm₂ m (le_of_max_le_right hm)
  refine ⟨b,baseDiagramas*(6/b)^18,5*Real.exp c,hb,by positivity,N₀+N₁+N₂,?_⟩
  intro n hn hn' π t ht hs z hz hx hdev
  have hw := hN₁ n (by omega) hn' π t hs z hz hdev
  have hq := hN₂ n (by omega) hn' π t ht hs z hz hx hdev hw
  have hj := ReinasTrayecto.activa π ht z
  have hf : (π ⟨t,ht⟩).val ∈ ejesF n (vivas π t z) :=
    enFilas.mpr ⟨hj,(π ⟨t,ht⟩).isLt⟩
  obtain ⟨h₁,h₂,h₃⟩ := hN₀ n (by omega) π t hs z
  obtain ⟨Z⟩ := motores hB (by linarith : 1 ≤ 6/b) e hf (fondoExterior ht.le hz) hw h₁ h₂ h₃
  obtain ⟨F,u,hF⟩ := campoFila Z hB hj hw hq
  exact ⟨masaPoisson n (vivas π t z),F,u,hF⟩

theorem filaDeMotores (h : RestoFilas) : FilaCuarta 3 :=
  filaCuartaDeMascaras (exteriorListo (preparaExterior (exteriorDeFilas h)))

end
end ReinasRefina
