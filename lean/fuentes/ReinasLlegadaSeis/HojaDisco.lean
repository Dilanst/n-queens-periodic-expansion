import ReinasLlegadaSeis.HojaDiscoB
import ReinasC2Fisica.Disco

/-!
# L4 · Germen de la hoja en el disco

`hdLey : LeyGermenHoja`. El motor es el de la hoja como rama de orden J+1 y lado s; el potencial es
P(z) = −½ log det(I − z²BᵀB) + lazos(z) − lazos(0), con lazos de orden J. La ley de pesos sólo entra en
`hojaDeRama`.
-/

namespace ReinasLlegadaSeis
open Finset Filter Topology Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasComponentes.Llegada ReinasDiscos ReinasMetas.Exterior
open ReinasRefina (DatosRama ejesF ejesC escalaComun)
open ReinasFibras.Tubo (sitios aristas detRama punto lazos localAccion)
open ReinasDiscos.Ancla (Clase logRaiz determinante techo)
open ReinasCatalogo (Canonico.axial Canonico.libre)
open ReinasC2Pesos.Torres (camino base lineas)
open ReinasSaldo.Torres (par inyectiva)
open ReinasOperador (gradoAux)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {s J p : ℕ} {C ρ b K r R B : ℝ} {D : Fin s → Fin s → ℝ}

theorem hdBajaRadio {N N' : ℕ} (h : N ≤ N') {f : ℂ → ℂ} {F : SerieUna} (hf : AlRadio r N' f F) :
    AlRadio r N f F := ⟨hf.1,fun k hk => hf.2 k (hk.trans h)⟩

theorem hdBajaAjuste {N N' : ℕ} (h : N ≤ N') {f q : ℂ → ℂ} (hf : Ajuste r N' f q) : Ajuste r N f q :=
  ⟨hf.1,hdBajaRadio h hf.2⟩

/-- Potencial de la hoja en el disco. -/
def hdPotencial (D : Fin s → Fin s → ℝ) {T : ReinasCoste.Tablero} (x : SitiosZ T) (d : AristasZ) (J : ℕ)
    (z : ℂ) : ℂ := logRaiz D z + (lazosZ x d J z - lazosZ x d J 0)

section Rama
variable {J' : ℕ}
  {Y : DatosRama s s J' p b C K r (lineas s) (lineas s) (ejesF s (lineas s)) (ejesC s (lineas s)) (camino D)}

theorem hdControl (hY : Y.x = camino D) (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hg : R^2*ρ^2 < 1)
    (hn : ∀ z : ℂ, ‖z‖ ≤ R → ∀ i j, ‖Canonico.libre (Canonico.axial D) z i j‖ ≤ B/s)
    {z : ℂ} (hz : ‖z‖ ≤ R) : ReinasRamas.Catalogo.Control (max K (B+1)) (sitios Y) (aristas Y) z := by
  have hs : (0:ℝ) < s := by exact_mod_cast h.tam
  have hs1 : (1:ℝ) ≤ s := by exact_mod_cast h.tam
  have hK : K*s ≤ max K (B+1)*s := mul_le_mul_of_nonneg_right (le_max_left _ _) hs.le
  have h1 : 1 ≤ max K (B+1) := Y.hk.trans (le_max_left _ _)
  refine ⟨h1,hs1,Y.hn.trans hK,fun F => (pocasLineas s Y.ht F).trans hK,?_,?_⟩
  · intro F i j
    rw [hdSitios F i j z,norm_zero]
    exact div_nonneg (zero_le_one.trans h1) hs.le
  · intro i j
    change _ ≤ max K (B+1)/s
    rcases hdAristas hY h hf hc hg i j with h0 | ⟨a,c,κ,hκ,h0⟩
    · rw [h0 z hz,norm_zero]
      exact div_nonneg (zero_le_one.trans h1) hs.le
    · rw [h0 z hz]
      refine (norm_add_le _ _).trans ((add_le_add (hn z hz a c) hκ).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (le_max_right _ _) hs.le

theorem hdRegular (hY : Y.x = camino D) (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hg : R^2*ρ^2 < 1)
    (hn : ∀ z : ℂ, ‖z‖ ≤ R → ∀ i j, AnalyticAt ℂ (fun y => Canonico.libre (Canonico.axial D) y i j) z)
    (J : ℕ) : DifferentiableOn ℂ (hdPotencial D (sitios Y) (aristas Y) J) (closedBall 0 R) := by
  refine (ReinasDiscos.Ancla.logRaizAnalitico h hg).add ((hdLazosRegulares ?_ ?_ J).sub
    (differentiableOn_const _))
  · intro F i j
    rw [show sitios Y F i j = fun _ => 0 from funext (hdSitios F i j)]
    exact differentiableOn_const _
  · intro i j
    rcases hdAristas hY h hf hc hg i j with h0 | ⟨a,c,κ,_,h0⟩
    · exact (differentiableOn_const 0).congr fun z hz => h0 z (mem_closedBall_zero_iff.mp hz)
    · refine DifferentiableOn.congr (f:=fun z => Canonico.libre (Canonico.axial D) z a c + κ) ?_
        fun z hz => h0 z (mem_closedBall_zero_iff.mp hz)
      exact DifferentiableOn.add_const _ fun z hz =>
        (hn z (mem_closedBall_zero_iff.mp hz) a c).differentiableAt.differentiableWithinAt

theorem hdGermen (hY : Y.x = camino D) (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hc : ∀ j, ∑ i, D i j = 1) (hR : 0 < R) (hg : R^2*ρ^2 < 1) (J : ℕ) :
    hdPotencial D (sitios Y) (aristas Y) J =ᶠ[𝓝 0] fun z => potencialZ s J (fun _ => 0)
      (fun z => -Complex.log (detRama Y z / 2) / 2) (sitios Y) (aristas Y) z - logPlano s := by
  have e (z : ℂ) : detRama Y z / 2 = determinante D z := by rw [hdDetRama hY h hf hc]; ring
  have hl := hdLogGermen h hR hg
  have h0 : logRaiz D 0 = 0 := by simp [logRaiz]
  have h1 := hl.eq_of_nhds
  rw [h0] at h1
  filter_upwards [hl] with z hz
  unfold hdPotencial potencialZ
  simp only [e]
  rw [hz,← h1]
  ring

end Rama

/-- Valor en uno. -/
theorem hdValor (h : Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (hR : 1 ≤ R) (hg : R^2*ρ^2 < 1)
    (Y : DatosRama s s J p b C K r (lineas s) (lineas s) (ejesF s (lineas s)) (ejesC s (lineas s)) (camino D))
    (hY : Y.x = camino D) :
    hdPotencial D (sitios Y) (aristas Y) J 1 = ((valorHoja J D-logUnif s : ℝ) : ℂ) := by
  have hq : ∀ a ∈ fibrasFila (catalogo s (lineas s)) (lineas s), Y.x a 1 = (masasHoja D a : ℂ) := by
    intro a ha
    have h' := (mem_filter.mp ha).1
    rw [catalogoHoja] at h'
    obtain ⟨x,_,rfl⟩ := mem_image.mp h'
    rw [hY,ReinasC2Pesos.Torres.extremo,masasHoja,(inyectiva (le_refl s)).extend_apply]
  have h1 := puntoEsBalance Y rfl rfl hq
  have ha : localAccion Y 1 = localAccion Y 0 := by
    unfold localAccion
    rw [hY,vivaHoja,catalogoHoja]
    exact ReinasC2Pesos.Torres.accionConstante h.tam hf 1
  have hd : determinante D 1 ≠ 0 := hdNoNulo h hg (by simpa using hR)
  have hl : logRaiz D 1 = ((-(Real.log ‖detRama Y 1‖ - Real.log 2)/2 : ℝ) : ℂ) := by
    rw [hdLogUno h hR hg,hdDetRama hY h hf hc,norm_mul,RCLike.norm_two,
      Real.log_mul two_ne_zero (norm_ne_zero_iff.mpr hd)]
    congr 2
    ring
  rw [punto,ha,sub_self,add_zero] at h1
  have h2 := add_right_cancel ((sub_eq_add_neg _ _).symm.trans (h1.trans (sub_eq_add_neg _ _)))
  rw [Complex.ofReal_sub]
  change _ = ((potBalance J s (catalogo s (lineas s)) (lineas s) (masasHoja D) : ℝ) : ℂ) - logPlano s
  rw [← h2,hdPotencial,hl,lazos]
  ring

theorem hdLey : LeyGermenHoja := by
  intro hw C ρ hC hρ hρ1
  refine ⟨2,by norm_num,fun K hK => ?_⟩
  obtain ⟨r,p,e,hr⟩ := escalaComun hC hK (by norm_num : (0:ℝ) < 1/72)
  let R := 1 + (1-ρ)/2
  have hR : 1 < R := by change 1 < 1+(1-ρ)/2; linarith
  have hRρ : R*ρ < 1 := by change (1+(1-ρ)/2)*ρ < 1; nlinarith
  have hg : R^2*ρ^2 < 1 := by
    rw [← mul_pow]
    exact pow_lt_one₀ (mul_nonneg (by linarith) hρ) hRρ two_ne_zero
  obtain ⟨B,hB,hN⟩ := ReinasC2Fisica.Ancla.nucleo C ρ R hC hR.le hRρ
  refine ⟨r,R,e.positiva,by linarith,hR,hRρ,fun J hJ => ?_⟩
  refine ⟨techo C R ρ + 2*ReinasRamas.Catalogo.precio (max K (B+1)) J,fun c hc => ?_⟩
  filter_upwards [hdUmbral hc J] with n hn s D hs h hf hcD
  obtain ⟨hn1,hn2⟩ := hn s hs
  obtain ⟨Y,hY,hprim⟩ := hojaDeRama (J:=J+1) hw h hf hcD hK hn2 e hn1 (hdGrado hn1 (Nat.le_succ J))
  obtain ⟨Y',hY'⟩ := datosHoja (J:=J) (b:=1) h hf hcD hK le_rfl ((hdOrden (Nat.le_succ J)).trans hn2) e
  obtain ⟨h1,h2,h3⟩ := hdAjustesRama Y
  refine ⟨hdPotencial D (sitios Y) (aristas Y) J,
    hdRegular hY h hf hcD hg (fun z hz i j => (hN D h z hz i j).1) J,
    ?_,?_,ReinasRamas.Balance.motor Y,sitios Y,aristas Y,fun z => -Complex.log (detRama Y z / 2) / 2,
    fun F i j => hdBajaAjuste hn1 (h1 F i j),fun i j => hdBajaAjuste hn1 (h2 i j),hdBajaRadio hn1 h3,
    hdGermen hY h hf hcD (by linarith) hg J,hprim⟩
  · have e1 : sitios Y = sitios Y' := by simp only [sitios,hY,hY']
    have e2 : aristas Y = aristas Y' := by simp only [aristas,hY,hY']
    rw [e1,e2]
    exact hdValor h hf hcD hR.le hg Y' hY'
  · intro z hz
    have hz' := mem_closedBall_zero_iff.mp hz
    have hk (z : ℂ) (hz : ‖z‖ ≤ R) := ReinasRamas.Catalogo.todos (hdControl (Y:=Y) hY h hf hcD hg
      (fun z hz i j => (hN D h z hz i j).2) hz) J
    have h4 := hk z hz'
    have h5 := hk 0 (by rw [norm_zero]; linarith)
    refine (norm_add_le _ _).trans (add_le_add (ReinasDiscos.Ancla.cotaLogRaiz h hg hz') ?_)
    refine (norm_sub_le _ _).trans ((add_le_add h4 h5).trans (le_of_eq (two_mul _).symm))

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.hdLey
