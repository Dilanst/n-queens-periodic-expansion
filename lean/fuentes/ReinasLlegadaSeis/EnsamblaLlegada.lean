import ReinasLlegadaSeis.TrasladoCara
import ReinasLlegadaSeis.ControlLlegada
import ReinasLlegadaSeis.escala

/-!
# Ensamblaje de la llegada

* `llegadaR6`: la ley de pesos y las seis leyes de `LlegadaR6Meta` dan el enunciado corregido, con una sola
  elección de constantes en su orden (bloque Q5).
* `alCierre` (`TrasladoCara`): el enunciado corregido da `ReinasC2Cierre.Llegada`.
* `filasDePesos`: la misma ley de pesos da `ReinasC2Absorcion.filas`.
* `segundo` y `existencia`: conclusión del cierre de c₂ con esas entradas.
-/

namespace ReinasLlegadaSeis
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasTrayecto (numerados Corto vivas parada)
open ReinasEstabilidad (OrdenFila Posicion ParcialLegal)
open ReinasRefina (DatosRama ejesF ejesC)
open ReinasC2Fisica ReinasC2Fisica.Cara
open ReinasFibras.Hoja (Escala base comun tope)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

/-- La cota final de una rama acepta cualquier constante mayor. -/
theorem campoMonotono {n J p : ℕ} {b A B B' : ℝ} {U : Atomos} {L : Finset ℕ} {j : ℕ}
    {w F : Finset ℕ → ℂ → ℂ} (hB : B ≤ B') (h : CampoLocal n J p b A B U L j w F) :
    CampoLocal n J p b A B' U L j w F := by
  obtain ⟨M,C,r,K,h1,h2,h3,h4,h5⟩ := h
  exact ⟨M,C,r,K,h1,h2,h3,h4.trans hB,h5⟩

theorem cajaMayor {B : ℝ} (hB : 0 ≤ B) : B ≤ caja B := by
  unfold caja
  have := Real.exp_pos 2
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hB) this.le) hB]

theorem filaViva {n : ℕ} {D : Finset ℕ} {i : Fin n} (h : i.val ∈ D) : i.val ∈ ejesF n D :=
  enFilas.mpr ⟨h,i.isLt⟩

theorem llegadaR6 (hw : LeyPesosRama) (h : LeyesLlegada) : LlegadaR6 := by
  obtain ⟨L1,L2,L3,L4,L5,L6⟩ := h
  intro C σ hC hσ
  have hσ' : max σ 0 < 1 := max_lt hσ one_pos
  have h0 : 0 ≤ max σ 0 := le_max_right _ _
  let ρ' := 1-(1-max σ 0)/2
  have hρ0 : 0 ≤ ρ' := by change 0 ≤ 1-(1-max σ 0)/2; linarith
  have hρ1 : ρ' < 1 := by change 1-(1-max σ 0)/2 < 1; linarith
  obtain ⟨α₁,hα₁,L1⟩ := L1 C σ hC hσ
  have hum := (ReinasC2Cierre.Mascaras.escala hC hσ).2
  refine ⟨min α₁ (ReinasC2Cierre.Mascaras.umbral C σ),lt_min hα₁ hum,?_⟩
  intro α hα ha b hb hb1
  obtain ⟨η₃,hη₃,hη₃',L3⟩ := L3 C (max σ 0) hC hσ'
  obtain ⟨η₅,B,γ,hη₅,hη₅',hB,hγ,hγ1,L5⟩ := L5 C σ hC hσ
  obtain ⟨K₄,hK₄,L4⟩ := L4 hw (2*C) ρ' (by linarith) hρ0 hρ1
  obtain ⟨K₆,_,L6⟩ := L6 hw b hb hb1 B γ hB hγ hγ1
  let K := max K₄ K₆
  obtain ⟨r,R,hr,hr',hR,hRρ,L4⟩ := L4 K (le_max_left _ _)
  obtain ⟨p,L6⟩ := L6 K (le_max_right _ _)
  have hK : 1 ≤ K := hK₄.trans (le_max_left _ _)
  refine ⟨p,exponente r R,min η₃ η₅,11/10,(exponentePos hr (by linarith) hR).1,lt_min hη₃ hη₅,
    (min_le_left _ _).trans (hη₃'.trans (by norm_num)),by norm_num,by norm_num,by norm_num,?_⟩
  intro J hJ
  obtain ⟨W₄,L4⟩ := L4 J hJ
  obtain ⟨B₁,L6⟩ := L6 J hJ
  obtain ⟨W₁,hW₁,L1⟩ := L1 α hα ((le_min_iff.mp ha).1) b hb hb1 J hJ
  refine ⟨1,one_pos,?_⟩
  intro ρ _ _ _
  refine ⟨0,?_⟩
  intro m _
  obtain ⟨a,a1,a2,a3,a4,a5,a6,a7,a8,a9⟩ := haceEscala (2*C) W₄ (max (4+24*W₁) B₁) hb hK hr hr' hR hρ0 hRρ
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt 2 hR
  have ht := reservaTope a J
  have hS1 : 4+24*W₁ ≤ tope a J := (le_max_left _ _).trans (a8.trans ht)
  have hS2 : B₁ ≤ tope a J := (le_max_right _ _).trans (a8.trans ht)
  have htp : 0 ≤ tope a J := by linarith
  have hcom : tope a J ≤ comun a J := by change tope a J ≤ 2*tope a J; linarith
  refine ⟨a,d,a6,a5,by rw [a1]; linarith,a9.trans ht,by rw [a4]; exact hd.le,?_⟩
  filter_upwards [L1,L4 (b/2) (by positivity),L6] with n h1 h4 h6
  intro hpos π z hz hdes hc
  refine ⟨W₁,hW₁,(hS1.trans hcom).trans (cajaMayor (htp.trans hcom)),?_⟩
  intro R' G hRG M u v he
  obtain ⟨g,hg,hgb,hgv⟩ := h1 π z hz hc R' G hRG M u v he
  have hs : (0:ℝ) < ((n-parada b n : ℕ):ℝ) := by exact_mod_cast he.1.tam
  have hbN : b*(n:ℝ) ≤ ((n-parada b n : ℕ):ℝ) := by
    have hc' : ⌈b*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr
      (by simpa using (mul_le_mul_of_nonneg_right hb1.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)))
    unfold parada
    rw [Nat.sub_sub_self hc']
    exact Nat.le_ceil _
  refine ⟨fun y => g y.1,?_,?_,?_,?_⟩
  · intro y hy x _ _
    exact AnalyticAt.comp (g:=g) (f:=Prod.fst) (x:=(y,x)) (hg y hy) analyticAt_fst
  · intro Y b' hb' x _ _
    exact hgb Y b' hb'
  · intro x _ _
    rw [ReinasTasas.P,ReinasFila.Fisico.fe_pot,
      L2 hC hσ hα (le_min_iff.mp ha).2 hz hc hRG he]
    exact hgv univ
  intro Y hY x _ _
  let A := ReinasEmpareja.Precios.mascara π (parada b n) z R' G
  refine ⟨potCara J R' G A Y,hgv Y,?_⟩
  have hY₃ := hY.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hs.le)
  have hY₅ := hY.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hs.le)
  have hY₄ : (Y.card:ℝ) ≤ 1/4*((n-parada b n:ℕ):ℝ) :=
    hY₅.trans (mul_le_mul_of_nonneg_right hη₅' hs.le)
  intro D T hT
  constructor
  · intro hT0
    subst hT0
    intro _
    have he' : ReinasNexos.Escala.Equilibrio A C (max σ 0) M u v :=
      ⟨⟨he.1.tam,he.1.uno,he.1.entrada,he.1.operador.trans (le_max_left _ _)⟩,he.2⟩
    obtain ⟨H,D',f,g',q,hcl,hf,hc',hent,hprod,hval⟩ := L3 J hRG.1 hRG.2.1 he' hY₃ hT
    have hsz : b/2*(n:ℝ) ≤ (((n-parada b n)-Y.card:ℕ):ℝ) := by
      have hle : Y.card ≤ n-parada b n := by
        exact_mod_cast (show (Y.card:ℝ) ≤ ((n-parada b n:ℕ):ℝ) by linarith)
      rw [Nat.cast_sub hle]
      linarith
    have hgerm := h4 D' hsz hcl hf hc'
    refine ⟨H,D',f,g',q,by rw [a6,a5]; exact hcl,hf,hc',hent,hprod,?_⟩
    have hv : potCara J R' G A Y D - q = valorHoja J D' := by rw [hval,add_sub_cancel_left]
    change GermenEn a.K a.r a.R a.W J (ordenInsercion J n) D' (potCara J R' G A Y D - q)
    rw [hv,a2,a3,a4,a7]
    exact hgerm
  · intro hTn
    obtain ⟨k,hk⟩ := nonempty_iff_ne_empty.mpr hTn
    obtain ⟨hDL,hTY,hfil⟩ := conservaFilas (tipos R' G A Y) hT
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hTY hk)
    have hiD : (R' i).val ∈ D := (hfil _ (mem_image_of_mem _ hi)).mp hk
    obtain ⟨q,hq,hcot⟩ := L5 hRG.1 hRG.2.1 he hY₅ hT
    obtain ⟨hfon,hnum⟩ := fondoEstado hRG.1 hRG.2.1 hT
    have hsz : ((n-parada b n:ℕ):ℝ) ≤ (talla n D : ℝ) + Y.card := by
      exact_mod_cast (show n-parada b n ≤ talla n D + Y.card by omega)
    have hsize : 3/4*b*(n:ℝ) ≤ (talla n D : ℝ) := by linarith
    obtain ⟨W,F,hC1,hC2⟩ := h6 (D:=lineas R' G) (L:=D) (w:=pesoCara R' G A Y) (q:=q)
      pesoNoNeg hDL hfon hsize hq hcot (filaViva hiD)
    refine ⟨i,hi,hk,W,F,?_,hC2⟩
    rw [a1,base,a2]
    exact campoMonotono (hS2.trans hcom) hC1

/-- La ley de pesos contiene la igualdad de las filas del padre y de cada hija. -/
theorem filasDePesos (hw : LeyPesosRama) : ReinasC2Absorcion.filas := by
  intro n t j J p b B K A r L _ _ _ _ _ _ _ _ _ Z _
  exact ⟨hw Z.padre rfl rfl,
    fun d hd => hw (Z.hija d hd) (ReinasFirmada.filasHija n L d) (ReinasFirmada.columnasHija n L d)⟩

/-- La entrada del cierre: `ReinasC2Cierre.Llegada`. -/
theorem cierreLlegada (hw : LeyPesosRama) (h : LeyesLlegada) : ReinasC2Cierre.Llegada :=
  alCierre (llegadaR6 hw h)

open ReinasC2Articulo ReinasPaso ReinasFila.Fisico in
/-- Sustituye a `ReinasC2Absorcion.segundo`, con el enunciado corregido de la llegada. -/
theorem segundo (hi : ReinasC2Absorcion.filas) (ha : LlegadaR6) :
    ∃ u v : ℝ, Segundo.B u v ∧
      ConcluyeDos predictorCanonico (ReinasC2Cierre.Primera.valorUno+u) (ReinasC2Cierre.Trazas.valorDos+v) :=
  ReinasC2Mixtas.segundoConTransferencia
    (ReinasC2Fisica.condicionIff.mpr (ReinasC2Restos.insercionesIff.mpr
      (ReinasC2Pesos.inserciones.mp (ReinasC2Absorcion.filasIff.mp hi)))) (alCierre ha)

open ReinasPaso ReinasFila.Fisico in
/-- Existencia de los dos coeficientes para el predictor físico desde la ley de pesos y las seis leyes. -/
theorem existencia (hw : LeyPesosRama) (h : LeyesLlegada) : ObjetivoFinal := by
  obtain ⟨u,v,_,h1,h2⟩ := segundo (filasDePesos hw) (llegadaR6 hw h)
  refine ⟨ReinasC2Cierre.Primera.valorUno+u,ReinasC2Cierre.Trazas.valorDos+v,h1,h2.congr' ?_⟩
  filter_upwards [ReinasMetas.identidadCanonica] with n hn
  simp only [ReinasAnaliticas.residuoLog,hn]

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.cierreLlegada
#print axioms ReinasLlegadaSeis.existencia
