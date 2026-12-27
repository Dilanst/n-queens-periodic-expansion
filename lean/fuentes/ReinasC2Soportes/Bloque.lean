import ReinasC2Soportes.Log
import ReinasC2Soportes.Coef
import ReinasC2Soportes.Conteo

namespace ReinasC2Soportes.Bloque
open ReinasRealiza.Empalme (largo reserva)
open ReinasRealiza.Puente (extremo)
open ReinasRealiza.Sitios (normada fisica cubierta)
open ReinasOperador (gradoAux)
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasEmpareja.Local (Sitio)
open ReinasUnion.Norma (precio)
open ReinasC2Paso ReinasCierreDos ReinasC2Avance
open ReinasSaldo ReinasContraccion ReinasFisica ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasUnion.Actividad (Admite piezasZ)
open ReinasUnion
open scoped Classical
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 3700
variable {s d : ℕ} {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {C σ ζ χ δ α : ℝ}


open ReinasC2Paso ReinasC2Avance ReinasC2Radios.Franja
variable {a γ : ℝ} {f : ReinasC2Paso.Campo.Escalar s}

def masa (M : Fin s → Fin s → ℝ) (D : Sitio s → Sitio s → Prop)
    (f : ReinasC2Paso.Campo.Escalar s) (Y : Finset (Sitio s)) :=
  ∑ U ∈ Y.powerset, Coef.pieza M D f U

def aprox (M : Fin s → Fin s → ℝ) (D : Sitio s → Sitio s → Prop)
    (f : ReinasC2Paso.Campo.Escalar s) (Y : Finset (Sitio s)) := Real.log (masa M D f Y)

/-- Se toma el logaritmo después de sumar las prescripciones, tanto en la
cara exacta como en la aproximada. Se conserva una sola función en todo Y. -/
theorem localiza (hM : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (hσ : σ < 1) (hp : 0 < perHoja M) (hγ : 0 < γ)
    (hg : Cortos.Gamma A M a γ f) (hv : f ∅ = 0)
    {Y : Finset (Sitio s)} (hy : Y ⊆ A) (hk : (Y.card:ℝ) ≤ a*s)
    (hq : (Y.card:ℝ) * (2*Real.exp 1*C/s) ≤ 1/8) :
    0 < activaMenor M (Oblicuas.legal D) Y ∧ 0 < masa M D f Y ∧
    |ReinasRealiza.Sitios.fisica M D Y - aprox M D f Y| ≤
      (2/7)*Real.exp (-γ*s) := by
  let Z := activaMenor M (Oblicuas.legal D)
  let c := 2*Real.exp 1*C/s
  let e := Real.exp (-γ*s)
  have hC : 0 ≤ C := zero_le_one.trans hM.1.uno
  have hc : 0 ≤ c := by unfold c; positivity
  have he : 0 ≤ e := (Real.exp_pos _).le
  have h1 : e ≤ 1 := Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg s))
  have h0 : diferenciaActiva Z ∅ = 1 := by
    simp [diferenciaActiva,Z,ReinasEmpareja.Log.vacio D hp.ne']
  have hU : ∀ U ⊆ Y, |Coef.pieza M D f U| ≤ c^U.card ∧
      |diferenciaActiva Z U - Coef.pieza M D f U| ≤ c^U.card * e :=
    fun U h => Coef.cotas hM hσ hg hv U (h.trans hy) ((Nat.cast_le.mpr (card_le_card h)).trans hk)
  have hplus := Log.positivas hc he h1 hq (Coef.vacia M D hv) h0 hU
  have herr := Log.fina hc he h1 hq (Coef.vacia M D hv) h0 hU
  rw [invierteActiva] at hplus herr
  exact ⟨hplus.1,hplus.2,herr⟩

theorem conjunto (hM : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (hσ : σ < 1) (hp : 0 < perHoja M) (hγ : 0 < γ)
    (hg : Cortos.Gamma A M a γ f) (hv : f ∅ = 0)
    (hk : (d:ℝ) ≤ a*s) (hq : (d:ℝ) * (2*Real.exp 1*C/s) ≤ 1/8) :
    |saldo A D M d - Conteo.corte A D (aprox M D f) d| ≤
      (4*(2:ℝ)^d * (1+(s:ℝ)^2)^d * Real.exp (-γ*s))/14 := by
  have hC : 0 ≤ C := zero_le_one.trans hM.1.uno
  have he : 0 ≤ Real.exp (-γ*s)/14 := by positivity
  refine (Conteo.transfiere (f:=ReinasRealiza.Sitios.fisica M D)
    (g:=aprox M D f) (A:=A) (D:=D) (d:=d) he ?_).trans (le_of_eq (by ring))
  intro V hv' hl
  have hl' : (V.card:ℝ) ≤ d := Nat.cast_le.mpr hl
  exact (localiza (D:=D) hM hσ hp hγ hg hv hv' (hl'.trans hk)
    ((mul_le_mul_of_nonneg_right hl' (by positivity)).trans hq)).2.2.trans (le_of_eq (by ring))

end
end ReinasC2Soportes.Bloque
