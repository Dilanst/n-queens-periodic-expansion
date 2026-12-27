import ReinasC2Restos

/-! Artículo 6, identidad factorial. Se resuelve la recurrencia de la
inserción ordinaria a altura h. La misma normalización da la marcada,
sin imponer el momento físico como una segunda hipótesis. -/
namespace ReinasC2Pesos.Formula
open Finset ReinasRecorte ReinasCorrespondencia ReinasUnica ReinasComponentes
open ReinasC2Respuesta
open ReinasMarca (momento)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 3200

def t (h : ℕ) : Aux := 1 - (h:Aux)*PowerSeries.X
def denominador (h : ℕ) : Aux := 2*(t h * t h)
def factor (h : ℕ) : Aux := (2*t h + PowerSeries.X) * (denominador h)⁻¹

theorem unidad (h : ℕ) : PowerSeries.constantCoeff ℂ (denominador h) ≠ 0 := by
  simp [denominador,t]
  rw [show (2 : Aux) = 1+1 by ring, map_add, map_one]
  norm_num

theorem paso (h : ℕ) : Fuente.normal (h+1) = Fuente.normal h * factor h := by
  have e : Fuente.normal (h+1) * denominador h =
      Fuente.normal h * (2*t h + PowerSeries.X) := by
    unfold denominador t
    linear_combination ReinasC2Articulo.Insercion.ordinariaNormal h
  rw [factor, ← mul_assoc, ← e, mul_assoc, PowerSeries.mul_inv_cancel _ (unidad h), mul_one]

/-- Los h factores proceden de los h ejes ocupados. No son h sitios
cuando un átomo tiene varias filas. -/
theorem ordinaria (h : ℕ) : Fuente.normal h = ∏ i ∈ range h, factor i := by
  induction h with
  | zero => simp [Fuente.normalCero]
  | succ h ih => rw [paso,ih,prod_range_succ]

/-- Misma unidad ordinaria para ambos sectores, incluso en h=0. -/
def respuesta (m : Bool) (h : ℕ) : Aux :=
  let A := ∏ i ∈ range h, factor i
  if m then Fuente.fact h * Fuente.escala - A else A

theorem reconstruccion (m : Bool) (h : ℕ) :
    respuesta m h * Fuente.sin 0 = if m then Fuente.dif h else Fuente.sin h := by
  have ec : (Fuente.sin 0)⁻¹ * Fuente.sin 0 = 1 := by
    rw [mul_comm, PowerSeries.mul_inv_cancel _ Fuente.regular]
  simp only [respuesta, ← ordinaria, ← Fuente.compensada,add_sub_cancel_left]
  cases m <;> simp only [Bool.false_eq_true,if_false,if_true,Fuente.delta,
    Fuente.normal,mul_assoc,ec,mul_one]

def escalar (m : Bool) (h g : ℕ) : ℂ :=
  PowerSeries.coeff ℂ g (respuesta m h * Fuente.sin 0)

theorem leeEscalar (m : Bool) (h g : ℕ) :
    escalar m h g = if m then diferenciaW h g else brutoW h g := by
  rw [escalar,reconstruccion]
  cases m <;> simp only [Bool.false_eq_true,if_false,if_true,Fuente.dif,
    Fuente.sin,PowerSeries.coeff_mk]

/-- La entrada física sólo interviene por la suma de los soportes
legales con h filas ocupadas. -/
def masa (b : Serie2) (m : Bool) (k g : ℕ) : ℂ :=
  ∑ h ∈ range (k+1), escalar m h g * b k h

theorem masaU (b : Serie2) : masa b false = fondoW b := by
  funext k g
  simp only [masa,leeEscalar,Bool.false_eq_true,if_false,fondoW]

theorem masaV (b : Serie2) : masa b true = marcaWick b := by
  funext k g
  simp only [masa,leeEscalar,if_true,diferenciaW,sub_mul,sum_sub_distrib,
    marcaWick,conContacto,fondoW]

theorem vacia (b : Serie2) (a : ℕ) : masa b true a 0 = 0 := by
  rw [masaV,marcaCero]

end
end ReinasC2Pesos.Formula
