import ReinasRefina
namespace ReinasFirmada.Doble
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas ReinasMetas.Malla ReinasDoble.Inversa ReinasTaylor ReinasPaso ReinasAnaliticas ReinasExistencia
open ReinasRefina ReinasRefina.Centros
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2700

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Dos productos en el orden que les corresponde. No se conmutan las matrices. -/
theorem compensa (B T : Matrix ι ι ℝ) (a v : ι → ℝ) :
    (B * (1 + defectoMatriz T B)) *ᵥ a - v - B *ᵥ (a - T *ᵥ v) =
      (defectoMatriz B T) *ᵥ (B *ᵥ a - v) := by
  simp only [defectoMatriz,← Matrix.mulVec_mulVec,Matrix.sub_mulVec, Matrix.one_mulVec,
    Matrix.add_mulVec,Matrix.mulVec_add,Matrix.mulVec_sub]
  abel

theorem pasoUno (h : ℝ) (H J : Matrix ι ι ℝ) :
    pasoInv h (J + ReinasDoble.Inversa.correccion h H J) =
      pasoInv h J * (1 + defectoMatriz (pasoInv h H) (pasoInv h J)) := by
  have eq : defectoMatriz (pasoInv h H) (pasoInv h J) =
      h • (-(ReinasOperador.compone h H J)) := by
    rw [defectoMatriz,pasoProducto,pasoInv,smul_neg]
    abel
  rw [eq, ← abreUno]
  simp only [ReinasOperador.regular,ReinasOperador.serie,ReinasOperador.encadena,
    mul_zero,smul_zero,add_zero]
  exact (pasoProducto h J _).symm

theorem porFilas {X : Matrix ι ι ℝ} {v : ι → ℝ} {B U : ℝ}
    (hf : ReinasGanancia.Filas X B) (hu : 0 ≤ U) (hv : ∀ i, |v i| ≤ U) (i : ι) :
    |(X *ᵥ v) i| ≤ B*U := by
  rw [Matrix.mulVec,dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  apply le_trans _ (mul_le_mul_of_nonneg_right (hf i) hu)
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)

/-- Una vez agrupada la carga, el error que reutiliza a la vez el fallo de
la inversa y el del muestreo se paga con dos potencias del paso. -/
theorem productoDeErrores {h M C L : ℝ} {H J : Matrix ι ι ℝ} (a v : ι → ℝ)
    (hm : MallaInv H J h M C) (hl : 0 ≤ L)
    (he : ∀ i, |(pasoInv h J *ᵥ a - v) i| ≤ L*h) (i : ι) :
    |((pasoInv h (J + ReinasDoble.Inversa.correccion h H J)) *ᵥ a - v -
      (pasoInv h J) *ᵥ (a - pasoInv h H *ᵥ v)) i| ≤ (6*C*L)*h^2 := by
  have hh := hm.positivo
  have hz : ReinasGanancia.Filas (pasoInv h H - pasoInv h H) (0*h^2) := by
    intro j
    simp
  have hf := (defectoDoble hm le_rfl hz).2.2.2.2.1
  rw [pasoUno,compensa]
  exact (porFilas hf (mul_nonneg hl hh.le) he i).trans_eq (by unfold costeT; ring)

variable {n : ℕ} {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}

def Hm (N : NucleoL) (hn : 0<n) := muestraInv (lineaFis (hn:=hn)) N.H
def Jm (N : NucleoL) (hn : 0<n) := muestraInv (lineaFis (hn:=hn)) N.J
def am (P : Perfil) (hn : 0<n) (i : Etiqueta n hn) := areaHoja P (lineaFis i)
def vm (P : Perfil) (N : NucleoL) (hn : 0<n) (i : Etiqueta n hn) :=
  am P hn i + potencial P N (lineaFis i)

theorem cotasMalla (hN : nucleoFisicoJ P N) :
    ∃ M C : ℝ, 0 ≤ M ∧ 0 ≤ C ∧ ∀ {n : ℕ} (hn : 0<n),
      MallaInv (Hm N hn) (Jm N hn) (1/(n:ℝ)) M C := by
  obtain ⟨δ,hδ,_,d⟩ := datosFisicos hN.choose
  obtain ⟨W,M,he,hc,hq,hk,hM,t⟩ := mallaFisica hN.choose d
  have hj : N.J = W.J := unicaJ hN ⟨hN.choose,he,hc,hq,hk⟩
  have hh : N.H = W.H := hN.choose_spec.1.trans he.symm
  refine ⟨_,_,(t 1 (by decide)).mayor,(t 1 (by decide)).coste,?_⟩
  intro n hn
  unfold Hm Jm
  rw [hh,hj]
  exact t n hn

theorem bruto (hN : nucleoFisicoJ P N) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {n : ℕ} (hn : 0<n) (i : Etiqueta n hn),
      |(pasoInv (1/(n:ℝ)) (Jm N hn) *ᵥ am P hn - vm P N hn) i| ≤ L*(1/(n:ℝ)) := by
  obtain ⟨L,B,hl,hb,h⟩ := regularRespuesta hN
  refine ⟨12*L+100*B, by positivity, ?_⟩
  intro n hn i
  obtain ⟨hi,hp,hf⟩ := h _ (dominioMuestra hn i)
  have t := reglaHoja hn _ hl hb hi hp hf
  simp only [pasoInv,Matrix.add_mulVec,Matrix.one_mulVec,Matrix.smul_mulVec_assoc,
    Pi.sub_apply,Pi.add_apply,vm,Pi.smul_apply,smul_eq_mul,add_sub_add_left_eq_sub]
  simpa only [Matrix.mulVec,dotProduct,Jm,muestraInv,Matrix.of_apply,am,funcionRespuesta,
    potencial, mul_one_div] using t

end
end ReinasFirmada.Doble

