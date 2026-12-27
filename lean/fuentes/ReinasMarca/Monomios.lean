import ReinasMarca.Numerador
import ReinasMarca.Etiquetas
import ReinasMarca.Fuentes
import ReinasMarca.Paridad

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
open ReinasRecorte ReinasCorrespondencia ReinasInserta ReinasExtraccion

variable {U Y : Atomos} {L R C : Finset ℕ} {s : ℕ}
    {P : ℂ → ℂ} {x : Finset ℕ → ℂ → ℂ}

/-- El peso antes de borrar las etiquetas. Se conservan las colisiones
    tanto sobre los ejes como sobre las diagonales. -/
def integra (L R C : Finset ℕ) (g : ℕ) (v : ℕ → ℕ) : ℂ :=
  (leeW (2*g) (expFis accionVW * evaluaSitios L (R ∪ C) v (factorEn R C)
    (mitad*(invEje (varV+varW)+invEje (varV-varW))) (PowerSeries.X^2 * mitad)) : ℂ)

theorem anulaChoque (H : FondoAxial U L R C s) (g : ℕ) (v : ℕ → ℕ)
    (h : ¬∀ i ∈ L, v i ≤ 1) : integra L R C g v = 0 := by
  push_neg at h
  obtain ⟨i,hi,hv⟩ := h
  rw [integra,mataRepeticion (union_subset H.filas H.cols) _ _ _ hi hv,
    mul_zero,leeW,map_zero,wick_cero,Complex.ofReal_zero]

def diferenciaPeso (x : Finset ℕ → ℂ → ℂ) (e : Finset ℕ) (z : ℂ) := x e z - x e 0
def leeProducto (P : ℂ → ℂ) (r : ℝ) (k : ℕ) (f : ℂ → ℂ) :=
  ((2*r)^k) • jet (fun z => f z * Complex.exp (P 0 - P z)) k

theorem productoComun (x : Finset ℕ → ℂ → ℂ) (Y : Atomos) :
    ∏ e ∈ Y, diferenciaPeso x e = cambio x Y := by
  funext z
  rw [Finset.prod_apply]
  rfl

/-- Desarrollo etiquetado del exponencial de las inserciones. -/
def exponencialMarcada (U : Atomos) (L R C : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (r : ℝ) (k g : ℕ) :=
  ∑ l ∈ range ((fibrasFila U L).card+1), (l.factorial:ℂ)⁻¹ *
    ∑ f : Fin l → ↥(fibrasFila U L),
      integra L R C g (usos univ (fun j => (f j).val)) *
        leeProducto P r k (∏ j, diferenciaPeso x (f j).val)

theorem sumaSinOrden (H : FondoAxial U L R C s) (hv : ∀ e ∈ U, e.Nonempty)
    (x : Finset ℕ → ℂ → ℂ) (P : ℂ → ℂ) (r : ℝ) :
    exponencialMarcada U L R C x P r = numerador U L R C x P r := by
  funext k g
  refine (expEtiquetas (fibrasFila U L) L id (diferenciaPeso x)
    (leeProducto P r k) (integra L R C g) (fun _ he => (mem_filter.mp he).2)
    (fun e he => hv e (mem_filter.mp he).1) (anulaChoque H g)).trans ?_
  unfold numerador
  refine sum_congr rfl fun Y _ => ?_
  rw [productoComun]
  rfl

theorem factorConNombres (H : FondoAxial U L R C s) (hv : ∀ e ∈ U, e.Nonempty)
    (hp : AnalyticAt ℂ P 0) (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0)
    (r : ℝ) (k : ℕ) :
    exponencialMarcada U L R C x P r k =
      estrella (exponencialMarcada U L R C x P r 0)
        (brutaG (bruta U L x P (cuentaFila R) r) k) := by
  rw [sumaSinOrden H hv, factorialFisico H hp hx]

theorem imparSitios (H : FondoAxial U L R C s) (hy : Y ⊆ fibrasFila U L) (k : ℕ) :
    leeW (2*k+1) (fuente L R C Y) = 0 := by
  rw [porSitio H hy]
  split
  · rw [leeResta,show leeW (2*k+1) (integrando (cuentaFila R Y)) = 0 from imparFisico _ k]
    cases k with
    | zero =>
      rw [leeW,show 2*0+1 = 0+1 by rfl,pow_two,mul_assoc,PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_zero_eq_constantCoeff_apply,map_mul,PowerSeries.constantCoeff_X,
        zero_mul,wick_cero,sub_zero]
    | succ k =>
      rw [show 2*(k+1)+1 = 2*k+1+2 by omega,leeW,leeExpX,leeNatPor,wick_nat]
      rw [show wick (PowerSeries.coeff PolVW (2*k+1) (integrando (cuentaFila R Y))) = 0
            from imparFisico _ k,mul_zero,sub_zero]
  · rw [leeW,map_zero,wick_cero]
theorem factorialLocal (H : FondoAxial U L R C s) (hy : Y ⊆ fibrasFila U L)
    (g : ℕ) :
    leeW (2*g) (fuente L R C Y) = if cabe U L Y then
      ∑ i ∈ range (g+1), ReinasOperador.coefIns (cuentaFila R Y) i * momento 0 (g-i)
      else 0 := by
  rw [leeSitio H hy,ReinasOperador.marcaFormal momento recurrencia]

/-- A una sola inserción le corresponde el mismo peso que al fondo
    libre. Eliminar el contacto cambia ya el primer coeficiente. -/
theorem conYSinContacto :
    (∀ g, ReinasOperador.marca momento 1 g = momento 0 g) ∧
    momento 1 1 - momento 0 1 = 1 := by
  refine ⟨recurrencia 0,?_⟩
  have e : momento 1 1 - (1:ℕ)*momento 1 0 = momento 0 1 := recurrencia 0 1
  rw [momentoInicial, Nat.cast_one,one_mul] at e
  rw [← e]
  ring

end
end ReinasMarca
