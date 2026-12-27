import ReinasTransferencias.Wick
import ReinasTransferencias.Fisicas

/-! La ecuación del vacío a partir de Jacobi. Una inserción cuadrática
distingue sus dos patas y suma sobre una sola etiqueta física. -/
namespace ReinasContraccion.Vacio
open ReinasTransferencias ReinasNudos ReinasCatalogo ReinasCatalogo.Masa
open ReinasDiscos.Ancla ReinasFisica.Coordenadas Finset Filter
open scoped Classical Topology
noncomputable section
section Trabajo
set_option maxHeartbeats 1800000
set_option maxRecDepth 2400

variable {k : ℕ} (Y : Fin k → Fin k → ℝ)

theorem intacta (t : Lado k) : viva (0 : E k) t = 1 := by
  cases t <;> simp [viva,eje]

theorem denominador (z : ℂ) :
    Disco.den 0 (Canonico.axial Y) z = 1 + z • Canonico.axial Y := by
  have h : Matrix.diagonal (viva (0 : E k)) = 1 := by
    ext i j
    simp [Matrix.diagonal_apply,Matrix.one_apply,intacta]
  rw [Disco.den,Disco.base,h,mul_one]

theorem rama :
    ∀ᶠ z : ℂ in 𝓝 0, Complex.exp (-2 * logRaiz Y z) =
        (Disco.den 0 (Canonico.axial Y) z).det := by
  filter_upwards [eventually_all.mpr (Wick.ejeLog Y)] with z hz
  rw [denominador,Fisicas.axial,logRaiz,show ∀ u : ℂ, -2 * (-u/2) = u from fun u => by ring,
    Complex.exp_sum,productoModos]
  exact prod_congr rfl fun i _ => Complex.exp_log (Complex.slitPlane_ne_zero (hz i))

theorem regular : AnalyticAt ℂ (logRaiz Y) 0 := by
  unfold logRaiz
  apply AnalyticAt.fun_div _ analyticAt_const (by norm_num : (2:ℂ) ≠ 0)
  apply AnalyticAt.neg
  apply Finset.analyticAt_sum
  intro i _
  exact (analyticAt_const.fun_sub ((analyticAt_id.fun_pow 2).fun_mul analyticAt_const)).clog
    ((Wick.ejeLog Y i).self_of_nhds)

theorem derivada :
    deriv (raiz Y) =ᶠ[𝓝 0] fun z =>
      raiz Y z * (-(Jacobi.tr 0 (Canonico.axial Y) z) / 2) := by
  filter_upwards [(rama Y).eventually_nhds,(regular Y).eventually_analyticAt,Wick.invertible Y]
    with z he hf hz
  have hu : IsUnit (Disco.den 0 (Canonico.axial Y) z) := by
    rw [denominador,Matrix.isUnit_iff_isUnit_det]
    exact isUnit_iff_ne_zero.mpr hz
  have h := Jacobi.logaritmo hu hf.differentiableAt he
  have hd : deriv (raiz Y) z = raiz Y z * deriv (logRaiz Y) z :=
    hf.differentiableAt.hasDerivAt.cexp.deriv
  rw [hd,h]

theorem pareja (a : ℂ) : Piernas.wick (fun _ _ : Fin 2 => a) 1 univ = a := by
  have h : (univ : Finset (Fin 2)).erase 0 = {1} := by decide
  rw [Wick.apertura (K := fun _ _ : Fin 2 => a) (fun _ _ => rfl) 0 univ (by simp)
    0 (mem_univ _), Wick.abre,h,sum_singleton,Piernas.wick,mul_one]

theorem inserta (z : ℂ) :
    (∑ t : Lado k, Wick.momento Y (fun _ : Fin 2 => t) 1 univ z) =
      z * (raiz Y z * Jacobi.tr 0 (Canonico.axial Y) z) := by
  rw [Jacobi.tr,mul_sum,mul_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [Wick.momento,pareja,Jacobi.Qc,denominador,intacta,mul_one]
  unfold Wick.propagador Canonico.libre
  rw [mul_smul_comm,Matrix.smul_apply,smul_eq_mul,mul_left_comm]

/-- La multiplicación por z conserva el grado del coeficiente y sustituye
la inversa de Jacobi por el propagador de Wick. -/
theorem germen :
    (fun z => z * deriv (raiz Y) z) =ᶠ[𝓝 0] fun z =>
      -(1/2:ℂ) * ∑ t : Lado k, Wick.momento Y (fun _ : Fin 2 => t) 1 univ z := by
  filter_upwards [derivada Y] with z hz
  rw [hz,inserta]
  ring

/-- La recurrencia del vacío se cierra con la suma de los momentos
de dos patas de etiqueta igual, para todo tamaño y todo grado positivo. -/
theorem traza (m : ℕ) :
    ((m+1:ℕ):ℂ) * Wick.escalar Y (m+1) =
      -(1/2:ℂ) * ∑ t : Lado k, Wick.cuenta Y (Wick.escalar Y) (m+1)
        (fun _ : Fin 2 => t) 1 Finset.univ := by
  rw [Nat.cast_add,Nat.cast_one,← Wick.identidad Y]
  change ((m:ℂ)+1) * Lectura.lee (m+1) (raiz Y) = _
  rw [← Wick.leeDeriv (Matriz.raizRegular Y) m,
    ← Wick.desplaza m (Matriz.raizRegular Y).deriv,
    Canonico.lectura (germen Y), Wick.leeConst, Lectura.leeSuma]
  · congr 1
    exact sum_congr rfl fun t _ =>
      Wick.algoritmo Y (m+1) (fun _ : Fin 2 => t) 1 univ (by simp)
  · exact fun _ _ => Wick.regular Y _ _ _

open ReinasInserta (DivisibleOrigen)
open ReinasCatalogo.Lectura (lee)

/-- Sin hipótesis sobre la lista de etiquetas, p contracciones consumen
al menos p grados. -/
theorem ordinario {j p : ℕ} (f : Fin (2*p) → Lado k) (h : j < p) :
    Wick.cuenta Y (Wick.escalar Y) j f p univ = 0 := by
  rw [← Wick.identidad,← Wick.algoritmo Y j f p univ (by simp),
    Wick.arranque Y j p h.le f univ (by simp),if_neg (by omega)]

theorem diagonal (t : Lado k) :
    DivisibleOrigen 2 (fun z => Wick.propagador Y z t t) := by
  have hh : Matriz.R Y 0 t t = 0 := by
    rw [Matriz.valor]
    exact Canonico.nula Y t
  refine ⟨dslope (fun z => Matriz.R Y z t t) 0,
    (Lectura.pendiente (Matriz.regular Y t t)).differentiableAt,?_⟩
  refine Eventually.of_forall fun z => ?_
  have hg : Wick.propagador Y z t t = z * Matriz.R Y z t t := by
    unfold Wick.propagador Canonico.libre Matriz.R Matriz.O
    rw [mul_smul_comm]
    rfl
  change Wick.propagador Y z t t = z^2 * dslope (fun w => Matriz.R Y w t t) 0 z
  rw [hg,sq,mul_assoc,Lectura.diferencia,hh,sub_zero]

/-- En una sola etiqueta todas las parejas son vueltas, de orden dos. -/
theorem vueltas (t : Lado k) {j p : ℕ} (h : j < 2*p) :
    Wick.cuenta Y (Wick.escalar Y) j (fun _ : Fin (2*p) => t) p univ = 0 := by
  let f := fun _ : Fin (2*p) => t
  have hr : DivisibleOrigen 0 (raiz Y) :=
    ⟨raiz Y,(Matriz.raizRegular Y).differentiableAt,Eventually.of_forall fun _ => by simp⟩
  have hp := Corte.porPatas (j := 2)
    (fun z (_ _ : Fin (2*p)) => Wick.propagador Y z t t)
    (fun _ _ => diagonal Y t) p univ
  have hz : DivisibleOrigen (2*p) (fun z => Wick.momento Y f p univ z - 0) := by
    simp only [sub_zero]
    have hv := Corte.producto hr hp
    rw [Nat.zero_add,Nat.mul_comm p 2] at hv
    exact hv
  have he := Lectura.necesaria (g := fun _ => 0) (Wick.regular Y f p univ)
    analyticAt_const hz j h
  have h0 : lee j (fun _ => 0) = 0 := by
    simpa using Lectura.monomio (0:ℂ) j 0
  rw [← Wick.identidad,← Wick.algoritmo Y j f p univ (by simp),he,h0]

/-- Si se excede el corte por exceso, con dos o más etiquetas sobran
parejas, y con una sola etiqueta sobran órdenes de vuelta. -/
theorem exceso {j p v : ℕ} (hv : 0 < v) (h : j+v < p+2)
    (c : Composition (2*p)) (hc : c ∈ Piernas.grados p v)
    (f : Fin c.length → Lado k) :
    Wick.cuenta Y (Wick.escalar Y) j (fun i => f (c.index i)) p univ = 0 := by
  by_cases h1 : v = 1
  · have hl : c.length = 1 := (mem_filter.mp hc).2.1.trans h1
    let i : Fin c.length := ⟨0,by omega⟩
    have hf : (fun a => f (c.index a)) = (fun _ : Fin (2*p) => f i) := by
      funext a
      apply congrArg f
      apply Fin.ext
      have h₁ := i.isLt
      have h₂ := (c.index a).isLt
      omega
    have hp := Piernas.longitud hc
    rw [hf]
    exact vueltas Y (f i) (by omega)
  · exact ordinario Y _ (by omega)

end Trabajo
end
end ReinasContraccion.Vacio
