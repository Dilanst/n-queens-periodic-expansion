import ReinasGanancia.EnunciadosPuente
import ReinasGanancia.Avance
import ReinasGanancia.Seccion
import ReinasTaylor.Exterior
namespace ReinasGanancia
open ReinasTaylor Set ReinasExistencia
theorem seccionesAdmisibles : LeySeccionesAdmisibles := seccionesAdmisiblesCon regularidad
theorem secciones : LeySecciones := seccionesCon regularidad
theorem seccion : LeySeccion := seccionCon regularidad

theorem conservaEscala : LeyEscala := by
  intro g q hq
  let c := escala g q hq
  have hqR : (0:ℝ) < q := by exact_mod_cast hq
  have r (z : ℤ) : ((q*z:ℤ):ℝ)/((q*g.D:ℤ):ℝ) = (z:ℝ)/g.D := by
    push_cast
    exact mul_div_mul_left _ _ hqR.ne'
  refine ⟨r g.A,r g.C,?_⟩
  intro f
  funext n
  have iz (d : Malla) (i : ℤ) : d.ini n ≤ i ↔ d.A*n < i*d.D+d.E := by
    have hh : (d.A*n-d.E)/d.D < i ↔ d.A*n-d.E < i*d.D := Int.ediv_lt_iff_lt_mul d.positivo
    unfold Malla.ini
    omega
  have de (d : Malla) (i : ℤ) : i < d.fin n ↔ i*d.D+d.E < d.C*n := by
    have hh : i ≤ (d.C*n-d.E-1)/d.D ↔ i*d.D ≤ d.C*n-d.E-1 :=
      Int.le_ediv_iff_mul_le d.positivo
    unfold Malla.fin
    omega
  have m1 (i : ℤ) : c.ini n ≤ i ↔ g.ini n ≤ i := by
    rw [iz,iz]
    change q*g.A*n < i*(q*g.D)+q*g.E ↔ _
    rw [show i*(q*g.D)+q*g.E = q*(i*g.D+g.E) by ring,mul_assoc q _ (n:ℤ),mul_lt_mul_iff_of_pos_left hq]
  have m2 (i : ℤ) : i < c.fin n ↔ i < g.fin n := by
    rw [de,de]
    change i*(q*g.D)+q*g.E < q*g.C*n ↔ _
    rw [show i*(q*g.D)+q*g.E = q*(i*g.D+g.E) by ring,mul_assoc q _ (n:ℤ),mul_lt_mul_iff_of_pos_left hq]
  have ei := le_antisymm ((m1 _).mpr le_rfl) ((m1 _).mp le_rfl)
  have ef : c.fin n = g.fin n := by
    have h1 := m2 (c.fin n)
    have h2 := m2 (g.fin n)
    omega
  have es : (c.E:ℝ)/c.D = (g.E:ℝ)/g.D := r g.E
  change c.suma f n = _
  unfold Malla.suma Malla.inicio Malla.cuenta
  rw [es,ef,ei]

theorem completaCon (hd : LeyDivide) (ha : LeyAlinea) : LeyCompleta := by
  intro P g L hp hr he p
  obtain ⟨q,hq,clean⟩ := ha g L hr he (p+1)
  have uno (f : ℝ → ℝ) (hf : ∀ i : ℤ, q*g.A ≤ i → i < q*g.C →
      let c := celda (q*g.D) (q*g.E) i (mul_pos hq g.positivo)
      ∃ M, Uniforme (p+1) c.iz c.de M f) : Piezas p (g.suma f) := by
    rw [← (conservaEscala g q hq).2.2 f]
    apply hd
    intro i h1 h2
    obtain ⟨M,hu⟩ := hf i h1 h2
    exact Piezas.tramo _ _ M hu
  constructor
  · refine uno _ ?_
    intro i h1 h2
    let c := celda (q*g.D) (q*g.E) i (mul_pos hq g.positivo)
    obtain ⟨M,hu,_⟩ := seccion hp (datosRed c).1 (clean i h1 h2)
    exact ⟨M,hu⟩
  intro activo e
  refine uno _ ?_
  intro i h1 h2
  let c := celda (q*g.D) (q*g.E) i (mul_pos hq g.positivo)
  obtain ⟨M,_,hv⟩ := seccion hp (datosRed c).1 (clean i h1 h2)
  exact ⟨M+|e|,hv activo e⟩

end ReinasGanancia
