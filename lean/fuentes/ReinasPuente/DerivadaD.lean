import ReinasPuente.SuaveMeta

namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000

variable {n : ℕ}

/-- Aporte de una casilla al margen de cualquiera de sus cuatro líneas.
En los átomos de vacancia la respuesta coincide con la masa. -/
def aporteDiag (n : ℕ) (a : Ind n (raiz n)) : ℝ :=
  if (inc n (raiz n) a).card = 4 then
    3 * (n:ℝ) * (puntoEscala n (raiz n) 0 a)^2 else 0

/-- Se resta la masa antes de derivar, de modo que su derivada desaparece
en cada átomo por separado. -/
theorem derivadaExceso (h : RegularEnRaiz n) (a : Ind n (raiz n)) :
    HasDerivAt (fun t => respuestaEscala n t a - familiaRaiz n t a) (aporteDiag n a) 0 := by
  by_cases ha : (inc n (raiz n) a).card = 4
  · let q : ℝ → ℝ := fun t => familiaRaiz n t a
    have hd : HasDerivAt q (deriv q 0) 0 :=
      ((h.suave a).differentiableAt (by norm_num)).hasDerivAt
    have hp := (hasDerivAt_id' (0:ℝ)).const_mul (n:ℝ)
    have hf := hd.mul ((hp.mul hd).const_sub 1)
    have hg := (((hp.const_mul 4).mul hd).const_sub 1)
    have hh := (hf.div hg (by simp)).sub hd
    simp only [aporteDiag,respuestaEscala,ha,if_true]
    convert hh using 1
    simp only [q,familiaRaiz,mul_zero,zero_mul,sub_zero,one_pow,div_one]
    ring
  · simpa [aporteDiag,respuestaEscala,ha] using hasDerivAt_const (0:ℝ) (0:ℝ)

/-- Sobre la trayectoria física, lo restado suma exactamente uno en cada
línea, contando también la vacante en las oblicuas. -/
theorem derivadaLineaDiag (h : RegularEnRaiz n) (i : Fin (raiz n).card) :
    HasDerivAt (fun t => Real.log (cruce (inc n (raiz n)) univ (respuestaEscala n t) i i))
      (∑ a ∈ univ.filter (fun a => i ∈ inc n (raiz n) a), aporteDiag n a) 0 := by
  let S := univ.filter (fun a => i ∈ inc n (raiz n) a)
  have hm : HasDerivAt (fun t => 1 + ∑ a ∈ S, (respuestaEscala n t a - familiaRaiz n t a))
      (∑ a ∈ S, aporteDiag n a) 0 :=
    (HasDerivAt.sum (u := S) (A := fun a t => respuestaEscala n t a - familiaRaiz n t a)
      (A' := aporteDiag n) (fun a _ => derivadaExceso h a)).const_add 1
  have hg : HasDerivAt (fun t => cruce (inc n (raiz n)) univ (respuestaEscala n t) i i)
      (∑ a ∈ S, aporteDiag n a) 0 := by
    apply hm.congr_of_eventuallyEq
    filter_upwards [h.punto] with t ht
    have eq : (∑ a ∈ S, familiaRaiz n t a) = 1 := ht.eq i (mem_univ _)
    rw [sum_sub_distrib,eq]
    simp only [cruce,and_self,S]
    ring
  have h₀ : cruce (inc n (raiz n)) univ (respuestaEscala n 0) i i = 1 := by
    have eq := h.punto.self_of_nhds.eq i (mem_univ _)
    simpa only [fo_respuestaCero,cruce,and_self,familiaRaiz,mul_zero] using eq
  have hh := hg.log (by rw [h₀]; norm_num)
  rw [h₀,div_one] at hh
  exact hh

/-- Cada casilla aparece en cuatro líneas, cada vacante aporta cero. -/
theorem sumaAporteDiag (n : ℕ) :
    (∑ i, ∑ a ∈ univ.filter (fun a => i ∈ inc n (raiz n) a), aporteDiag n a) =
      12 * (n:ℝ) * M₂fis n := by
  simp_rw [sum_filter]
  rw [sum_comm, M₂fis,casillasDos,mul_sum]
  apply sum_congr rfl
  intro a _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
  unfold aporteDiag
  split
  next ha => rw [ha]; norm_num; ring
  next => ring

theorem derivadaD {n : ℕ} (_hn : 0 < n) (h : RegularEnRaiz n) :
    HasDerivAt (diagEscala n) (12 * (n:ℝ) * M₂fis n) 0 := by
  rw [← sumaAporteDiag]
  exact HasDerivAt.sum (A := fun i t =>
    Real.log (cruce (inc n (raiz n)) univ (respuestaEscala n t) i i))
    (A' := fun i => ∑ a ∈ univ.filter (fun a => i ∈ inc n (raiz n) a), aporteDiag n a)
    (fun i _ => derivadaLineaDiag h i)

end
end ReinasPuente

