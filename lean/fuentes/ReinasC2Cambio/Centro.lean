import ReinasC2Cambio.Factorial
import ReinasC2Cambio.Recta
import ReinasC2Cambio.Binomio
import ReinasC2Cambio.Suma
import ReinasC2Cambio.Unica
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

namespace ReinasC2Cambio.Centro
open ReinasC2Radios.Traslado ReinasC2Campo ReinasC2Paso
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasEmpareja.Local (Sitio)
open Finset Filter Topology Metric
open scoped Classical NNReal ENNReal
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600

variable {s : ℕ} {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
  {ζ χ δ : ℝ} {P : ReinasC2Gamma.Carta.Datos A M ζ χ δ}

open Suma Unica

theorem original (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)
    (hs : 0 < s) (hz : 0 < ζ) (x : Punto s)
    (hx : radio ζ/s * masa x < 1) :
    HasSum (fun r : ℕ => ∑ i : Fin r → Sitio s, origen P r i * ∏ j, x (i j)) (L P x) := by
  refine ((Recta.recta P hs hz x hx).add (Factorial.palabras x)).congr_fun ?_
  intro r
  simp only [origen,add_mul,sum_add_distrib,Pi.add_apply]

theorem traslada (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)
    (hs : 0 < s) (hz : 0 < ζ) (hb : 0 < χ)
    {y z : Punto s} (hy : radio ζ/s * masa y ≤ 1/4)
    (hyz : radio ζ/s * (masa y + masa z) ≤ 3/4) :
    HasSum (Unica.todos (origen P) y z) (L P (y+z)) := by
  have hr := (zero_lt_one.trans_le (radioPos ζ)).le
  have hu := origenPrecio P hs hz hb (radioPos ζ)
    (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _)
  have ht : masa (y+z) ≤ masa y + masa z := by
    unfold masa
    rw [← sum_add_distrib]
    exact sum_le_sum fun i _ => abs_add_le _ _
  have hx : radio ζ/s * masa (y+z) < 1 :=
    ((mul_le_mul_of_nonneg_left ht (by positivity)).trans hyz).trans_lt (by norm_num)
  have h₀ : HasSum (fun r : ℕ => ∑ q ∈ antidiagonal r, par (origen P) y z q)
      (L P (y+z)) := (original P hs hz _ hx).congr_fun fun r =>
    (Binomio.binomio _ (simetriaOrigen P hs hz) y z r).symm
  have h := suma (by positivity) hr hu hyz
  rw [h₀.tsum_eq] at h
  refine h.prod_fiberwise fun l => ?_
  exact hasSum_sum (s:=univ)
    (f := fun i j => termino (origen P) (esc y) l i j ∅ * ∏ k, z (i k))
    (a := fun i => coef (origen P) y l i * ∏ k, z (i k))
    fun i _ => (Suma.fila (by positivity) hr hu hy l i).hasSum.mul_right _

theorem lectura (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)
    (hs : 0 < s) (hz : 0 < ζ) (hb : 0 < χ)
    {y : Punto s} (hy : radio ζ/s * masa y ≤ 1/4) (z : Punto s) (n : ℕ) :
    (n.factorial:ℝ) * Unica.todos (origen P) y z n =
      iteratedFDeriv ℝ n (L P) y (fun _ => z) := by
  refine coeficientes (analiticaReal P hs hz hy) z _ ?_ n
  have hc : ContinuousAt (fun t : ℝ => radio ζ/s * (masa y + masa (t • z))) 0 := by
    unfold masa
    simp only [Pi.smul_apply,smul_eq_mul]
    fun_prop
  have h0 : radio ζ/s * (masa y + masa ((0:ℝ) • z)) < 3/4 := by
    simpa [masa] using (hy.trans_lt (show (1:ℝ)/4 < 3/4 by norm_num))
  filter_upwards [hc.eventually (gt_mem_nhds h0)] with t ht
  exact (traslada P hs hz hb hy (z:=t • z) (le_of_lt ht)).congr_fun
    fun k => (Unica.escala _ _ _ _ k).symm

theorem hessiana (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)
    (hs : 0 < s) (hz : 0 < ζ) (hb : 0 < χ)
    {y : Punto s} (hy : radio ζ/s * masa y ≤ 1/4) (i j : Sitio s) :
    fderiv ℝ (fun x => G P x i) y (Campo.t {j}) = H (origen P) (esc y) i j ∅ := by
  have ha := analiticaReal P hs hz hy
  rw [segunda ha]
  refine recupera (simetriaOrigen P hs hz) _ ha.contDiffAt.isSymmSndFDerivAt_of_omega
    (fun z => ?_) i j
  simpa [iteratedFDeriv_two_apply,Nat.factorial] using lectura P hs hz hb hy z 2

theorem resto (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)
    (hs : 0 < s) (hz : 0 < ζ) (hb : 0 < χ)
    {y z : Punto s} (hy : radio ζ/s * masa y ≤ 1/4)
    (hyz : radio ζ/s * (masa y + masa z) ≤ 3/4) :
    HasSum (Palabra.eval z ∅ (b (origen P) (esc y)))
      (L P (y+z) - L P y - ∑ i, G P y i*z i) := by
  have ha := analiticaReal P hs hz hy
  have h0 : Unica.todos (origen P) y z 0 = L P y := by
    simpa only [iteratedFDeriv_zero_apply,Nat.factorial_zero,Nat.cast_one,one_mul] using
      lectura P hs hz hb hy z 0
  have h1 : Unica.todos (origen P) y z 1 = ∑ i, G P y i*z i := by
    have h : Unica.todos (origen P) y z 1 = fderiv ℝ (L P) y z := by
      simpa [iteratedFDeriv_one_apply] using lectura P hs hz hb hy z 1
    have he : z = ∑ i, z i • Campo.t {i} := by
      funext i
      simp [Finset.sum_apply,Campo.t,mul_ite]
    rw [h]
    refine (congrArg (fderiv ℝ (L P) y) he).trans ?_
    rw [map_sum]
    exact sum_congr rfl fun i _ => by simp only [gradiente P _ ha.differentiableAt,
      map_smul,smul_eq_mul,mul_comm]
  rw [← h0, ← h1]
  refine (((traslada P hs hz hb hy hyz).sub
    (hasSum_ite_eq 0 (Unica.todos (origen P) y z 0))).sub
    (hasSum_ite_eq 1 (Unica.todos (origen P) y z 1))).congr_fun ?_
  intro n
  by_cases hn : 2 ≤ n
  · simp [b,Palabra.eval,Unica.todos,coef,hn,show n ≠ 0 by omega,show n ≠ 1 by omega]
  · obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
    all_goals simp [b,Palabra.eval]

theorem cambio (P : ReinasC2Gamma.Carta.Datos A M ζ χ δ)
    (hs : 0 < s) (hz : 0 < ζ) (hb : 0 < χ) : Cambio P := by
  intro y hy
  exact ⟨hessiana P hs hz hb hy, fun _ h => resto P hs hz hb hy h⟩

end
end ReinasC2Cambio.Centro
