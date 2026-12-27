import ReinasPuente.ImplicitaMeta
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {r s : ℕ}

/-- Se corrige x por la lectura de w. La identidad de fila de la
inversa local deja en el margen únicamente la dirección de calibre.
Al emparejar con ella se obtiene cero, pues g se lee cero en todos los
átomos. No hace falta acotar la inversa ni elegir bases del núcleo. -/
theorem anulaCalibre {a : Fin s → Finset (Fin r)}
    {q x : Fin s → ℝ} {g w : Fin r → ℝ}
    (hnula : ∀ k, ReinasMascara.lectura a g k = 0) (hg : (∑ j, g j ^ 2) ≠ 0)
    (hw : Matrix.mulVec (Matrix.of (corregida a q g)) w = ReinasMascara.margen a univ x) :
    ∀ i, (∑ k ∈ univ.filter (fun k => i ∈ a k),
      (x k - q k * ReinasMascara.lectura a w k)) = 0 := by
  let y (k : Fin s) := x k - q k * ReinasMascara.lectura a w k
  let S := ∑ j, g j ^ 2
  let u := ∑ j, g j * w j
  have he (j : Fin r) : ReinasMascara.margen a univ y j = g j * u / S := by
    have h := fc_fila a q g w j
    rw [hw] at h
    unfold ReinasMascara.margen y
    rw [sum_sub_distrib]
    change ReinasMascara.margen a univ x j - _ = _
    rw [h, add_sub_cancel_left]
  have h0 : u = 0 := by
    calc
      u = S * u / S := (mul_div_cancel_left₀ u hg).symm
      _ = ∑ j, ReinasMascara.margen a univ y j * g j := by
        unfold S
        rw [sum_mul,sum_div]
        refine sum_congr rfl fun j _ => ?_
        rw [he]
        unfold S
        ring
      _ = 0 := by
        rw [← ReinasMascara.parMargen (fun _ _ => subset_univ _)]
        simp [hnula]
  intro i
  change ReinasMascara.margen a univ y i = 0
  rw [he,h0,mul_zero,zero_div]

/-- Para cualquier matriz Y se obtiene una aplicación lineal
x ↦ x − diag(q) Aᵀ Y A x, con A la matriz de incidencia. -/
def restaMargen (a : Fin s → Finset (Fin r)) (q : Fin s → ℝ)
    (Y : Matrix (Fin r) (Fin r) ℝ) : (Fin s → ℝ) →ₗ[ℝ] (Fin s → ℝ) where
  toFun x k := x k - q k * ReinasMascara.lectura a
    (Y.mulVec (ReinasMascara.margen a univ x)) k
  map_add' x y := by
    have he : ReinasMascara.margen a univ (x+y) =
        ReinasMascara.margen a univ x + ReinasMascara.margen a univ y := by
      funext i
      simp only [ReinasMascara.margen,Pi.add_apply,sum_add_distrib]
    funext k
    simp only [he,Matrix.mulVec_add,Pi.add_apply,ReinasMascara.lectura,sum_add_distrib]
    ring
  map_smul' t x := by
    have he : ReinasMascara.margen a univ (t • x) = t • ReinasMascara.margen a univ x := by
      funext i
      simp only [ReinasMascara.margen,Pi.smul_apply,smul_eq_mul,mul_sum]
    funext k
    simp only [he,Matrix.mulVec_smul,Pi.smul_apply,ReinasMascara.lectura,smul_eq_mul,
      RingHom.id_apply,← mul_sum]
    ring

/-- El único uso del determinante es garantizar que W W⁻¹ = I.
La positividad de las masas y la cota de la inversa no se necesitan
para construir esta aplicación en dimensión finita. -/
theorem proyectorRaiz {n : ℕ} {q : VectorR n} (hn : 0 < n)
    (_hq : EsPunto n (raiz n) 0 q) (hd : 0 < detFis n)
    (he : q = familiaRaiz n 0) : ∃ P, EsProyector n q P := by
  let a := inc n (raiz n)
  let g := polar n (raiz n)
  let W := Matrix.of (corregida a q g)
  have hW : 0 < W.det := by
    unfold W
    rw [he,familiaRaiz,mul_zero]
    exact hd
  have hWI : W * W⁻¹ = 1 := Matrix.mul_nonsing_inv W (isUnit_iff_ne_zero.mpr hW.ne')
  have hg : (∑ j, g j ^ 2) ≠ 0 := by
    unfold g
    rw [polarRaiz]
    positivity
  refine ⟨LinearMap.toContinuousLinearMap (restaMargen a q W⁻¹),?_⟩
  intro x
  let w := (W⁻¹).mulVec (ReinasMascara.margen a univ x)
  have hw : W.mulVec w = ReinasMascara.margen a univ x := by
    unfold w
    rw [Matrix.mulVec_mulVec,hWI,Matrix.one_mulVec]
  refine ⟨anulaCalibre (fq_nula n (raiz n)) hg hw,w,?_⟩
  intro k
  change x k - (x k - q k * ReinasMascara.lectura a w k) = _
  rw [sub_sub_cancel]

theorem leyProyector : LeyProyector := by
  intro n q hn hq hd he
  exact proyectorRaiz hn hq hd he


end
end ReinasPuente
