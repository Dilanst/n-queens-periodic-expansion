import ReinasTramo.Normal
import ReinasTramo.PerfilDiag
import ReinasPuente.Campo
import ReinasPuente.Origen

namespace ReinasTramo
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasPuente ReinasMomentos ReinasCoste
noncomputable section
open scoped Classical
set_option maxHeartbeats 3500000

variable {n : ℕ}

/-- La normalización por cruces desaparece en cero por equilibrio. -/
theorem normalCero (hn : 0 < n) (hq : ∃ q, EsPunto n (raiz n) 0 q) :
    normal n 0 = Complex.ofRealHom.mapMatrix
      ((1 + matH n (casillaRaiz n)).submatrix (equivRaiz hn) (equivRaiz hn)) := by
  rw [← identificaW hn hq]
  have hmass : (fun e => masaPoisson n (raiz n) (enumera (atomos n (raiz n)) e)) =
      puntoEscala n (raiz n) 0 := funext (fp_pesoEnumera n (raiz n) _)
  rw [matrizW,hmass]
  ext i j
  have hc : cruce (inc n (raiz n)) univ (respuestaEscala n 0) i i = 1 := by
    simpa only [fo_respuestaCero,cruce,and_self] using (puntoElegido hq).eq i (mem_univ _)
  rw [normal,Matrix.of_apply,hc,div_one,fo_respuestaCero]
  rfl

/-- Transporte exacto de la forma, incluido su modo de calibre. -/
theorem brechaIndices {r : ℕ} {κ : ℝ} {x : Fin n → Fin n → ℝ}
    (e : Fin r ≃ LinFis n) (hb : BrechaFis κ 5 n x) (v : Fin r → ℝ) :
    κ * (∑ i, (v i)^2) ≤
      ∑ i, ∑ j, v i * ((1+matH n x).submatrix e e) i j * v j := by
  let u := fun a => v (e.symm a)
  have h := (hb.2.2 u).1
  have hs : (∑ a, (u a)^2) = ∑ i, (v i)^2 := by
    rw [← e.sum_comp (fun a => (u a)^2)]
    simp only [u,Equiv.symm_apply_apply]
  let f := fun a b => u a * (1 + matH n x) a b * u b
  have ht : (∑ i, ∑ j, f (e i) (e j)) = ∑ a, ∑ b, f a b := by
    simp_rw [Equiv.sum_comp e (f _)]
    rw [e.sum_comp (fun a => ∑ b, f a b)]
  change κ * (∑ a, (u a)^2) ≤ ∑ a, ∑ b, f a b at h
  rw [hs,← ht] at h
  simpa only [f,u,Equiv.symm_apply_apply,Matrix.submatrix_apply] using h

/-- Une la brecha de las tablas físicas, la cota de entradas de H y la
inversa local. K se elige una vez para toda la sucesión. -/
theorem inversaCero : ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
    ∃ L : Matrix (Fin (raiz n).card) (Fin (raiz n).card) ℂ,
      L * normal n 0 = 1 ∧ ∀ i j, ‖(L-1) i j‖ ≤ K/n := by
  obtain ⟨c,M,N,hN⟩ := tablasDesde
  obtain ⟨κ,hκ,hb⟩ := brechaFis c M
  let H : ℝ := max 4 (M + 1/2)
  have hH : 0 ≤ H := le_max_of_le_left (by norm_num)
  obtain ⟨m,hm⟩ := exists_nat_gt (2*H)
  refine ⟨costeInversaLocal κ H * H,by unfold costeInversaLocal; positivity,?_⟩
  filter_upwards [puntoEnRaiz,eventually_ge_atTop N,eventually_ge_atTop 1,
    eventually_ge_atTop m] with n hq he hn hm'
  have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hs : H/(n:ℝ) ≤ 1/2 := by
    rw [div_le_iff₀ hn']
    linarith only [hm,(show (m:ℝ) ≤ n by exact_mod_cast hm')]
  have hx : (fun i j : Fin n => tablaRaiz n i j / n) = casillaRaiz n :=
    funext fun i => funext fun j => divideTabla hn i j
  have hg := hb n _ hn (hN n he hn)
  have ht := (fa_cotasH hn (hN n he hn)).2
  rw [hx] at hg ht
  let e := equivRaiz hn
  let X := matH n (casillaRaiz n)
  let W := (1+X).submatrix e e
  have hW : normal n 0 = Complex.ofRealHom.mapMatrix W := normalCero hn hq
  have hsym (i j) : W i j = W j i := by
    have hz : Matrix.transpose (1+X) = 1+X := by
      rw [Matrix.transpose_add,Matrix.transpose_one]
      exact congrArg (1+·) (fa_matH_simetrica _ _)
    exact congrArg (fun A => A (e j) (e i)) hz
  have hw (i j) : |(W - 1) i j| ≤ H/n := by
    simpa only [W,Matrix.sub_apply,Matrix.submatrix_apply,Matrix.add_apply,
      Matrix.one_apply,EmbeddingLike.apply_eq_iff_eq,add_sub_cancel_left] using ht (e i) (e j)
  have hd (i) : 1/2 ≤ W i i ∧ W i i ≤ 2 := by
    have h := abs_le.mp ((hw i i).trans hs)
    rw [Matrix.sub_apply,Matrix.one_apply_eq] at h
    constructor <;> linarith only [h]
  have hi := entradasInversaLocal hn (cardRaizDiag n) hκ hH hsym (brechaIndices e hg) hd hw
  have hu : IsUnit W.det := by
    unfold W
    rw [Matrix.det_submatrix_equiv_self]
    exact isUnit_iff_ne_zero.mpr (detDesdeBrecha hg).ne'
  refine ⟨Complex.ofRealHom.mapMatrix W⁻¹,?_,?_⟩
  · rw [hW,← map_mul,Matrix.nonsing_inv_mul _ hu,map_one]
  intro i j
  rw [show Complex.ofRealHom.mapMatrix W⁻¹ - 1 =
      -(Complex.ofRealHom.mapMatrix (1-W⁻¹)) by rw [map_sub,map_one,neg_sub]]
  rw [Matrix.neg_apply,norm_neg]
  change ‖(((1-W⁻¹) i j : ℝ):ℂ)‖ ≤ _
  rw [Complex.norm_real,Real.norm_eq_abs,mul_div_assoc]
  exact hi i j

end
end ReinasTramo

