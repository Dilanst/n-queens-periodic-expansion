import ReinasEnergia.Recupera
import ReinasEnergia.Margenes
namespace ReinasEnergia
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory Set Finset
noncomputable section
open scoped Classical

set_option maxHeartbeats 950000
variable {n : ℕ}

theorem dosFactores {x y u v B ε : ℝ} (hx : |x| ≤ B) (hv : |v| ≤ B)
    (hu : |u-x| ≤ ε) (hy : |v-y| ≤ ε) : |u*v-x*y| ≤ 2*B*ε := by
  rw [show u*v-x*y = (u-x)*v+x*(v-y) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  have hp := (abs_nonneg _).trans hx
  have he := (abs_nonneg _).trans hu
  linarith only [mul_le_mul hu hv (abs_nonneg _) he, mul_le_mul hx hy (abs_nonneg _) hp]

theorem cercaPeso {U P : Perfil} {B ε : ℝ} (hu : ControlPerfil B U) (hp : ControlPerfil B P)
    (hc : CercaPerfil ε U P) (i j : Fin n) :
    |peso U i j - peso P i j| ≤ 2*(B*B)*(2*B*ε) := by
  have hi := marCentro i
  have hj := marCentro j
  have hd : medio i - medio j ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hi.1,hj.2],by linarith [hi.2,hj.1]⟩
  have ha : medio i + medio j ∈ Icc (0:ℝ) 2 := ⟨by linarith [hi.1,hj.1],by linarith [hi.2,hj.2]⟩
  apply dosFactores
  · rw [abs_mul]
    exact mul_le_mul (hp.1.2.1 _ hi) (hp.2.1.2.1 _ hj) (abs_nonneg _) hp.1.1
  · rw [abs_mul]
    exact mul_le_mul (hu.2.2.1.2.1 _ hd) (hu.2.2.2.2.1 _ ha) (abs_nonneg _) hp.1.1
  · exact dosFactores (hp.1.2.1 _ hi) (hu.2.1.2.1 _ hj) (hc.1 _ hi) (hc.2.1 _ hj)
  · exact dosFactores (hp.2.2.1.2.1 _ hd) (hu.2.2.2.2.1 _ ha) (hc.2.2.1 _ hd) (hc.2.2.2 _ ha)

theorem cercaMedia (hn : 0 < n) {U P : Fin n → ℝ} {ε : ℝ}
    (h : ∀ i, |U i - P i| ≤ ε) :
    |1/(n:ℝ)*(∑ i, U i) - 1/(n:ℝ)*(∑ i, P i)| ≤ ε := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  rw [← mul_sub,abs_mul,abs_of_pos (by positivity : 0 < 1/(n:ℝ)),← sum_sub_distrib]
  have h' := (abs_sum_le_sum_abs _ _).trans (sum_le_sum (s:=Finset.univ) fun i _ => h i)
  apply (mul_le_mul_of_nonneg_left h' (by positivity : 0 ≤ 1/(n:ℝ))).trans
  rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact le_of_eq (by field_simp)

theorem cercaFibra {U P : Fin n → Fin n → ℝ} {ε : ℝ} (he : 0 ≤ ε)
    (h : ∀ i j, |U i j - P i j| ≤ ε) (D : Fin n → Fin n → Fin (2*n))
    (hd : ∀ i, Function.Injective (D i)) (i : Fin n) (k : Fin (2*n)) :
    |(∑ j, if D i j = k then U i j else 0) -
     (∑ j, if D i j = k then P i j else 0)| ≤ ε := by
  by_cases hx : ∃ j, D i j = k
  · obtain ⟨j,rfl⟩ := hx
    simpa only [(hd i).eq_iff, Finset.sum_ite_eq', Finset.mem_univ, if_true] using h i j
  · push_neg at hx
    simp only [if_neg (hx _),sum_const_zero,sub_self,abs_zero,he]

theorem cercaMargenes {U P : Perfil} {B ε : ℝ} (hn : 0 < n)
    (hu : ControlPerfil B U) (hp : ControlPerfil B P)
    (he : 0 ≤ ε) (hc : CercaPerfil ε U P) (hm : Margenes n U ε) :
    Margenes n P ((4*B^3+2)*ε) := by
  have b := hu.1.1
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hq (k : Fin (2*n)) : (k.val:ℝ)/n ∈ Icc (0:ℝ) 2 :=
    ⟨by positivity,(div_le_iff₀ hn').mpr (by exact_mod_cast k.isLt.le)⟩
  have hd (i : Fin n) : Function.Injective (idD i) := by
    intro j l e; have := congrArg Fin.val e; simp only [idD] at this; omega
  have ha (i : Fin n) : Function.Injective (idA i) := by
    intro j l e; have := congrArg Fin.val e; simp only [idA] at this; omega
  have fin {x y z w : ℝ} (h1 : |x-y| ≤ 2*(B*B)*(2*B*ε)) (h2 : |x-z| ≤ ε)
      (h3 : |z-w| ≤ ε) : |y-w| ≤ (4*B^3+2)*ε := by
    rw [abs_sub_comm x y] at h1
    linarith only [h1,h2,h3,abs_sub_le y x z,abs_sub_le y z w]
  have e := cercaPeso (n:=n) hu hp hc
  have hz : |(1:ℝ) - 1| ≤ ε := by simpa using he
  refine ⟨fun i => fin (cercaMedia hn (e i)) (hm.1 i) hz,
    fun j => fin (cercaMedia hn (fun i => e i j)) (hm.2.1 j) hz,?_,?_⟩
  · intro k
    apply fin (cercaMedia hn (fun i => cercaFibra (by positivity) e idD hd i k)) (hm.2.2.1 k)
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hc.2.2.1 _ ⟨by linarith [(hq k).1],by linarith [(hq k).2]⟩
  · intro k
    apply fin (cercaMedia hn (fun i => cercaFibra (by positivity) e idA ha i k)) (hm.2.2.2 k)
    rw [sub_sub_sub_cancel_left,abs_sub_comm]
    exact hc.2.2.2 _ (hq k)

end
end ReinasEnergia
