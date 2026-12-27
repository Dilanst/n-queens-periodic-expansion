import ReinasFormulas.LazosMA

/-! # La matriz H de una tabla, del lado n al lado 2n

Una tabla entre 0 y K que muestrea un perfil lipschitziano da una matriz H en la clase `lz_Cl`
(`md_D1_todas`), y H en el lado 2n difiere en O(1/n) por filas de la mitad de J H Jᵀ (`md_D2_todas`). La mitad
de la traza de J K Jᵀ es la de K salvo la línea de diferencia n − 1, la única que puede tener una sola hija. -/
namespace ReinasTercero
open Finset ReinasCoste
noncomputable section
open scoped Classical
attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpIsBoundedSMul

variable {T : ∀ n, Fin n → Fin n → ℝ} {n : ℕ} {p : ℝ → ℝ → ℝ} {K Lp ε c₀ θ A : ℝ}

/-- H de la tabla T, con masas T/n. -/
def lz_H (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ := matH n fun i j => T n i j / n

/-- R = I − θ (I + H) de la tabla T. -/
def lz_R (T : ∀ n, Fin n → Fin n → ℝ) (θ : ℝ) (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  matR n (fun i j => T n i j / n) θ

/-! ## 1. H en la clase -/

theorem lz_C1pos (hK : 0 ≤ K) (hL : 0 ≤ Lp) (he : 0 ≤ ε) (β : ℕ) : 0 ≤ md_C1 K Lp ε β := by
  unfold md_C1
  have := md_C2_nonneg hK hL he β
  linarith

theorem lz_pasoEje (c : LinFis (2*n)) (h : (md_par c.1).1 = .R ∨ (md_par c.1).1 = .C) :
    0 ≤ (md_par c.1).2 ∧ (md_par c.1).2 < n ∧ 0 ≤ c.1.2 ∧ c.1.2 < 2*n :=
  md_ax_fis rfl c.2 (md_par_mem rfl c h) (md_Corr_par c) h

/-- El paso de H, por filas. -/
theorem lz_pasoH (H : md_Dos n (2*n) (T n) (T (2*n)) p K Lp ε) :
    ‖lz_paso (lz_H T) n‖ ≤ 4 * md_C1 K Lp ε 2 / (2*n : ℕ) := by
  have h1 := lz_C1pos H.K0 H.L0 H.e0 2
  refine (lz_norma (by positivity)).mpr fun c => ?_
  have e (u : LinFis n) : lz_paso (lz_H T) n c u =
      (((md_J n (2*n)).transpose).mulVec fun d : LinFis (2*n) =>
        HFis (2*n) (fun i j => T (2*n) i j / (2*n : ℕ)) c.1 d.1) u -
        HFis n (fun i j => T n i j / n) (md_par c.1) u.1 := by
    have e1 : (lz_H T (2*n) * md_J n (2*n)) c u = (((md_J n (2*n)).transpose).mulVec fun d : LinFis (2*n) =>
        HFis (2*n) (fun i j => T (2*n) i j / (2*n : ℕ)) c.1 d.1) u := by
      simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct,Matrix.transpose_apply]
      exact sum_congr rfl fun d _ => by rw [mul_comm]; rfl
    have e2 : (md_J n (2*n) * lz_H T n) c u = HFis n (fun i j => T n i j / n) (md_par c.1) u.1 := by
      have e3 : (md_J n (2*n) * lz_H T n) c u = (md_J n (2*n)).mulVec (fun v => lz_H T n v u) c := by
        simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct]
      rw [e3,md_J_mulVec]
      exact md_ext_par rfl c (fun l => HFis n (fun i j => T n i j / n) l u.1)
        (fun l hl hob => md_HFis_fuera n _ hl hob u.1)
    rw [lz_paso,Matrix.sub_apply,e1,e2]
  simp only [e]
  exact md_D1_todas H 2 c.1 (md_par c.1) (md_Corr_par c) (lz_pasoEje c)

/-- La constante de H en la clase. -/
def lz_a (K Lp ε : ℝ) : ℝ := 6*(K+1) + 4 * md_C1 K Lp ε 2

theorem lz_aPos (hK : 0 ≤ K) (hL : 0 ≤ Lp) (he : 0 ≤ ε) : 0 ≤ lz_a K Lp ε := by
  have := lz_C1pos hK hL he 2
  unfold lz_a; positivity

theorem lz_filaH {m : ℕ} (hm : 0 < m) (hK : 0 ≤ K) (hP : ∀ i j, 0 ≤ T m i j ∧ T m i j ≤ K) :
    ‖lz_H T m‖ ≤ 6*(K+1) := by
  have hx : (0:ℝ) < m := by exact_mod_cast hm
  refine (lz_norma (by positivity)).mpr fun a => ?_
  calc ∑ b, |lz_H T m a b| ≤ ∑ _b : LinFis m, (K+1)/m := sum_le_sum fun b _ => md_HFis_cota hm hK hP a.1 b.1
    _ = Fintype.card (LinFis m) * ((K+1)/m) := by rw [sum_const,card_univ,nsmul_eq_mul]
    _ ≤ 6*m * ((K+1)/m) := mul_le_mul_of_nonneg_right (md_card_LinFis m hm) (by positivity)
    _ = 6*(K+1) := by field_simp; ring

theorem lz_dobleDiv {x : ℝ} (hx : 0 ≤ x) (hn : 0 < n) : x / (2*n : ℕ) ≤ x / n := by
  have h : (0:ℝ) < n := by exact_mod_cast hn
  refine div_le_div_of_nonneg_left hx h ?_
  push_cast; linarith

theorem lz_claseH (H : md_Dos n (2*n) (T n) (T (2*n)) p K Lp ε) : lz_Cl (lz_H T) n (lz_a K Lp ε) := by
  have h1 := lz_C1pos H.K0 H.L0 H.e0 2
  have hK := H.K0
  have hn := H.hn
  have h6 : 6*(K+1) ≤ lz_a K Lp ε := by unfold lz_a; linarith
  refine ⟨(lz_filaH hn hK H.bn).trans h6,(lz_filaH (by omega) hK H.bN).trans h6,?_⟩
  refine (lz_pasoH H).trans ((lz_dobleDiv (by positivity) hn).trans ?_)
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  unfold lz_a; linarith

/-! ## 2. H del lado 2n frente a la mitad de J H Jᵀ -/

theorem lz_JHJ (a b : LinFis (2*n)) : (md_J n (2*n) * lz_H T n * (md_J n (2*n)).transpose) a b =
    HFis n (fun i j => T n i j / n) (md_par a.1) (md_par b.1) := by
  have e1 (v : LinFis n) :
      (md_J n (2*n) * lz_H T n) a v = HFis n (fun i j => T n i j / n) (md_par a.1) v.1 := by
    have e3 : (md_J n (2*n) * lz_H T n) a v = (md_J n (2*n)).mulVec (fun u => lz_H T n u v) a := by
      simp only [Matrix.mul_apply,Matrix.mulVec,dotProduct]
    rw [e3,md_J_mulVec]
    exact md_ext_par rfl a (fun l => HFis n (fun i j => T n i j / n) l v.1)
      (fun l hl hob => md_HFis_fuera n _ hl hob v.1)
  have e2 : (md_J n (2*n) * lz_H T n * (md_J n (2*n)).transpose) a b = (md_J n (2*n)).mulVec
      (fun v : LinFis n => HFis n (fun i j => T n i j / n) v.1 (md_par a.1)) b := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    refine sum_congr rfl fun v _ => ?_
    rw [e1,mul_comm,md_HFis_sim]
  rw [e2,md_J_mulVec]
  refine (md_ext_par rfl b (fun l => HFis n (fun i j => T n i j / n) l (md_par a.1))
    (fun l hl hob => md_HFis_fuera n _ hl hob _)).trans ?_
  exact md_HFis_sim _ _ _ _

theorem lz_doblez (H : md_Dos n (2*n) (T n) (T (2*n)) p K Lp ε) :
    ‖lz_H T (2*n) - (1/2 : ℝ) • (md_J n (2*n) * lz_H T n * (md_J n (2*n)).transpose)‖ ≤
      4 * md_C2 K Lp ε 2 / (2*n : ℕ) := by
  have h2 := md_C2_nonneg H.K0 H.L0 H.e0 2
  refine (lz_norma (by positivity)).mpr fun a => ?_
  have e (b : LinFis (2*n)) :
      (lz_H T (2*n) - (1/2 : ℝ) • (md_J n (2*n) * lz_H T n * (md_J n (2*n)).transpose)) a b =
      HFis (2*n) (fun i j => T (2*n) i j / (2*n : ℕ)) a.1 b.1 -
        1/2 * HFis n (fun i j => T n i j / n) (md_par a.1) (md_par b.1) := by
    rw [Matrix.sub_apply,Matrix.smul_apply,lz_JHJ,smul_eq_mul]; rfl
  simp only [e]
  exact md_D2_todas H 2 a.1 (md_par a.1) (md_Corr_par a) (lz_pasoEje a)

/-! ## 3. La traza de J K Jᵀ -/

/-- La mitad de la traza de J K Jᵀ es la de K, salvo la línea extrema de diferencia n − 1. -/
theorem lz_trazaJ (hn : 0 < n) (Q : Matrix (LinFis n) (LinFis n) ℝ) {m : ℝ} (h : ∀ a, |Q a a| ≤ m) :
    |1/2 * Matrix.trace (md_J n (2*n) * Q * (md_J n (2*n)).transpose) - Matrix.trace Q| ≤ m := by
  let f : LinFis n → ℕ := fun u => ((lineasFis (2*n) u.1.1).filter fun i => md_pi u.1.1 i = u.1.2).card
  have hf (u : LinFis n) : ∑ a : LinFis (2*n), md_J n (2*n) a u = f u := by
    have k := md_suma_par n (2*n) (fun _ => 1) u
    simp only [mul_one,sum_const,nsmul_eq_mul] at k
    simpa only [md_J,Matrix.of_apply] using k
  have e : Matrix.trace (md_J n (2*n) * Q * (md_J n (2*n)).transpose) = ∑ u, (f u : ℝ) * Q u u := by
    simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,Matrix.transpose_apply]
    have e1 (a : LinFis (2*n)) : ∑ v, (∑ u, md_J n (2*n) a u * Q u v) * md_J n (2*n) a v =
        ∑ u, md_J n (2*n) a u * Q u u := by
      refine sum_congr rfl fun v _ => ?_
      by_cases hv : v.1 = md_par a.1
      · rw [sum_eq_single v]
        · simp [md_J,hv]
        · intro u _ hu
          have : ¬ u.1 = md_par a.1 := fun k => hu (Subtype.ext (k.trans hv.symm))
          simp [md_J,this]
        · intro k; exact absurd (mem_univ _) k
      · simp [md_J,hv]
    rw [sum_congr rfl fun a _ => e1 a,sum_comm]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul,hf]
  have e2 : 1/2 * Matrix.trace (md_J n (2*n) * Q * (md_J n (2*n)).transpose) - Matrix.trace Q =
      ∑ u, ((f u : ℝ)/2 - 1) * Q u u := by
    rw [e,mul_sum,Matrix.trace,← sum_sub_distrib]
    exact sum_congr rfl fun u _ => by rw [Matrix.diag_apply]; ring
  rw [e2]
  have hmem : ((.D,(n:ℤ)-1) : Fam × ℤ) ∈ todasFis n := by
    rw [fa_mem_todas]; simp only [lineasFis,mem_Ioo]; omega
  have h2 (u : LinFis n) (hu : u ≠ ⟨_,hmem⟩) : ((f u : ℝ)/2 - 1) * Q u u = 0 := by
    have : f u = 2 := md_fib_dos n (2*n) rfl u.1.1 u.1.2 (fa_mem_todas.mp u.2)
      (fun hD hu' => hu (Subtype.ext (Prod.ext hD hu')))
    rw [this]; norm_num
  rw [sum_eq_single (⟨_,hmem⟩ : LinFis n) (fun u _ hu => h2 u hu) (fun k => absurd (mem_univ _) k),abs_mul]
  have h3 : |(f ⟨_,hmem⟩ : ℝ)/2 - 1| ≤ 1 := by
    have h4 : (f ⟨_,hmem⟩ : ℝ) ≤ 2 := by exact_mod_cast md_fib_le (2*n) _ _
    have h5 : (0:ℝ) ≤ f ⟨_,hmem⟩ := Nat.cast_nonneg _
    rw [abs_le]; constructor <;> linarith
  calc _ ≤ 1 * m := mul_le_mul h3 (h _) (abs_nonneg _) zero_le_one
    _ = m := one_mul m

end
end ReinasTercero
#print axioms ReinasTercero.lz_trazaJ
#print axioms ReinasTercero.lz_doblez
