import ReinasFormulas.LazosMC

/-! # La traza de M H R^s H, del lado n al lado 2n

Para M en la clase, la traza de M H R^s H es O((1 + s)³ ρ^s) y cambia en O((1 + s)³ ρ^s/n) de n a 2n. El
último H del lado 2n se cambia por la mitad de J H Jᵀ, J pasa a la izquierda con el paso de W = M H R^s, y la
mitad de la traza de J W H Jᵀ es la de W H salvo una línea. -/
namespace ReinasTercero
open Finset ReinasCoste
noncomputable section
open scoped Classical
attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpIsBoundedSMul

variable {T : ∀ n, Fin n → Fin n → ℝ} {n : ℕ} {p : ℝ → ℝ → ℝ} {K Lp ε c₀ θ A : ℝ}

/-! ## 1. La traza de un producto W Q -/

theorem lz_card (hn : 0 < n) : (Fintype.card (LinFis (2*n)) : ℝ) ≤ 12*n := by
  refine (md_card_LinFis (2*n) (by omega)).trans (le_of_eq ?_); push_cast; ring

/-- Una matriz por Jᵀ no pasa del máximo de la matriz: cada línea del lado 2n tiene a lo sumo una madre. -/
theorem lz_porJ {Q : Matrix (LinFis n) (LinFis n) ℝ} {m : ℝ} (hm : 0 ≤ m) (h : ∀ u v, |Q u v| ≤ m)
    (u : LinFis n) (b : LinFis (2*n)) : |(Q * (md_J n (2*n)).transpose) u b| ≤ m := by
  have e : (Q * (md_J n (2*n)).transpose) u b = fa_ext (fun v => Q u v) (md_par b.1) := by
    rw [← md_J_mulVec n (2*n) (fun v => Q u v) b,Matrix.mul_apply]
    simp only [Matrix.mulVec,dotProduct,Matrix.transpose_apply]
    exact sum_congr rfl fun v _ => mul_comm _ _
  rw [e]; unfold fa_ext
  split_ifs with k
  · exact h u ⟨_,k⟩
  · rwa [abs_zero]

/-- Si W está en la clase, Q del lado 2n es casi la mitad de J Q Jᵀ y las entradas de W y de Q son O(1/n), la
traza de W Q cambia en O(1/n) del lado n al lado 2n. -/
theorem lz_trazaComp (hn : 0 < n) {W Q : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} {w b c : ℝ} (hA : 0 ≤ A)
    (hb : 0 ≤ b) (hW : lz_Cl W n w) (hQ : ∀ u v, |Q n u v| ≤ A/n) (hWN : ∀ u v, |W (2*n) u v| ≤ b/n)
    (hD : ‖Q (2*n) - (1/2 : ℝ) • (md_J n (2*n) * Q n * (md_J n (2*n)).transpose)‖ ≤ c/n) :
    |Matrix.trace (W (2*n) * Q (2*n)) - Matrix.trace (W n * Q n)| ≤ (12*(b*c) + 7*(w*A))/n := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hw := hW.pos
  have hcard := lz_card hn
  let J := md_J n (2*n)
  have e : Matrix.trace (W (2*n) * Q (2*n)) - Matrix.trace (W n * Q n) =
      Matrix.trace (W (2*n) * (Q (2*n) - (1/2 : ℝ) • (J * Q n * J.transpose))) +
      1/2 * Matrix.trace (lz_paso W n * (Q n * J.transpose)) +
      (1/2 * Matrix.trace (J * (W n * Q n) * J.transpose) - Matrix.trace (W n * Q n)) := by
    have e1 : lz_paso W n * (Q n * J.transpose) =
        W (2*n) * (J * Q n * J.transpose) - J * (W n * Q n) * J.transpose := by
      simp only [lz_paso,Matrix.sub_mul,Matrix.mul_assoc,J]
    rw [e1,Matrix.trace_sub,Matrix.mul_sub,Matrix.trace_sub,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
    ring
  have p1 : |Matrix.trace (W (2*n) * (Q (2*n) - (1/2 : ℝ) • (J * Q n * J.transpose)))| ≤ 12*(b*c)/n := by
    refine (lz_trazaPor _ _ (by positivity) hWN).trans ?_
    calc _ ≤ 12*n * (b/n * (c/n)) :=
          mul_le_mul hcard (mul_le_mul_of_nonneg_left hD (by positivity)) (by positivity) (by positivity)
      _ = 12*(b*c)/n := by field_simp; ring
  have p2 : |1/2 * Matrix.trace (lz_paso W n * (Q n * J.transpose))| ≤ 6*(w*A)/n := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 1/2)]
    have k := lz_trazaMax (lz_paso W n * (Q n * J.transpose)) (m := w/n*(A/n)) fun u =>
      (lz_porMax _ _ (by positivity) (lz_porJ (by positivity) hQ) u u).trans
        (mul_le_mul_of_nonneg_right hW.paso (by positivity))
    calc _ ≤ 1/2 * (12*n * (w/n*(A/n))) :=
          mul_le_mul_of_nonneg_left (k.trans (mul_le_mul_of_nonneg_right hcard (by positivity))) (by norm_num)
      _ = 6*(w*A)/n := by field_simp; ring
  have p3 := lz_trazaJ hn (W n * Q n) (m := w*(A/n)) fun u =>
    (lz_porMax _ _ (by positivity) hQ u u).trans (mul_le_mul_of_nonneg_right hW.chico (by positivity))
  rw [e]
  refine (abs_add_le _ _).trans
    ((add_le_add ((abs_add_le _ _).trans (add_le_add p1 p2)) p3).trans (le_of_eq ?_))
  ring

/-! ## 2. La traza con un factor H R^s H -/

/-- El núcleo H R^s H. -/
def lz_Y (T : ∀ n, Fin n → Fin n → ℝ) (θ : ℝ) (s n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  lz_H T n * lz_R T θ n ^ s * lz_H T n

/-- La constante de la traza. -/
def lz_CT (K Lp ε θ A : ℝ) : ℝ := 48*(lz_E θ A*A*md_C2 K Lp ε 2) + 28*(lz_a K Lp ε*lz_q K Lp ε θ A*A)

theorem lz_CTpos (hK : 0 ≤ K) (hL : 0 ≤ Lp) (he : 0 ≤ ε) (hθ : 0 < θ) (hA : 0 ≤ A) : 0 ≤ lz_CT K Lp ε θ A := by
  have h1 := lz_aPos hK hL he
  have h2 := lz_EPos hθ hA
  have h3 := lz_qPos hK hL he hθ hA
  have h4 := md_C2_nonneg hK hL he 2
  unfold lz_CT; positivity

variable {M : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} {z : ℝ}

/-- M H R^s en la clase. -/
theorem lz_claseW (H : md_Dos n (2*n) (T n) (T (2*n)) p K Lp ε) (G : md_Ana n (2*n) (T n) (T (2*n)) c₀ θ A)
    (hM : lz_Cl M n z) (s : ℕ) : lz_Cl (fun n => M n * lz_H T n * lz_R T θ n ^ s) n
      (4*(z*lz_a K Lp ε*(lz_q K Lp ε θ A * lz_t c₀ θ s))) :=
  ((hM.por (lz_claseH H)).por (lz_clasePot H G s)).sube (le_of_eq (by ring))

theorem lz_simPot (m s : ℕ) : (lz_H T m * lz_R T θ m ^ s).transpose = lz_R T θ m ^ s * lz_H T m := by
  have h1 : (lz_H T m).transpose = lz_H T m := fa_matH_simetrica m _
  have h2 : (lz_R T θ m).transpose = lz_R T θ m := by
    unfold lz_R matR
    rw [Matrix.transpose_sub,Matrix.transpose_one,Matrix.transpose_smul,Matrix.transpose_add,
      Matrix.transpose_one,fa_matH_simetrica]
  rw [Matrix.transpose_mul,Matrix.transpose_pow,h1,h2]

/-- Las entradas de M H R^s en el lado 2n. -/
theorem lz_entradasW (H : md_Dos n (2*n) (T n) (T (2*n)) p K Lp ε)
    (G : md_Ana n (2*n) (T n) (T (2*n)) c₀ θ A) (hM : lz_Cl M n z) (s : ℕ) (u v : LinFis (2*n)) :
    |(M (2*n) * lz_H T (2*n) * lz_R T θ (2*n) ^ s) u v| ≤ z*(lz_E θ A * lz_t c₀ θ s * A)/n := by
  have hn := H.hn
  have hA := lz_datoA hn G.rn
  have hc := G.bn.1
  have hρ : 0 ≤ 1-θ*c₀ := by nlinarith [G.c1,G.t5,G.t0]
  have ht := lz_tPos hρ s
  have hE := lz_EPos G.t0 hA
  have h1 (d : LinFis (2*n)) : |(lz_H T (2*n) * lz_R T θ (2*n) ^ s) d v| ≤ lz_E θ A * lz_t c₀ θ s * (A/n) := by
    have e : (lz_H T (2*n) * lz_R T θ (2*n) ^ s) d v = (lz_R T θ (2*n) ^ s * lz_H T (2*n)) v d := by
      rw [← lz_simPot,Matrix.transpose_apply]
    rw [e]
    refine (lz_porMax _ _ (by positivity) (fun a b => (G.eN a b).trans (lz_dobleDiv hA hn)) v d).trans
      (mul_le_mul_of_nonneg_right ?_ (by positivity))
    exact (lz_potNorma (by omega) G.bN G.c1 G.t0 G.t5 G.rN G.eN s).trans (lz_Bcota hc G.c1 G.t0 G.t5 hA s)
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc _ ≤ ∑ d, |M (2*n) u d| * (lz_E θ A * lz_t c₀ θ s * (A/n)) := sum_le_sum fun d _ => by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (h1 d) (abs_nonneg _)
    _ = (∑ d, |M (2*n) u d|) * (lz_E θ A * lz_t c₀ θ s * (A/n)) := by rw [sum_mul]
    _ ≤ z * (lz_E θ A * lz_t c₀ θ s * (A/n)) :=
        mul_le_mul_of_nonneg_right ((lz_fila _ u).trans hM.grande) (by positivity)
    _ = _ := by ring

/-- La traza con un factor H R^s H es O((1 + s)³ ρ^s) y varía en O((1 + s)³ ρ^s/n). -/
theorem lz_trazaY (H : md_Dos n (2*n) (T n) (T (2*n)) p K Lp ε) (G : md_Ana n (2*n) (T n) (T (2*n)) c₀ θ A)
    (hM : lz_Cl M n z) (s : ℕ) :
    |Matrix.trace (M n * lz_Y T θ s n)| ≤ z * (lz_CT K Lp ε θ A * lz_t c₀ θ s) ∧
    |Matrix.trace (M (2*n) * lz_Y T θ s (2*n)) - Matrix.trace (M n * lz_Y T θ s n)| ≤
      z * (lz_CT K Lp ε θ A * lz_t c₀ θ s)/n := by
  have hn := H.hn
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hA := lz_datoA hn G.rn
  have hρ : 0 ≤ 1-θ*c₀ := by nlinarith [G.c1,G.t5,G.t0,G.bn.1]
  have hz := hM.pos
  have ht := lz_tPos hρ s
  have ha := lz_aPos H.K0 H.L0 H.e0
  have hq := lz_qPos H.K0 H.L0 H.e0 G.t0 hA
  have hE := lz_EPos G.t0 hA
  have hC := md_C2_nonneg H.K0 H.L0 H.e0 2
  have hW := lz_claseW H G hM s
  have hY (m : ℕ) : M m * lz_Y T θ s m = M m * lz_H T m * lz_R T θ m ^ s * lz_H T m := by
    simp only [lz_Y,Matrix.mul_assoc]
  rw [hY,hY]
  constructor
  · refine (lz_trazaMax _ fun b => (lz_porMax _ _ (by positivity) G.en b b).trans
      (mul_le_mul_of_nonneg_right hW.chico (by positivity))).trans ?_
    calc _ ≤ 6*n * (4*(z*lz_a K Lp ε*(lz_q K Lp ε θ A * lz_t c₀ θ s)) * (A/n)) :=
          mul_le_mul_of_nonneg_right (md_card_LinFis n hn) (by positivity)
      _ = z * (24*(lz_a K Lp ε*lz_q K Lp ε θ A*A)*lz_t c₀ θ s) := by field_simp; ring
      _ ≤ z * (lz_CT K Lp ε θ A * lz_t c₀ θ s) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ ht) hz
          have h1 : 0 ≤ lz_E θ A*A*md_C2 K Lp ε 2 := by positivity
          have h2 : 0 ≤ lz_a K Lp ε*lz_q K Lp ε θ A*A := by positivity
          unfold lz_CT; linarith
  · refine (lz_trazaComp (Q := lz_H T) (c := 4 * md_C2 K Lp ε 2) hn hA (by positivity) hW G.en
      (lz_entradasW H G hM s) ((lz_doblez H).trans (lz_dobleDiv (by positivity) hn))).trans (le_of_eq ?_)
    unfold lz_CT; ring

end
end ReinasTercero
#print axioms ReinasTercero.lz_trazaY
