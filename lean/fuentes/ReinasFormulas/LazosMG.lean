import ReinasFormulas.LazosME

/-! # La palabra truncada como combinación de palabras sin inversas

La matriz H de la raíz es la suma de dos eslabones muestreados, los cruces de la tabla de Poisson y el
proyector. La inversa truncada es un polinomio en H, y al desarrollar el producto de los factores X e_i queda
una combinación finita de palabras no vacías de eslabones muestreados. Con `LeyPalabrasMuestra` su traza tiene
límite con error o(1/n). A n fijo, la traza truncada tiende a la de la inversa cuando S crece. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasExistencia
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

/-! ## 1. Combinaciones de palabras -/

/-- Combinación finita de palabras de eslabones muestreados; con b, ninguna es la vacía. -/
inductive lz_Comb (b : Prop) : (∀ n, Matrix (LinFis n) (LinFis n) ℝ) → Prop
  | palabra (c : ℝ) (w : List Eslabon) (hw : ∀ e ∈ w, EslabonMuestra e) (hb : b → w ≠ []) :
      lz_Comb b fun n => c • (w.map fun e => e.matriz n).prod
  | mas {M M' : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} (h : lz_Comb b M) (h' : lz_Comb b M') :
      lz_Comb b fun n => M n + M' n

namespace lz_Comb
variable {b b' : Prop} {M M' : ∀ n, Matrix (LinFis n) (LinFis n) ℝ}

theorem igual (h : lz_Comb b M) (e : ∀ n, M' n = M n) : lz_Comb b M' := by rwa [show M' = M from funext e]

theorem debil (h : lz_Comb b M) (hb : b' → b) : lz_Comb b' M := by
  induction h with
  | palabra c w hw h => exact palabra c w hw fun k => h (hb k)
  | mas _ _ ih ih' => exact mas ih ih'

theorem uno : lz_Comb False fun _ => 1 :=
  (palabra 1 [] (fun e he => by cases he) False.elim).igual fun n => by simp

theorem eslabon {e : Eslabon} (he : EslabonMuestra e) : lz_Comb True e.matriz :=
  (palabra 1 [e] (fun e' h => by rcases List.mem_singleton.mp h with rfl; exact he)
    fun _ => List.cons_ne_nil _ _).igual fun n => by simp

theorem escala (h : lz_Comb b M) (c : ℝ) : lz_Comb b fun n => c • M n := by
  induction h with
  | palabra c' w hw h => exact (palabra (c*c') w hw h).igual fun n => by rw [smul_smul]
  | mas _ _ ih ih' => exact (mas ih ih').igual fun n => by rw [smul_add]

theorem menos (h : lz_Comb b M) (h' : lz_Comb b M') : lz_Comb b fun n => M n - M' n :=
  (h.mas (h'.escala (-1))).igual fun n => by rw [neg_one_smul,sub_eq_add_neg]

/-- El producto: basta que uno de los dos no tenga la palabra vacía. -/
theorem por (h : lz_Comb b M) (h' : lz_Comb b' M') : lz_Comb (b ∨ b') fun n => M n * M' n := by
  induction h with
  | palabra c w hw hb =>
    induction h' with
    | palabra c' w' hw' hb' =>
      refine (palabra (c*c') (w++w') (fun e he => (List.mem_append.mp he).elim (hw e) (hw' e)) ?_).igual
        fun n => ?_
      · rintro (k | k) h0
        · exact hb k (List.append_eq_nil_iff.mp h0).1
        · exact hb' k (List.append_eq_nil_iff.mp h0).2
      · rw [List.map_append,List.prod_append,Matrix.smul_mul,Matrix.mul_smul,smul_smul]
    | mas _ _ ih ih' => exact (mas ih ih').igual fun n => by rw [Matrix.mul_add]
  | mas _ _ ih ih' => exact (mas ih ih').igual fun n => by rw [Matrix.add_mul]

theorem porF (h : lz_Comb False M) (h' : lz_Comb False M') : lz_Comb False fun n => M n * M' n :=
  (h.por h').debil False.elim

theorem potencia (h : lz_Comb False M) (s : ℕ) : lz_Comb False fun n => M n ^ s := by
  induction s with
  | zero => exact uno.igual fun n => pow_zero _
  | succ s ih => exact (ih.porF h).igual fun n => pow_succ _ _

theorem suma {M : ℕ → ∀ n, Matrix (LinFis n) (LinFis n) ℝ} (h : ∀ s, lz_Comb False (M s)) (S : ℕ) :
    lz_Comb False fun n => ∑ s ∈ range S, M s n := by
  induction S with
  | zero => exact (uno.escala 0).igual fun n => by rw [range_zero,sum_empty,zero_smul]
  | succ S ih => exact (ih.mas (h S)).igual fun n => sum_range_succ _ _

/-- La traza de una combinación sin la palabra vacía tiene límite con error o(1/n). -/
theorem plano (hW : LeyPalabrasMuestra) (h : lz_Comb b M) (hb : b) :
    ∃ t, Plano (fun n => Matrix.trace (M n)) t := by
  induction h with
  | palabra c w hw h =>
    obtain ⟨t,ht⟩ := hW w (h hb) hw
    refine ⟨c*t,fc_plano_congr (fun n _ => ?_) (fc_plano_mul (fc_plano_const c) ht)⟩
    rw [Matrix.trace_smul,smul_eq_mul]
  | mas _ _ ih ih' =>
    obtain ⟨t,ht⟩ := ih
    obtain ⟨t',ht'⟩ := ih'
    exact ⟨t+t',fc_plano_congr (fun n _ => (Matrix.trace_add _ _).symm) (fc_plano_add ht ht')⟩

end lz_Comb

/-! ## 2. La palabra truncada -/

/-- Los cruces de la tabla de Poisson y el proyector, como eslabones con la diagonal uno. -/
def lz_eH : Eslabon := ⟨fun _ _ => 1,some tablaRaiz⟩
def lz_eE : Eslabon := ⟨fun _ _ => 1,none⟩

theorem lz_eHMuestra (h : LeyRaizMuestra) : EslabonMuestra lz_eH :=
  ⟨cm_lineaCte fun _ => 1,fun T hT => by rw [← Option.some.inj hT]; exact h⟩

theorem lz_eEMuestra : EslabonMuestra lz_eE := ⟨cm_lineaCte fun _ => 1,fun T hT => by cases hT⟩

theorem lz_HSuma (n : ℕ) : lz_H tablaRaiz n = lz_eH.matriz n + lz_eE.matriz n := by
  ext a b
  simp only [lz_H,matH,HFis,Eslabon.matriz,lz_eH,lz_eE,matE,Matrix.add_apply,Matrix.diagonal_mul,
    Matrix.of_apply,one_mul]

theorem lz_combH (h : LeyRaizMuestra) : lz_Comb False (lz_H tablaRaiz) :=
  (((lz_Comb.eslabon (lz_eHMuestra h)).mas (lz_Comb.eslabon lz_eEMuestra)).debil False.elim).igual lz_HSuma

theorem lz_combX (h : LeyRaizMuestra) (θ : ℝ) (S : ℕ) : lz_Comb False (lz_X tablaRaiz θ S) := by
  have hH := lz_combH h
  have hR : lz_Comb False (lz_R tablaRaiz θ) := lz_Comb.uno.menos ((lz_Comb.uno.mas hH).escala θ)
  have hY (s : ℕ) : lz_Comb False (lz_Y tablaRaiz θ s) := (hH.porF (hR.potencia s)).porF hH
  exact (lz_Comb.uno.menos hH).mas ((lz_Comb.suma hY S).escala θ)

theorem lz_combPi {X : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} (hX : lz_Comb False X) {L : List Eslabon}
    (hL : ∀ e ∈ L, EslabonMuestra e) : lz_Comb (L ≠ []) (lz_Pi X L) := by
  induction L with
  | nil => exact (lz_Comb.uno.debil fun k => k rfl).igual fun n => rfl
  | cons e L ih =>
    have h1 := (hX.por (lz_Comb.eslabon (hL e List.mem_cons_self))).por
      (ih fun e' h' => hL e' (List.mem_cons_of_mem _ h'))
    exact (h1.debil fun _ => Or.inl (Or.inr trivial)).igual fun n => lz_PiCons X e L n

/-- Cada traza truncada tiene límite con error o(1/n). -/
theorem lz_fPlano (hR : LeyRaizMuestra) (hW : LeyPalabrasMuestra) {L : List Eslabon} (hL0 : L ≠ [])
    (hL : ∀ e ∈ L, EslabonMuestra e) (θ : ℝ) (S : ℕ) : ∃ t, Plano (lz_f tablaRaiz θ L S) t :=
  (lz_combPi (lz_combX hR θ S) hL).plano hW hL0

/-! ## 3. El límite en S a n fijo -/

theorem lz_converge {T : ∀ n, Fin n → Fin n → ℝ} {n : ℕ} {c₀ θ A : ℝ} (hn : 0 < n)
    (hB : BrechaFis c₀ 5 n fun i j => T n i j/n) (hc1 : c₀ ≤ 1) (hθ : 0 < θ) (hθ5 : θ ≤ 1/5)
    (hrow : ∀ a, ∑ b, |matH n (fun i j => T n i j/n) a b| ≤ A)
    (hent : ∀ a b, |matH n (fun i j => T n i j/n) a b| ≤ A/n) (L : List Eslabon) :
    Tendsto (fun S => lz_f T θ L S n) atTop
      (𝓝 (Matrix.trace (L.map fun e => inversaT T n * e.matriz n).prod)) := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨hu,-,hres,-⟩ := b6Cotas n _ c₀ 5 θ A hn hB hθ (by linarith) hrow hent
  have hc := hB.1
  have hρ : 0 ≤ 1-θ*c₀ := by nlinarith
  have hρ1 : 1-θ*c₀ < 1 := by nlinarith
  have e (S : ℕ) : lz_X T θ S n = inversaT T n -
      matH n (fun i j => T n i j/n) * matR n (fun i j => T n i j/n) θ ^ S *
        (1 + matH n fun i j => T n i j/n)⁻¹ * matH n (fun i j => T n i j/n) := by
    have k := b6Resto n (fun i j => T n i j/n) θ S hu
    have k1 : inversaT T n = matE n + 1 - (matE n + 1 - (1 + matH n fun i j => T n i j/n)⁻¹) := by
      unfold inversaT; abel
    rw [k1,k]
    unfold lz_X lz_Y lz_H lz_R
    abel
  have hX : Tendsto (fun S => lz_X T θ S n) atTop (𝓝 (inversaT T n)) := by
    refine tendsto_pi_nhds.mpr fun a => tendsto_pi_nhds.mpr fun b => ?_
    have h0 : Tendsto (fun S : ℕ => (A^2/c₀/n) * (1-θ*c₀)^S) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_lt_one hρ hρ1).const_mul (A^2/c₀/n)
      rwa [mul_zero] at this
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero (fun S => norm_nonneg _) (fun S => ?_) h0)
    have k := hres S a b
    rw [abs_mul,abs_of_pos hx] at k
    rw [e,Matrix.sub_apply,sub_sub_cancel_left,norm_neg,Real.norm_eq_abs]
    calc _ ≤ A^2 * (1-θ*c₀)^S/c₀/n := by rw [le_div_iff₀ hx,mul_comm]; exact k
      _ = _ := by ring
  have hP : Tendsto (fun S => lz_Pi (lz_X T θ S) L n) atTop
      (𝓝 (L.map fun e => inversaT T n * e.matriz n).prod) := by
    induction L with
    | nil => exact tendsto_const_nhds
    | cons e L ih =>
      simp only [lz_PiCons,List.map_cons,List.prod_cons]
      exact (hX.mul tendsto_const_nhds).mul ih
  exact ((continuous_id.matrix_trace).tendsto _).comp hP

end
end ReinasTercero
#print axioms ReinasTercero.lz_fPlano
#print axioms ReinasTercero.lz_converge
