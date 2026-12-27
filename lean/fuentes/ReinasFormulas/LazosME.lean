import ReinasFormulas.LazosMD

/-! # La inversa truncada y las capas de una palabra

La inversa truncada en S términos, I − H + θ Σ_{s<S} H R^s H, está en la clase con una constante que no depende
de S ni de n. La capa S de la traza de ∏ X e_i, truncada con S + 1 menos truncada con S, es una suma de trazas
con un factor θ H R^S H y los demás en la clase: es O(t_S) y cambia en O(t_S/n) del lado n al lado 2n, con
t_S = (1 + S)³ ρ^S. -/
namespace ReinasTercero
open Finset ReinasCoste
noncomputable section
open scoped Classical
attribute [local instance] Matrix.linftyOpSeminormedAddCommGroup
attribute [local instance] Matrix.linftyOpIsBoundedSMul

variable {T : ∀ n, Fin n → Fin n → ℝ} {n : ℕ} {p : ℝ → ℝ → ℝ} {K Lp ε c₀ θ A : ℝ}

/-! ## 1. La inversa truncada en la clase -/

/-- La inversa truncada en S términos. -/
def lz_X (T : ∀ n, Fin n → Fin n → ℝ) (θ : ℝ) (S n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  1 - lz_H T n + θ • ∑ s ∈ range S, lz_Y T θ s n

theorem lz_tSuma (h0 : 0 ≤ 1-θ*c₀) (h1 : 1-θ*c₀ < 1) : Summable (lz_t c₀ θ) := md_env_sum h0 h1

/-- La constante de la inversa truncada: no depende de S. -/
def lz_xc (K Lp ε c₀ θ A : ℝ) : ℝ :=
  1 + lz_a K Lp ε + θ * (4*(lz_a K Lp ε)^2 * lz_q K Lp ε θ A * ∑' s, lz_t c₀ θ s)

theorem lz_claseX (H : md_Dos n (2*n) (T n) (T (2*n)) p K Lp ε) (G : md_Ana n (2*n) (T n) (T (2*n)) c₀ θ A)
    (S : ℕ) : lz_Cl (lz_X T θ S) n (lz_xc K Lp ε c₀ θ A) := by
  have hA := lz_datoA H.hn G.rn
  have hc := G.bn.1
  have hθ := G.t0
  have hρ : 0 ≤ 1-θ*c₀ := by nlinarith [G.c1,G.t5]
  have hρ1 : 1-θ*c₀ < 1 := by nlinarith
  have ha := lz_aPos H.K0 H.L0 H.e0
  have hq := lz_qPos H.K0 H.L0 H.e0 hθ hA
  have hH := lz_claseH H
  have hY (s : ℕ) : lz_Cl (lz_Y T θ s) n (4*(lz_a K Lp ε)^2 * lz_q K Lp ε θ A * lz_t c₀ θ s) :=
    ((hH.por (lz_clasePot H G s)).por hH).sube (le_of_eq (by ring))
  refine (((lz_Cl.uno.menos hH).mas ((lz_Cl.suma hY S).escala θ))).sube ?_
  rw [abs_of_pos hθ,← mul_sum]
  unfold lz_xc
  have := (lz_tSuma hρ hρ1).sum_le_tsum (range S) fun s _ => lz_tPos hρ s
  have h1 : θ * (4*(lz_a K Lp ε)^2 * lz_q K Lp ε θ A * ∑ s ∈ range S, lz_t c₀ θ s) ≤
      θ * (4*(lz_a K Lp ε)^2 * lz_q K Lp ε θ A * ∑' s, lz_t c₀ θ s) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left this (by positivity)) hθ.le
  linarith

theorem lz_xcUno (hK : 0 ≤ K) (hL : 0 ≤ Lp) (he : 0 ≤ ε) (hθ : 0 < θ) (hA : 0 ≤ A) (hρ : 0 ≤ 1-θ*c₀) :
    1 ≤ lz_xc K Lp ε c₀ θ A := by
  have ha := lz_aPos hK hL he
  have hq := lz_qPos hK hL he hθ hA
  have h1 : 0 ≤ ∑' s, lz_t c₀ θ s := tsum_nonneg fun s => lz_tPos hρ s
  have : 0 ≤ θ * (4*(lz_a K Lp ε)^2 * lz_q K Lp ε θ A * ∑' s, lz_t c₀ θ s) := by positivity
  unfold lz_xc; linarith

/-! ## 2. Palabras y su capa -/

/-- El producto de los factores X e. -/
def lz_Pi (X : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) (L : List Eslabon) (n : ℕ) :
    Matrix (LinFis n) (LinFis n) ℝ :=
  (L.map fun e => X n * e.matriz n).prod

theorem lz_PiCons (X : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) (e : Eslabon) (L : List Eslabon) (n : ℕ) :
    lz_Pi X (e::L) n = X n * e.matriz n * lz_Pi X L n := by simp only [lz_Pi,List.map_cons,List.prod_cons]

variable {X X' : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} {x y τ s s' : ℝ}

theorem lz_clasePi (hX : lz_Cl X n x) {L : List Eslabon} (hL : ∀ e ∈ L, lz_Cl e.matriz n y) :
    lz_Cl (lz_Pi X L) n ((4*x*y)^L.length) := by
  induction L with
  | nil => simpa only [lz_Pi,List.map_nil,List.prod_nil,List.length_nil,pow_zero] using lz_Cl.uno
  | cons e L ih =>
    have h := (hX.por (hL e List.mem_cons_self)).por (ih fun e' h' => hL e' (List.mem_cons_of_mem _ h'))
    have e1 : lz_Pi X (e::L) = fun n => X n * e.matriz n * lz_Pi X L n := funext fun n => lz_PiCons X e L n
    rw [e1]
    exact h.sube (le_of_eq (by rw [List.length_cons,pow_succ]; ring))

/-- Una combinación de las trazas de los dos lados. -/
def lz_F (s s' : ℝ) (n : ℕ) (M : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) : ℝ :=
  s * Matrix.trace (M (2*n)) + s' * Matrix.trace (M n)

/-- La capa de una palabra. Si un factor X' − X al lado de cualquier M de la clase da trazas O(z τ), la
diferencia de las dos palabras también, con la constante k (4 x y)^k. -/
theorem lz_capaPi (hX : lz_Cl X n x) (hX' : lz_Cl X' n x) (hx : 1 ≤ x) (hy : 0 ≤ y) (hτ : 0 ≤ τ)
    (hD : ∀ (M : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) (z : ℝ), lz_Cl M n z →
      |lz_F s s' n fun n => M n * (X' n - X n)| ≤ z * τ) {L : List Eslabon} (hL : ∀ e ∈ L, lz_Cl e.matriz n y) :
    ∀ (M : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) (z : ℝ), lz_Cl M n z →
      |lz_F s s' n fun n => M n * (lz_Pi X' L n - lz_Pi X L n)| ≤ L.length * (4*x*y)^L.length * (z * τ) := by
  induction L with
  | nil => intro M z _; simp [lz_F,lz_Pi]
  | cons e L ih =>
    intro M z hM
    have he := hL e List.mem_cons_self
    have hL' : ∀ e' ∈ L, lz_Cl e'.matriz n y := fun e' h' => hL e' (List.mem_cons_of_mem _ h')
    have hz := hM.pos
    have a1 := ih hL' (fun n => M n * X' n * e.matriz n) _ ((hM.por hX').por he)
    have a2 := hD (fun n => e.matriz n * lz_Pi X L n * M n) _ ((he.por (lz_clasePi hX hL')).por hM)
    have t (m : ℕ) : Matrix.trace (M m * (lz_Pi X' (e::L) m - lz_Pi X (e::L) m)) =
        Matrix.trace (M m * X' m * e.matriz m * (lz_Pi X' L m - lz_Pi X L m)) +
          Matrix.trace (e.matriz m * lz_Pi X L m * M m * (X' m - X m)) := by
      have c : Matrix.trace (e.matriz m * lz_Pi X L m * M m * (X' m - X m)) =
          Matrix.trace (M m * (X' m - X m) * (e.matriz m * lz_Pi X L m)) := by
        rw [Matrix.mul_assoc (e.matriz m * lz_Pi X L m),Matrix.trace_mul_comm]
      rw [c,← Matrix.trace_add,lz_PiCons,lz_PiCons]
      congr 1
      simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_assoc]; abel
    have e1 : (lz_F s s' n fun n => M n * (lz_Pi X' (e::L) n - lz_Pi X (e::L) n)) =
        (lz_F s s' n fun n => M n * X' n * e.matriz n * (lz_Pi X' L n - lz_Pi X L n)) +
          lz_F s s' n fun n => e.matriz n * lz_Pi X L n * M n * (X' n - X n) := by
      simp only [lz_F]; rw [t,t]; ring
    rw [e1]
    refine (abs_add_le _ _).trans ((add_le_add a1 a2).trans ?_)
    set P := (4*x*y)^L.length with hP
    have hP0 : 0 ≤ P := by positivity
    have h1 : 4*y*P*(z*τ) ≤ 4*x*y*P*(z*τ) := by
      refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hP0) (mul_nonneg hz hτ)
      nlinarith
    rw [List.length_cons,pow_succ,← hP]
    push_cast
    nlinarith [h1]

/-! ## 3. Las capas de la inversa truncada -/

theorem lz_XCapa (T : ∀ n, Fin n → Fin n → ℝ) (θ : ℝ) (S n : ℕ) :
    lz_X T θ (S+1) n - lz_X T θ S n = θ • lz_Y T θ S n := by
  unfold lz_X
  rw [sum_range_succ,smul_add]; abel

/-- La traza de la palabra truncada en S términos. -/
def lz_f (T : ∀ n, Fin n → Fin n → ℝ) (θ : ℝ) (L : List Eslabon) (S n : ℕ) : ℝ :=
  Matrix.trace (lz_Pi (lz_X T θ S) L n)

/-- La cota de la capa S. -/
def lz_M (K Lp ε c₀ θ A y : ℝ) (k S : ℕ) : ℝ :=
  k * (4 * lz_xc K Lp ε c₀ θ A * y)^k * (θ * (lz_CT K Lp ε θ A * lz_t c₀ θ S))

/-- La capa S de la traza de una palabra, y lo que cambia del lado n al lado 2n. -/
theorem lz_capas (H : md_Dos n (2*n) (T n) (T (2*n)) p K Lp ε) (G : md_Ana n (2*n) (T n) (T (2*n)) c₀ θ A)
    (hy : 0 ≤ y) {L : List Eslabon} (hL : ∀ e ∈ L, lz_Cl e.matriz n y) (S : ℕ) :
    |lz_f T θ L (S+1) n - lz_f T θ L S n| ≤ lz_M K Lp ε c₀ θ A y L.length S ∧
    (n:ℝ) * |(lz_f T θ L (S+1) n - lz_f T θ L S n) - (lz_f T θ L (S+1) (2*n) - lz_f T θ L S (2*n))| ≤
      lz_M K Lp ε c₀ θ A y L.length S := by
  have hx : (0:ℝ) < n := by exact_mod_cast H.hn
  have hA := lz_datoA H.hn G.rn
  have hθ := G.t0
  have hc := G.bn.1
  have hρ : 0 ≤ 1-θ*c₀ := by nlinarith [G.c1,G.t5]
  have hC := lz_CTpos H.K0 H.L0 H.e0 hθ hA
  have ht := lz_tPos hρ S
  have h1 := lz_xcUno H.K0 H.L0 H.e0 hθ hA hρ
  have hs (M : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) (m : ℕ) :
      Matrix.trace (M m * (lz_X T θ (S+1) m - lz_X T θ S m)) = θ * Matrix.trace (M m * lz_Y T θ S m) := by
    rw [lz_XCapa,Matrix.mul_smul,Matrix.trace_smul,smul_eq_mul]
  have hd (m : ℕ) : lz_f T θ L (S+1) m - lz_f T θ L S m =
      Matrix.trace (1 * (lz_Pi (lz_X T θ (S+1)) L m - lz_Pi (lz_X T θ S) L m)) := by
    rw [Matrix.one_mul,Matrix.trace_sub]; rfl
  constructor
  · have k := lz_capaPi (s := 0) (s' := 1) (τ := θ * (lz_CT K Lp ε θ A * lz_t c₀ θ S)) (lz_claseX H G S)
      (lz_claseX H G (S+1)) h1 hy (by positivity) (fun M z hM => ?_) hL (fun _ => 1) 1 lz_Cl.uno
    · simp only [lz_F,zero_mul,zero_add,one_mul] at k
      rw [hd,Matrix.one_mul]
      exact k
    · simp only [lz_F,zero_mul,zero_add,one_mul]
      rw [hs,abs_mul,abs_of_pos hθ]
      calc _ ≤ θ * (z * (lz_CT K Lp ε θ A * lz_t c₀ θ S)) :=
            mul_le_mul_of_nonneg_left (lz_trazaY H G hM S).1 hθ.le
        _ = _ := by ring
  · have k := lz_capaPi (s := 1) (s' := -1) (τ := θ * (lz_CT K Lp ε θ A * lz_t c₀ θ S)/n) (lz_claseX H G S)
      (lz_claseX H G (S+1)) h1 hy (by positivity) (fun M z hM => ?_) hL (fun _ => 1) 1 lz_Cl.uno
    · simp only [lz_F,one_mul] at k
      rw [hd,hd,Matrix.one_mul,Matrix.one_mul,abs_sub_comm]
      rw [neg_one_mul,← sub_eq_add_neg] at k
      calc _ ≤ (n:ℝ) * (L.length * (4 * lz_xc K Lp ε c₀ θ A * y)^L.length *
              (θ * (lz_CT K Lp ε θ A * lz_t c₀ θ S)/n)) := mul_le_mul_of_nonneg_left k hx.le
        _ = lz_M K Lp ε c₀ θ A y L.length S := by unfold lz_M; field_simp
    · simp only [lz_F,one_mul]
      rw [hs,hs,neg_one_mul,← sub_eq_add_neg,← mul_sub,abs_mul,abs_of_pos hθ]
      calc _ ≤ θ * (z * (lz_CT K Lp ε θ A * lz_t c₀ θ S)/n) :=
            mul_le_mul_of_nonneg_left (lz_trazaY H G hM S).2 hθ.le
        _ = _ := by ring

theorem lz_MSuma (hρ : 0 ≤ 1-θ*c₀) (hρ1 : 1-θ*c₀ < 1) (K Lp ε A y : ℝ) (k : ℕ) :
    Summable (lz_M K Lp ε c₀ θ A y k) := by
  have h := ((lz_tSuma hρ hρ1).mul_left (θ * lz_CT K Lp ε θ A)).mul_left (k * (4 * lz_xc K Lp ε c₀ θ A * y)^k)
  refine h.congr fun S => ?_
  unfold lz_M; ring

end
end ReinasTercero
#print axioms ReinasTercero.lz_capas
