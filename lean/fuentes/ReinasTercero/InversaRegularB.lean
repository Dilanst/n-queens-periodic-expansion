import ReinasTercero.InversaRegularA

/-! # La inversa conserva los vectores regulares, parte B: signos y sumas alternadas. Demostrado.

1. Un peso regular de tamaño O(1/n²) lo sigue siendo al multiplicarlo por un factor acotado que sólo depende de
   las etiquetas, como un signo de paridad: r0, r1 y r2 salen por tamaño y r3 no mueve las etiquetas.
2. La suma alternada de un peso regular en una familia oblicua, si se anula en las dos líneas extremas, es O(1).
   Prolongado por cero, 4 Σ (−1)^v f(v) = Σ (−1)^v (f(v+2) − 2 f(v+1) + f(v)) sin términos de borde. La segunda
   diferencia en el tablero n + 4 es la combinación D₁D₁ − 2 D₁D₀ + D₀D₀ de dos pasos desde el tablero n: es
   O(1/n²) salvo en O(1) etiquetas, junto a los tres muros, donde es O(1/n) (diseño, 6.1, punto 4d). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Pesos pequeños con un factor que sólo ve las etiquetas -/

theorem ir_difEscala (c : ℝ) (a : ℕ → ℝ) (k i : ℕ) : dif1^[k] (fun i => c * a i) i = c * dif1^[k] a i := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [← ih]
    refine congrArg (fun h => dif1^[k] h i) (funext fun j => ?_)
    simp only [dif1]; ring

theorem ir_quieto {R : Red V} {g : ℕ → (V → ℤ) → ℝ} (h : Regular R g) {χ : (V → ℤ) → ℝ} (hχ : ∀ x, |χ x| ≤ 1)
    {C₀ : ℝ} {N₀ : ℕ} (hC₀ : 0 ≤ C₀) (h0 : ∀ n ≥ N₀, 0 < n → ∀ x, R.dentro n x → |g n x| ≤ C₀/(n:ℝ)^2) :
    Regular R fun n x => χ x * g n x := by
  obtain ⟨k,h⟩ := h
  refine ⟨k,fun B => ?_⟩
  obtain ⟨C,M,N,hC,h⟩ := h B
  refine ⟨4*C₀+C,M,max N N₀,by positivity,fun n hn hp x => ?_⟩
  have n1 : N ≤ n := le_of_max_le_left hn
  have n2 : N₀ ≤ n := le_of_max_le_right hn
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hp
  have chico (y : V → ℤ) {t c : ℝ} (ht : |t| ≤ c) : ‖χ y * t‖ ≤ c := by
    rw [Real.norm_eq_abs,abs_mul]
    exact (mul_le_mul (hχ y) ht (abs_nonneg _) zero_le_one).trans (one_mul c).le
  have b (i : ℕ) (y : V → ℤ) (hy : R.dentro (n+i) y) : ‖χ y * g (n+i) y‖ ≤ C₀/(n:ℝ)^2 :=
    chico y ((h0 _ (by omega) (by omega) y hy).trans (masDiv hC₀ hp i))
  have baja (k : ℕ) (hk : k ≤ 2) {D : ℝ} (hD : 0 ≤ D) : D/(n:ℝ)^2 ≤ D/(n:ℝ)^k :=
    div_le_div_of_nonneg_left hD (by positivity) (pow_le_pow_right₀ hu hk)
  refine ⟨fun h0 => ?_,fun s _ _ ha hb => ?_,fun s t _ _ _ _ ha hb hb' hc _ => ?_,fun hd hW => ?_⟩
  · have := (b 0 x h0).trans (baja 0 (by decide) hC₀)
    rw [pow_zero,div_one] at this
    exact this.trans (by linarith)
  · have := (norm_sub_le _ _).trans (add_le_add (b 2 _ hb) (b 0 x ha))
    refine this.trans ?_
    rw [← add_div]
    refine (baja 1 (by decide) (by positivity)).trans ?_
    rw [pow_one]
    exact div_le_div_of_nonneg_right (by linarith) hx.le
  · have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (b 4 _ hc) (b 2 _ hb')))
      ((norm_sub_le _ _).trans (add_le_add (b 2 _ hb) (b 0 x ha))))
    have r : (fun v => x v + t v + s v) = fun v => x v + s v + t v := by funext v; ring
    have e : avance t (avance s fun n x => χ x * g n x) n x =
        χ (fun v => x v + s v + t v) * g (n+4) (fun v => x v + s v + t v) -
          χ (fun v => x v + t v) * g (n+2) (fun v => x v + t v) -
        (χ (fun v => x v + s v) * g (n+2) (fun v => x v + s v) - χ x * g (n+0) x) := by
      simp only [avance,r]; rfl
    rw [e]
    refine this.trans ?_
    rw [← add_div,← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · rw [quietoCero,ir_difEscala]
    refine (chico x (c := C/(n:ℝ)^3) ?_).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
    have := (h n n1 hp x).2.2.2 hd hW
    rwa [quietoCero] at this

/-! ## 2. Suma alternada de una función de soporte acotado -/

/-- El signo (−1)^v. -/
def ir_sig (v : ℤ) : ℝ := if (2:ℤ) ∣ v then 1 else -1

theorem ir_sigMas (v : ℤ) : ir_sig (v+1) = -ir_sig v := by
  unfold ir_sig
  by_cases h : (2:ℤ) ∣ v
  · rw [if_pos h,if_neg (by omega)]
  · rw [if_neg h,if_pos (by omega)]; norm_num

theorem ir_sigCota (v : ℤ) : |ir_sig v| = 1 := by unfold ir_sig; split_ifs <;> norm_num

/-- La suma alternada, por las segundas diferencias. Fuera de Z son como mucho D₂. -/
theorem ir_alterna {f : ℤ → E} {a b : ℤ} (hf : ∀ v, v ∉ Ioo a b → f v = 0) (Z : Finset ℤ) {D₁ D₂ : ℝ}
    (h1 : ∀ v, ‖f (v+1) - f v‖ ≤ D₁) (hD : 0 ≤ D₂)
    (h2 : ∀ v ∈ Ico (a-1) b, v ∉ Z → ‖f (v+2) - (2:ℝ) • f (v+1) + f v‖ ≤ D₂) :
    4*‖∑ v ∈ Ioo a b, ir_sig v • f v‖ ≤ ((Ico (a-1) b).card:ℝ)*D₂ + (Z.card:ℝ)*(2*D₁) := by
  have hD₁ : 0 ≤ D₁ := (norm_nonneg _).trans (h1 0)
  have mueve (k : ℤ) (h0 : 0 ≤ k) (hk : k ≤ 2) :
      ∑ v ∈ Ico (a-1) b, ir_sig (v+k) • f (v+k) = ∑ v ∈ Ioo a b, ir_sig v • f v := by
    rw [sum_Ico_add' (fun v => ir_sig v • f v) (a-1) b k]
    symm
    refine sum_subset (fun v hv => ?_) fun v _ hv => by rw [hf v hv,smul_zero]
    rw [mem_Ioo] at hv
    rw [mem_Ico]; omega
  have m0 := mueve 0 le_rfl (by norm_num)
  have m1 := mueve 1 (by norm_num) (by norm_num)
  have m2 := mueve 2 (by norm_num) le_rfl
  simp only [add_zero] at m0
  have e : ∑ v ∈ Ico (a-1) b, ir_sig v • (f (v+2) - (2:ℝ) • f (v+1) + f v) =
      (4:ℝ) • ∑ v ∈ Ioo a b, ir_sig v • f v := by
    have e1 (v : ℤ) : ir_sig v • (f (v+2) - (2:ℝ) • f (v+1) + f v) =
        ir_sig (v+2) • f (v+2) + (2:ℝ) • (ir_sig (v+1) • f (v+1)) + ir_sig v • f v := by
      rw [show v+2 = v+1+1 by ring,ir_sigMas,ir_sigMas]
      module
    simp only [e1]
    rw [sum_add_distrib,sum_add_distrib,← smul_sum,m0,m1,m2]
    module
  have cota : ‖∑ v ∈ Ico (a-1) b, ir_sig v • (f (v+2) - (2:ℝ) • f (v+1) + f v)‖ ≤
      ∑ v ∈ Ico (a-1) b, (D₂ + if v ∈ Z then 2*D₁ else 0) := by
    refine norm_sum_le_of_le _ fun v hv => ?_
    rw [norm_smul,Real.norm_eq_abs,ir_sigCota,one_mul]
    split_ifs with hz
    · have k : f (v+2) - (2:ℝ) • f (v+1) + f v = (f (v+1+1) - f (v+1)) - (f (v+1) - f v) := by
        rw [show v+2 = v+1+1 by ring]; module
      rw [k]
      refine (norm_sub_le _ _).trans ((add_le_add (h1 _) (h1 _)).trans ?_)
      linarith
    · rw [add_zero]; exact h2 v hv hz
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ) < 4)] at cota
  refine cota.trans ?_
  rw [sum_add_distrib,sum_const,nsmul_eq_mul]
  refine add_le_add le_rfl ?_
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact_mod_cast card_le_card fun v hv => (mem_filter.mp hv).2

/-! ## 3. En las líneas de una familia oblicua -/

/-- Los dos extremos de una familia: las etiquetas físicas son las que están estrictamente entre los dos. -/
def ir_bajo : Fam → ℕ → ℤ
  | .D, n => -n
  | _, _ => -1

def ir_alto : Fam → ℕ → ℤ
  | .A, n => 2*n-1
  | _, n => n

theorem ir_entre {F : Fam} {n : ℕ} {v : ℤ} : v ∈ lineasFis n F ↔ ir_bajo F n < v ∧ v < ir_alto F n := by
  cases F <;> simp only [lineasFis,ir_bajo,ir_alto,mem_Ico,mem_Ioo] <;> omega

theorem ir_lineas (F : Fam) (n : ℕ) : lineasFis n F = Ioo (ir_bajo F n) (ir_alto F n) := by
  ext v; rw [ir_entre,mem_Ioo]

/-- La etiqueta central de una familia oblicua. -/
def ir_centro : Fam → ℕ → ℤ
  | .A, n => n-1
  | _, _ => 0

/-- Las etiquetas del tablero n + 4 a las que el tablero n no llega con dos pasos, o están junto a un muro. -/
def ir_malas (F : Fam) (M : ℤ) (n : ℕ) : Finset ℤ :=
  (Icc (ir_bajo F n - M) (ir_bajo F n + M) ∪ Icc (ir_alto F n - M) (ir_alto F n + M)) ∪
    Icc (ir_centro F n - M) (ir_centro F n + M)

theorem ir_malasCuenta (F : Fam) {M : ℤ} (hM : 0 ≤ M) (n : ℕ) : ((ir_malas F M n).card:ℝ) ≤ 3*(2*M+1) := by
  have h (c : ℤ) : ((Icc (c-M) (c+M)).card:ℝ) = 2*M+1 := by
    rw [Int.card_Icc,show c+M+1-(c-M) = 2*M+1 by ring]
    have : ((2*M+1).toNat:ℤ) = 2*M+1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  have k : (ir_malas F M n).card ≤ (Icc (ir_bajo F n - M) (ir_bajo F n + M)).card +
      (Icc (ir_alto F n - M) (ir_alto F n + M)).card + (Icc (ir_centro F n - M) (ir_centro F n + M)).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have k' : ((ir_malas F M n).card:ℝ) ≤ (Icc (ir_bajo F n - M) (ir_bajo F n + M)).card +
      (Icc (ir_alto F n - M) (ir_alto F n + M)).card + (Icc (ir_centro F n - M) (ir_centro F n + M)).card := by
    exact_mod_cast k
  rw [h,h,h] at k'
  linarith

/-- Lo que se usa de una etiqueta buena: ella y sus vecinas están en los tres tableros, lejos de los muros. -/
theorem ir_buenas {F : Fam} (hF : Oblicua F) {M : ℤ} (hM : 10 ≤ M) {n : ℕ} {v : ℤ} {mallas : List (Cara Unit)}
    (h : v ∈ Ico (ir_bajo F (n+4) - 1) (ir_alto F (n+4))) (hv : v ∉ ir_malas F M n) :
    v ∈ lineasFis n F ∧ (∀ s : ℤ, 0 ≤ s → s ≤ 1 → v+s ∈ lineasFis (n+2) F) ∧
      (∀ s : ℤ, 0 ≤ s → s ≤ 2 → v+s ∈ lineasFis (n+4) F) ∧
      ∀ W ∈ (redLinea F mallas).muros, M-2 < |W.en n fun _ => v| := by
  simp only [ir_malas,mem_union,mem_Icc,not_or,not_and_or,not_le,mem_Ico] at h hv
  simp only [ir_entre]
  rcases hF with rfl | rfl
  · simp only [ir_bajo,ir_alto,ir_centro] at h hv ⊢
    push_cast at h ⊢
    refine ⟨by omega,fun s _ _ => by omega,fun s _ _ => by omega,fun W hW => ?_⟩
    simp only [redLinea,rangoMuros,List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl | rfl <;>
      simp only [Cara.en,afin,univ_unique,sum_singleton,PUnit.default_eq_unit,Pi.single_eq_same,lt_abs] <;>
      omega
  · simp only [ir_bajo,ir_alto,ir_centro] at h hv ⊢
    push_cast at h ⊢
    refine ⟨by omega,fun s _ _ => by omega,fun s _ _ => by omega,fun W hW => ?_⟩
    simp only [redLinea,rangoMuros,List.mem_cons,List.not_mem_nil,or_false] at hW
    rcases hW with rfl | rfl | rfl <;>
      simp only [Cara.en,afin,univ_unique,sum_singleton,PUnit.default_eq_unit,Pi.single_eq_same,lt_abs] <;>
      omega

/-- La suma alternada en una familia oblicua de un peso regular que se anula en las líneas extremas. -/
theorem ir_alternaLinea {F : Fam} (hF : Oblicua F) {mallas : List (Cara Unit)} {w : ℕ → (Unit → ℤ) → E}
    (h : Regular (redLinea F mallas) w) {C₀ : ℝ} {N₀ : ℕ} (hC₀ : 0 ≤ C₀)
    (h0 : ∀ n ≥ N₀, 0 < n → ∀ v ∈ lineasFis n F, ‖w n fun _ => v‖ ≤ C₀*((v - ir_bajo F n:ℤ):ℝ)/n ∧
      ‖w n fun _ => v‖ ≤ C₀*((ir_alto F n - v:ℤ):ℝ)/n) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n →
      ‖∑ v ∈ lineasFis n F, ir_sig v • w n fun _ => v‖ ≤ C/n := by
  obtain ⟨k,h⟩ := h
  obtain ⟨C,M₀,N,hC,h⟩ := h 1
  let M : ℤ := max M₀ 8 + 2
  have hM : 10 ≤ M := by have := le_max_right M₀ 8; simp only [M]; omega
  have hM' : M₀ ≤ M - 2 := by have := le_max_left M₀ 8; simp only [M]; omega
  have hMr : (0:ℝ) ≤ M := by exact_mod_cast (by omega : (0:ℤ) ≤ M)
  let D : ℝ := 44*C + 3*(2*M+1)*(2*(2*C+8*C₀))
  have hD : 0 ≤ D := by positivity
  refine ⟨5*D,max N N₀+5,by positivity,fun n' hn' _ => ?_⟩
  obtain ⟨n,rfl⟩ : ∃ n, n' = n+4 := ⟨n'-4,by omega⟩
  have n1 : N ≤ n := (le_max_left N N₀).trans (by omega)
  have n2 : N₀ ≤ n := (le_max_right N N₀).trans (by omega)
  have hp : 0 < n := by omega
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hp
  let f (v : ℤ) : E := if v ∈ lineasFis (n+4) F then w (n+4) fun _ => v else 0
  have fv {v : ℤ} (hv : v ∈ lineasFis (n+4) F) : f v = w (n+4) fun _ => v := if_pos hv
  have den (m : ℕ) (v : ℤ) : (redLinea F mallas).dentro m (fun _ => v) ↔ v ∈ lineasFis m F :=
    dentroLinea F mallas m fun _ => v
  have uno (s : ℤ) (a : 0 ≤ s) (b : s ≤ 1) : ∀ v : Unit, |(fun _ : Unit => s) v| ≤ ((1:ℕ):ℤ) := fun _ => by
    rw [abs_of_nonneg a]; exact_mod_cast b
  have li (s : ℤ) : (redLinea F mallas).licito fun _ => s := by intro π hπ; simp [redLinea] at hπ
  -- junto a los extremos
  have borde {v : ℤ} (hv : v ∉ lineasFis (n+2) F) {t : ℤ} (ht : t = v ∨ t = v+1) : ‖f t‖ ≤ 4*C₀/n := by
    by_cases a : t ∈ lineasFis (n+4) F
    · rw [fv a]
      obtain ⟨k1,k2⟩ := h0 (n+4) (by omega) (by omega) t a
      have cerca : t - ir_bajo F (n+4) ≤ 4 ∨ ir_alto F (n+4) - t ≤ 4 := by
        rw [ir_entre,not_and_or,not_lt,not_lt] at hv
        rcases hF with rfl | rfl <;> simp only [ir_bajo,ir_alto] at hv ⊢ <;> push_cast at hv ⊢ <;> omega
      have fin {z : ℤ} (hz : z ≤ 4) : C₀*(z:ℝ)/((n+4:ℕ):ℝ) ≤ 4*C₀/n := by
        have hz' : (z:ℝ) ≤ 4 := by exact_mod_cast hz
        refine div_le_div₀ (by positivity) ?_ hx (by push_cast; linarith)
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right hz' hC₀
      exact cerca.elim (fun z => k1.trans (fin z)) fun z => k2.trans (fin z)
    · simp only [f]; rw [if_neg a,norm_zero]; positivity
  have h1 (v : ℤ) : ‖f (v+1) - f v‖ ≤ (2*C+8*C₀)/n := by
    by_cases hv : v ∈ lineasFis (n+2) F
    · have hv1 : v+1 ∈ lineasFis (n+4) F ∧ v ∈ lineasFis (n+4) F := by
        simp only [ir_entre] at hv ⊢
        rcases hF with rfl | rfl <;> simp only [ir_bajo,ir_alto] at hv ⊢ <;> push_cast at hv ⊢ <;> omega
      obtain ⟨_,r1,_⟩ := h (n+2) (by omega) (by omega) fun _ => v
      have a := r1 (fun _ => 1) (uno 1 (by norm_num) le_rfl) (li 1) ((den _ _).mpr hv) ((den _ _).mpr hv1.1)
      have b := r1 (fun _ => 0) (uno 0 le_rfl (by norm_num)) (li 0) ((den _ _).mpr hv)
        ((den _ _).mpr (by rw [add_zero]; exact hv1.2))
      simp only [avance,add_zero] at a b
      rw [fv hv1.1,fv hv1.2]
      have e : (w (n+4) fun _ => v+1) - w (n+4) (fun _ => v) = ((w (n+2+2) fun _ => v+1) - w (n+2) fun _ => v) -
          ((w (n+2+2) fun _ => v) - w (n+2) fun _ => v) := by abel
      rw [e]
      have q : C/((n+2:ℕ):ℝ) ≤ C/n := by
        have := masDiv (k := 1) hC hp 2
        rwa [pow_one,pow_one] at this
      refine (norm_sub_le _ _).trans ((add_le_add (a.trans q) (b.trans q)).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hx.le
    · refine (norm_sub_le _ _).trans ((add_le_add (borde hv (Or.inr rfl)) (borde hv (Or.inl rfl))).trans ?_)
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) hx.le
  have h2 (v : ℤ) (hv : v ∈ Ico (ir_bajo F (n+4) - 1) (ir_alto F (n+4))) (hz : v ∉ ir_malas F M n) :
      ‖f (v+2) - (2:ℝ) • f (v+1) + f v‖ ≤ 4*C/(n:ℝ)^2 := by
    obtain ⟨i0,i2,i4,iW⟩ := ir_buenas (mallas := mallas) hF hM hv hz
    obtain ⟨_,_,r2,_⟩ := h n n1 hp fun _ => v
    have paso (s t : ℤ) (s0 : 0 ≤ s) (s1 : s ≤ 1) (t0 : 0 ≤ t) (t1 : t ≤ 1) :
        ‖(w (n+4) fun _ => v+t+s) - (w (n+2) fun _ => v+t) - ((w (n+2) fun _ => v+s) - w n fun _ => v)‖ ≤
          C/(n:ℝ)^2 :=
      r2 (fun _ => s) (fun _ => t) (uno s s0 s1) (uno t t0 t1) (li s) (li t) ((den _ _).mpr i0)
        ((den _ _).mpr (i2 s s0 s1)) ((den _ _).mpr (i2 t t0 t1))
        ((den _ _).mpr (by rw [add_assoc]; exact i4 (s+t) (by omega) (by omega)))
        fun W hW => Or.inl (hM'.trans_lt (iW W hW))
    have p1 := paso 1 1 (by norm_num) le_rfl (by norm_num) le_rfl
    have p2 := paso 1 0 (by norm_num) le_rfl le_rfl (by norm_num)
    have p3 := paso 0 0 le_rfl (by norm_num) le_rfl (by norm_num)
    simp only [add_zero] at p2 p3
    have a0 : v ∈ lineasFis (n+4) F := by simpa using i4 0 le_rfl (by norm_num)
    rw [fv (i4 2 (by norm_num) le_rfl),fv (i4 1 (by norm_num) (by norm_num)),fv a0]
    rw [show v+1+1 = v+2 by ring] at p1
    have e : (w (n+4) fun _ => v+2) - (2:ℝ) • (w (n+4) fun _ => v+1) + (w (n+4) fun _ => v) =
        ((w (n+4) fun _ => v+2) - (w (n+2) fun _ => v+1) - ((w (n+2) fun _ => v+1) - w n fun _ => v)) -
        (2:ℝ) • ((w (n+4) fun _ => v+1) - (w (n+2) fun _ => v) - ((w (n+2) fun _ => v+1) - w n fun _ => v)) +
        ((w (n+4) fun _ => v) - (w (n+2) fun _ => v) - ((w (n+2) fun _ => v) - w n fun _ => v)) := by module
    rw [e]
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sub_le _ _).trans (add_le_add p1 ?_)) p3).trans
      (le_of_eq (by ring : C/(n:ℝ)^2 + 2*(C/(n:ℝ)^2) + C/(n:ℝ)^2 = 4*C/(n:ℝ)^2)))
    rw [norm_smul,Real.norm_eq_abs,abs_two]
    exact mul_le_mul_of_nonneg_left p2 (by norm_num)
  have key := ir_alterna (f := f) (a := ir_bajo F (n+4)) (b := ir_alto F (n+4))
    (fun v hv => if_neg (by rwa [ir_lineas])) (ir_malas F M n) h1 (by positivity) h2
  have es : ∑ v ∈ Ioo (ir_bajo F (n+4)) (ir_alto F (n+4)), ir_sig v • f v =
      ∑ v ∈ lineasFis (n+4) F, ir_sig v • w (n+4) fun _ => v := by
    rw [← ir_lineas]; exact sum_congr rfl fun v hv => by rw [fv hv]
  rw [es] at key
  have c1 : ((Ico (ir_bajo F (n+4) - 1) (ir_alto F (n+4))).card:ℝ) ≤ 11*n := by
    rw [Int.card_Ico]
    have : (ir_alto F (n+4) - (ir_bajo F (n+4) - 1)).toNat ≤ 11*n := by
      rcases hF with rfl | rfl <;> simp only [ir_bajo,ir_alto] <;> push_cast <;> omega
    exact_mod_cast this
  have c2 := ir_malasCuenta F (M := M) (by omega) n
  have cD : 4*‖∑ v ∈ lineasFis (n+4) F, ir_sig v • w (n+4) fun _ => v‖ ≤ D/n := by
    refine key.trans ((add_le_add (mul_le_mul_of_nonneg_right c1 (by positivity))
      (mul_le_mul_of_nonneg_right c2 (by positivity))).trans (le_of_eq ?_))
    simp only [D]; field_simp; ring
  have c5 : D/n ≤ 5*D/((n+4:ℕ):ℝ) := by
    rw [div_le_div_iff₀ hx (by positivity)]; push_cast
    nlinarith
  have c0 := norm_nonneg (∑ v ∈ lineasFis (n+4) F, ir_sig v • w (n+4) fun _ => v)
  linarith

end
end ReinasTercero
#print axioms ReinasTercero.ir_quieto
#print axioms ReinasTercero.ir_alternaLinea
