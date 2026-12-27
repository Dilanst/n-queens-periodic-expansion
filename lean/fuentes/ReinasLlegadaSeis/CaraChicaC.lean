import ReinasLlegadaSeis.CaraChicaB

/-!
# L5, tercera parte: masas de partida y desplazamiento de equilibrio

La masa de partida de un estado es la matriz equilibrada M en las casillas vivas y uno en las vacantes. Cada
margen falla en 3|Y|C/s como mucho, y el jacobiano tiene inversa acotada por una constante de C y σ. `ccNewton`
da el desplazamiento.
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasC2Fisica
open ReinasRefina (ejesF ejesC)
open Cara (celda oblicuas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {Y : Finset (Fin s)}
  {D : Finset ℕ} {T : Finset (Fin n)} {C σ ε : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}

/-! ## Masas de partida -/

/-- Potenciales de línea de la matriz equilibrada. -/
def ccPot (R G : Fin s → Fin n) (u v : Fin s → ℝ) (k : ℕ) : ℝ :=
  ∑ i, (if (R i).val = k then -Real.log |u i| else 0) +
    ∑ j, (if n+(G j).val = k then -Real.log |v j| else 0)

/-- Masas de partida, en forma producto. -/
def ccP (R G : Fin s → Fin n) (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) (u v : Fin s → ℝ)
    (a : Finset ℕ) : ℝ := pesoCara R G A Y a * Real.exp (∑ k ∈ a, ccPot R G u v k)

theorem ccPotFila (hR : Function.Injective R) (i : Fin s) : ccPot R G u v (R i).val = -Real.log |u i| := by
  have h (j : Fin s) : ¬ n+(G j).val = (R i).val := by omega
  simp only [ccPot,h,if_false,sum_const_zero,add_zero,← Fin.ext_iff,hR.eq_iff]
  simp

theorem ccPotCol (hG : Function.Injective G) (j : Fin s) : ccPot R G u v (n+(G j).val) = -Real.log |v j| := by
  have h (i : Fin s) : ¬ (R i).val = n+(G j).val := by omega
  simp only [ccPot,h,if_false,sum_const_zero,zero_add,Nat.add_left_cancel_iff,← Fin.ext_iff,hG.eq_iff]
  simp

theorem ccPotObl {k : ℕ} (hk : k ∈ oblicuas n) : ccPot R G u v k = 0 := by
  have h1 (i : Fin s) : ¬ (R i).val = k := by rintro rfl; exact ccFilaNo hk
  have h2 (j : Fin s) : ¬ n+(G j).val = k := by rintro rfl; exact ccColNo hk
  simp [ccPot,h1,h2]

theorem ccPFuera {a : Finset ℕ} (h : a ∉ Cara.atomos R G A Y) : ccP R G A Y u v a = 0 := by
  rw [ccP,pesoCara,if_neg h,zero_mul]

theorem ccPos (a : Finset ℕ) : 0 ≤ ccP R G A Y u v a := by
  refine mul_nonneg ?_ (Real.exp_pos _).le
  unfold pesoCara
  split_ifs <;> norm_num

theorem ccPUno {k : ℕ} (hk : k ∈ oblicuas n) : ccP R G A Y u v {k} = 1 := by
  rw [ccP,pesoCara,if_pos ((Cara.enAtomo _).mpr (.inr ⟨k,hk,rfl⟩)),sum_singleton,ccPotObl hk,Real.exp_zero,
    mul_one]

theorem ccNoNulos (he : ReinasNexos.Escala.Equilibrio A C σ M u v) :
    (∀ i, u i ≠ 0) ∧ ∀ j, v j ≠ 0 := by
  have h := he.2.2.2.2.ne'
  exact ⟨fun i => prod_ne_zero_iff.mp (left_ne_zero_of_mul h) i (mem_univ i),
    fun j => prod_ne_zero_iff.mp (right_ne_zero_of_mul h) j (mem_univ j)⟩

theorem ccMFuera (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (i j : Fin s) (h : (i,j) ∉ A) :
    M i j = 0 := by
  have h1 := he.2.2.2.1 i j
  rw [if_neg h] at h1
  obtain ⟨hu,hv⟩ := ccNoNulos he
  exact (mul_eq_zero.mp h1.symm).resolve_left (mul_ne_zero (hu i) (hv j))

theorem ccPCelda (hR : Function.Injective R) (hG : Function.Injective G)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v) {i j : Fin s} (h : (i,j) ∈ A) :
    ccP R G A Y u v (celda R G Y i j) = M i j := by
  obtain ⟨hu,hv⟩ := ccNoNulos he
  have h0 : ∑ k ∈ ccK R G Y i j, ccPot R G u v k = 0 :=
    sum_eq_zero fun k hk => ccPotObl (mem_filter.mp hk).2
  have h1 := he.2.2.2.1 i j
  rw [if_pos h] at h1
  have h2 := congrArg abs h1
  rw [abs_one,abs_mul,abs_mul,abs_of_nonneg (he.1.entrada i j).1] at h2
  have hu' := abs_pos.mpr (hu i)
  have hv' := abs_pos.mpr (hv j)
  rw [ccP,pesoCara,if_pos ((Cara.enAtomo _).mpr (.inl ⟨i,j,h,rfl⟩)),one_mul,ccLee,h0,add_zero,ccPotFila hR,
    ccPotCol hG,Real.exp_add,Real.exp_neg,Real.exp_neg,Real.exp_log hu',Real.exp_log hv']
  field_simp
  linarith

/-- Lo que se usa de las masas de partida en las casillas vivas. -/
structure ccInicio (M N : Fin s → Fin s → ℝ) (F E : Finset (Fin s)) (κ : Fin s → Fin s → Finset ℕ)
    (c ε : ℝ) : Prop where
  valor : ∀ i j, 0 ≤ N i j ∧ N i j ≤ c
  fila : ∀ i ∈ F, 1-ε ≤ ∑ j, N i j
  col : ∀ j ∈ E, 1-ε ≤ ∑ i, N i j
  fila' : ∀ i, ∑ j, N i j ≤ 1
  col' : ∀ j, ∑ i, N i j ≤ 1
  cercaF : ∀ i ∈ F, ∑ j ∈ E, |N i j - M i j| ≤ ε
  cercaE : ∀ j ∈ E, ∑ i ∈ F, |N i j - M i j| ≤ ε
  carga : ∀ k, ∑ i, ∑ j, (if k ∈ κ i j then N i j else 0) ≤ ε

theorem ccPartida (hR : Function.Injective R) (hG : Function.Injective G)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (h : Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) D T)
    (hε : 3*Y.card*(C/s) ≤ ε) :
    ccInicio M (ccN R G A Y D (ccP R G A Y u v)) (ccF R D) (ccE G D) (ccK R G Y) (C/s) ε := by
  obtain ⟨hD,hF,hE,h1,h2,ho⟩ := ccTallas hR hG h
  have hs : (0:ℝ) < s := by exact_mod_cast he.1.tam
  have hC : 0 ≤ C/s := div_nonneg (zero_le_one.trans he.1.uno) hs.le
  have hM (i j) : 0 ≤ M i j ∧ M i j ≤ C/s :=
    ⟨(he.1.entrada i j).1,(le_div_iff₀ hs).mpr (by rw [mul_comm]; exact (he.1.entrada i j).2)⟩
  have hN (i j) : ccN R G A Y D (ccP R G A Y u v) i j = if ccV R G A Y D i j then M i j else 0 := by
    unfold ccN
    split_ifs with hv
    · exact ccPCelda hR hG he hv.1
    · rfl
  have hle (i j) : ccN R G A Y D (ccP R G A Y u v) i j ≤ M i j := by
    rw [hN]
    split_ifs
    exacts [le_rfl,(hM i j).1]
  have hdif (i j) : |ccN R G A Y D (ccP R G A Y u v) i j - M i j| =
      if ccV R G A Y D i j then 0 else M i j := by
    rw [hN]
    split_ifs
    · simp
    · rw [zero_sub,abs_neg,abs_of_nonneg (hM i j).1]
  have hYC : 0 ≤ (Y.card:ℝ)*(C/s) := by positivity
  have m1 (i) (hi : i ∈ ccF R D) := ccMuertasFila (A:=A) hG hC hM (ccMFuera he) ho hi
  have m2 (j) (hj : j ∈ ccE G D) := ccMuertasColumna (R:=R) (A:=A) (Y:=Y) hC hM (ccMFuera he) hj
  have hval (i j) : 0 ≤ ccN R G A Y D (ccP R G A Y u v) i j ∧ ccN R G A Y D (ccP R G A Y u v) i j ≤ C/s :=
    ⟨by rw [hN]; split_ifs; exacts [(hM i j).1,le_rfl],(hle i j).trans (hM i j).2⟩
  have resto (S : Finset (Fin s)) (hS : S.card = talla n D) (f : Fin s → ℝ) (hf : ∀ i, f i ≤ C/s) :
      ∑ i ∈ univ \ S, f i ≤ Y.card*(C/s) := by
    refine (sum_le_sum fun i _ => hf i).trans ?_
    rw [sum_const,nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hC
    have : (univ \ S).card ≤ Y.card := by
      rw [card_sdiff (subset_univ _),card_univ,Fintype.card_fin,hS]
      omega
    exact_mod_cast this
  refine ⟨hval,?_,?_,?_,?_,?_,?_,?_⟩
  · intro i hi
    have e1 : ∑ j, (M i j - ccN R G A Y D (ccP R G A Y u v) i j) ≤ 3*Y.card*(C/s) := by
      rw [← sum_sdiff (subset_univ (ccE G D))]
      have a1 := resto (ccE G D) hE (fun j => M i j - ccN R G A Y D (ccP R G A Y u v) i j)
        fun j => by linarith [(hM i j).2,(hval i j).1]
      have a2 : ∑ j ∈ ccE G D, (M i j - ccN R G A Y D (ccP R G A Y u v) i j) ≤ 2*Y.card*(C/s) := by
        refine le_trans (sum_le_sum fun j _ => ?_) (m1 i hi)
        rw [← hdif,abs_sub_comm]
        exact le_abs_self _
      linarith
    rw [sum_sub_distrib,he.2.1 i] at e1
    linarith
  · intro j hj
    have e1 : ∑ i, (M i j - ccN R G A Y D (ccP R G A Y u v) i j) ≤ 3*Y.card*(C/s) := by
      rw [← sum_sdiff (subset_univ (ccF R D))]
      have a1 := resto (ccF R D) hF (fun i => M i j - ccN R G A Y D (ccP R G A Y u v) i j)
        fun i => by linarith [(hM i j).2,(hval i j).1]
      have a2 : ∑ i ∈ ccF R D, (M i j - ccN R G A Y D (ccP R G A Y u v) i j) ≤ Y.card*(C/s) := by
        refine le_trans (sum_le_sum fun i _ => ?_) (m2 j hj)
        rw [← hdif,abs_sub_comm]
        exact le_abs_self _
      linarith
    rw [sum_sub_distrib,he.2.2.1 j] at e1
    linarith
  · exact fun i => (sum_le_sum fun j _ => hle i j).trans (he.2.1 i).le
  · exact fun j => (sum_le_sum fun i _ => hle i j).trans (he.2.2.1 j).le
  · intro i hi
    simp only [hdif]
    linarith [m1 i hi]
  · intro j hj
    simp only [hdif]
    linarith [m2 j hj]
  · intro k
    have := ccCarga (R:=R) (G:=G) (Y:=Y) hG hC hval k
    linarith

/-! ## Extensión por cero y proyector axial -/

/-- Extensión por cero de una función de las líneas vivas. -/
def ccExt (D : Finset ℕ) (x : D → ℝ) (k : ℕ) : ℝ := if h : k ∈ D then x ⟨k,h⟩ else 0

theorem ccExtDentro (x : D → ℝ) (k : D) : ccExt D x k.1 = x k := by simp [ccExt]

theorem ccExtFuera (x : D → ℝ) {k : ℕ} (h : k ∉ D) : ccExt D x k = 0 := by simp [ccExt,h]

theorem ccExtCota (x : D → ℝ) (k : ℕ) : |ccExt D x k| ≤ ‖x‖ := by
  unfold ccExt
  split_ifs with h
  · exact norm_le_pi_norm x ⟨k,h⟩
  · rw [abs_zero]; exact norm_nonneg _

theorem ccExtSuma (x : D → ℝ) {a : Finset ℕ} (ha : a ⊆ D) :
    ∑ l : D, (if l.1 ∈ a then (1:ℝ) else 0) * x l = ∑ k ∈ a, ccExt D x k := by
  have h1 : ∑ l : D, (if l.1 ∈ a then (1:ℝ) else 0) * x l =
      ∑ k ∈ D, (if k ∈ a then 1 else 0) * ccExt D x k := by
    rw [← sum_coe_sort D]
    exact sum_congr rfl fun l _ => by rw [ccExtDentro]
  rw [h1]
  simp only [ite_mul,one_mul,zero_mul]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr ha]

/-- Signo axial real. -/
def ccSigno (n : ℕ) (D : Finset ℕ) (k : ℕ) : ℝ :=
  (if k ∈ ejesF n D then 1 else 0) - (if k ∈ ejesC n D then 1 else 0)

theorem ccSignoFila {i : Fin s} (h : (R i).val ∈ D) : ccSigno n D (R i).val = 1 := by
  have h1 : (R i).val ∈ ejesF n D := enFilas.mpr ⟨h,(R i).isLt⟩
  have h2 : (R i).val ∉ ejesC n D := fun h => by have := (enColumnas.mp h).2.1; omega
  rw [ccSigno,if_pos h1,if_neg h2,sub_zero]

theorem ccSignoCol {j : Fin s} (h : n+(G j).val ∈ D) : ccSigno n D (n+(G j).val) = -1 := by
  have h1 : n+(G j).val ∉ ejesF n D := fun h => by have := (enFilas.mp h).2; omega
  have h2 : n+(G j).val ∈ ejesC n D := enColumnas.mpr ⟨h,by omega,by omega⟩
  rw [ccSigno,if_neg h1,if_pos h2,zero_sub]

theorem ccSignoObl {k : ℕ} (h : k ∈ oblicuas n) : ccSigno n D k = 0 := by
  have h0 := (mem_Ico.mp h).1
  have h1 : k ∉ ejesF n D := fun h => by have := (enFilas.mp h).2; omega
  have h2 : k ∉ ejesC n D := fun h => by have := (enColumnas.mp h).2.2; omega
  rw [ccSigno,if_neg h1,if_neg h2,sub_zero]

/-- Proyector axial sobre las líneas vivas. -/
def ccProy (n : ℕ) (D : Finset ℕ) : (D → ℝ) →ₗ[ℝ] (D → ℝ) where
  toFun x k := ccSigno n D k * (∑ l : D, ccSigno n D l * x l)/(2*talla n D)
  map_add' x y := by
    funext k
    simp only [Pi.add_apply,mul_add,sum_add_distrib,add_div]
  map_smul' t x := by
    funext k
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_left_comm _ t,← mul_sum]
    ring

/-- Desplazamientos de filas y columnas. -/
def ccX (R : Fin s → Fin n) (φ : ℕ → ℝ) (i : Fin s) : ℝ := φ (R i).val
def ccW (G : Fin s → Fin n) (φ : ℕ → ℝ) (j : Fin s) : ℝ := φ (n+(G j).val)

theorem ccSignoSuma (hR : Function.Injective R) (hG : Function.Injective G) (hD : D ⊆ Cara.lineas R G)
    {φ : ℕ → ℝ} (hφ : ∀ k, k ∉ D → φ k = 0) :
    ∑ k ∈ D, ccSigno n D k * φ k = ∑ i, ccX R φ i - ∑ j, ccW G φ j := by
  rw [ccLineas hR hG hD]
  have h1 : ∑ i ∈ ccF R D, ccSigno n D (R i).val * φ (R i).val = ∑ i, ccX R φ i := by
    change _ = ∑ i, φ (R i).val
    rw [← sum_subset (subset_univ (ccF R D)) fun i _ hi => hφ _ fun h => hi (ccEnF.mpr h)]
    exact sum_congr rfl fun i hi => by rw [ccSignoFila (ccEnF.mp hi),one_mul]
  have h2 : ∑ j ∈ ccE G D, ccSigno n D (n+(G j).val) * φ (n+(G j).val) = -∑ j, ccW G φ j := by
    change _ = -∑ j, φ (n+(G j).val)
    rw [← sum_subset (subset_univ (ccE G D)) fun j _ hj => hφ _ fun h => hj (ccEnE.mpr h),← sum_neg_distrib]
    exact sum_congr rfl fun j hj => by rw [ccSignoCol (ccEnE.mp hj),neg_one_mul]
  have h3 : ∑ k ∈ ccO n D, ccSigno n D k * φ k = 0 :=
    sum_eq_zero fun k hk => by rw [ccSignoObl (ccEnO.mp hk).1,zero_mul]
  rw [h1,h2,h3]
  ring

theorem ccProyLee (hR : Function.Injective R) (hG : Function.Injective G) (hD : D ⊆ Cara.lineas R G)
    (x : D → ℝ) (k : D) : ccProy n D x k =
      ccSigno n D k * ccDelta (talla n D) (ccX R (ccExt D x)) (ccW G (ccExt D x)) := by
  have h1 : ∑ l : D, ccSigno n D l * x l = ∑ k ∈ D, ccSigno n D k * ccExt D x k := by
    rw [← sum_coe_sort D]
    exact sum_congr rfl fun l _ => by rw [ccExtDentro]
  change ccSigno n D k * (∑ l : D, ccSigno n D l * x l)/(2*talla n D) = _
  rw [h1,ccSignoSuma hR hG hD fun k h => ccExtFuera x h,ccDelta,mul_div_assoc]

/-! ## Ecuaciones por líneas -/

/-- Suma de los desplazamientos de las oblicuas de una casilla. -/
def ccOm (R G : Fin s → Fin n) (Y : Finset (Fin s)) (φ : ℕ → ℝ) (i j : Fin s) : ℝ := ∑ k ∈ ccK R G Y i j, φ k

/-- Toda línea viva es una fila, una columna o una oblicua. -/
theorem ccCasos (hD : D ⊆ Cara.lineas R G) (k : D) :
    (∃ i ∈ ccF R D, k.1 = (R i).val) ∨ (∃ j ∈ ccE G D, k.1 = n+(G j).val) ∨ k.1 ∈ ccO n D := by
  obtain ⟨k,hk⟩ := k
  rcases (Cara.ejes k).mp (hD hk) with ⟨i,rfl⟩|⟨j,rfl⟩|h
  · exact .inl ⟨i,ccEnF.mpr hk,rfl⟩
  · exact .inr (.inl ⟨j,ccEnE.mpr hk,rfl⟩)
  · exact .inr (.inr (ccEnO.mpr ⟨h,hk⟩))

theorem ccKViva {i j : Fin s} (h : ccV R G A Y D i j) : ccK R G Y i j ⊆ ccO n D := by
  intro k hk
  obtain ⟨h1,h2⟩ := mem_filter.mp hk
  exact ccEnO.mpr ⟨h2,h.2 h1⟩

/-- Constantes de la inversa. -/
def ccK₂ (C σ : ℝ) : ℝ := 2*(1+(2*C+1)/((1-σ)/2))
def ccCte (C σ : ℝ) : ℝ := 6*ccK₂ C σ

theorem ccInversa (hR : Function.Injective R) (hG : Function.Injective G) (hσ : σ < 1)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (h : Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) D T)
    (hm : 0 < talla n D) (hε0 : 0 ≤ ε) (hε : 3*Y.card*(C/s) ≤ ε) (h1 : 2*ε ≤ (1-σ)/2)
    (h2 : 8*ccK₂ C σ*ε ≤ 1/2) (h3 : ε ≤ 1/2) (x : D → ℝ) :
    ‖x‖ ≤ ccCte C σ*‖fun k : D => ∑ a ∈ fibrasFila (catalogoCara R G) D,
      ccP R G A Y u v a * (if k.1 ∈ a then 1 else 0) * (∑ l : D, (if l.1 ∈ a then 1 else 0) * x l) +
        ccProy n D x k‖ := by
  let b : D → ℝ := fun k => ∑ a ∈ fibrasFila (catalogoCara R G) D,
      ccP R G A Y u v a * (if k.1 ∈ a then 1 else 0) * (∑ l : D, (if l.1 ∈ a then 1 else 0) * x l) +
        ccProy n D x k
  change ‖x‖ ≤ ccCte C σ*‖b‖
  let φ := ccExt D x
  let N := ccN R G A Y D (ccP R G A Y u v)
  let X := ccX R φ
  let W := ccW G φ
  let m := talla n D
  have hDat := ReinasFisica.Fisico.deClase he hσ
  have hI := ccPartida hR hG he h hε
  obtain ⟨hD,hF,hE,_,hms,_⟩ := ccTallas hR hG h
  have hC1 := he.1.uno
  have hγ : 0 < (1-σ)/2 := by linarith
  have hK₂ : 2 ≤ ccK₂ C σ := by
    have : 0 ≤ (2*C+1)/((1-σ)/2) := by positivity
    unfold ccK₂; linarith
  have hφ (k) : |φ k| ≤ ‖x‖ := ccExtCota x k
  have hb (k : D) : b k = ∑ a ∈ fibrasFila (catalogoCara R G) D,
      ccP R G A Y u v a * ((if k.1 ∈ a then 1 else 0) * ∑ l ∈ a, φ l) + ccSigno n D k * ccDelta m X W := by
    change _ + ccProy n D x k = _
    rw [ccProyLee hR hG hD]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [ccExtSuma x (mem_filter.mp ha).2,mul_assoc]
  have hfuera : ∀ a, a ∉ Cara.atomos R G A Y → ccP R G A Y u v a = 0 := fun a => ccPFuera
  have hlee (i j) : ∑ l ∈ celda R G Y i j, φ l = X i + W j + ccOm R G Y φ i j := ccLee φ i j
  have hbF (i) (hi : i ∈ ccF R D) : b ⟨(R i).val,ccEnF.mp hi⟩ =
      ∑ j, N i j*(X i+W j+ccOm R G Y φ i j) + ccDelta m X W := by
    rw [hb,ccFila hR hG _ _ hfuera,ccSignoFila (ccEnF.mp hi),one_mul]
    simp only [hlee]
    rfl
  have hbE (j) (hj : j ∈ ccE G D) : b ⟨n+(G j).val,ccEnE.mp hj⟩ =
      ∑ i, N i j*(X i+W j+ccOm R G Y φ i j) - ccDelta m X W := by
    rw [hb,ccColumna hR hG _ _ hfuera,ccSignoCol (ccEnE.mp hj),neg_one_mul,← sub_eq_add_neg]
    simp only [hlee]
    rfl
  have hbO (k) (hk : k ∈ ccO n D) : b ⟨k,(ccEnO.mp hk).2⟩ =
      φ k + ∑ i, ∑ j, (if k ∈ ccK R G Y i j then N i j else 0)*(X i+W j+ccOm R G Y φ i j) := by
    rw [hb,ccOblicua hR hG _ _ hfuera hk,ccSignoObl (ccEnO.mp hk).1,zero_mul,add_zero,
      ccPUno (ccEnO.mp hk).1,one_mul,sum_singleton]
    simp only [hlee]
    rfl
  let β := ‖b‖
  let ζ := β + 4*ε*‖x‖
  have hβ : 0 ≤ β := norm_nonneg _
  have hx0 : 0 ≤ ‖x‖ := norm_nonneg _
  have hζ : 0 ≤ ζ := by positivity
  have hbk (k : D) : |b k| ≤ β := norm_le_pi_norm b k
  have hom (i j) (t : ℝ) (ht : 0 ≤ t) (hk : ∀ k ∈ ccK R G Y i j, |φ k| ≤ t) : |ccOm R G Y φ i j| ≤ 2*t := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hk).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast ccDos i j) ht
  have hobl (k) (hk : k ∈ ccO n D) : |φ k| ≤ ζ := by
    have e1 : |∑ i, ∑ j, (if k ∈ ccK R G Y i j then N i j else 0)*(X i+W j+ccOm R G Y φ i j)| ≤ ε*(4*‖x‖) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans
        (sum_le_sum fun j _ => (?_ : _ ≤ (if k ∈ ccK R G Y i j then N i j else 0)*(4*‖x‖)))).trans ?_)
      · have h0 : 0 ≤ (if k ∈ ccK R G Y i j then N i j else 0) := by
          split_ifs
          exacts [(hI.valor i j).1,le_rfl]
        rw [abs_mul,abs_of_nonneg h0]
        refine mul_le_mul_of_nonneg_left ?_ h0
        have a1 := abs_add_three (X i) (W j) (ccOm R G Y φ i j)
        have a2 := hom i j ‖x‖ hx0 fun k _ => hφ k
        have a3 : |X i| ≤ ‖x‖ := hφ _
        have a4 : |W j| ≤ ‖x‖ := hφ _
        linarith
      · simp only [← sum_mul]
        exact mul_le_mul_of_nonneg_right (hI.carga k) (by positivity)
    have e2 := hbk ⟨k,(ccEnO.mp hk).2⟩
    rw [hbO k hk] at e2
    have e3 := abs_sub (φ k + ∑ i, ∑ j, (if k ∈ ccK R G Y i j then N i j else 0)*(X i+W j+ccOm R G Y φ i j))
      (∑ i, ∑ j, (if k ∈ ccK R G Y i j then N i j else 0)*(X i+W j+ccOm R G Y φ i j))
    rw [add_sub_cancel_right] at e3
    change |φ k| ≤ β + 4*ε*‖x‖
    linarith
  have hNom (i j) : |N i j*ccOm R G Y φ i j| ≤ N i j*(2*ζ) := by
    rw [abs_mul,abs_of_nonneg (hI.valor i j).1]
    by_cases hv : ccV R G A Y D i j
    · exact mul_le_mul_of_nonneg_left (hom i j ζ hζ fun k hk => hobl k (ccKViva hv hk)) (hI.valor i j).1
    · have : N i j = 0 := if_neg hv
      change N i j*_ ≤ N i j*_
      rw [this,zero_mul,zero_mul]
  have hX : ∀ i, i ∉ ccF R D → X i = 0 := fun i hi => ccExtFuera x fun h => hi (ccEnF.mpr h)
  have hW : ∀ j, j ∉ ccE G D → W j = 0 := fun j hj => ccExtFuera x fun h => hj (ccEnE.mpr h)
  have hg := ccEje (ε:=ε) hDat hm hms hX hW hI.cercaF hI.cercaE hI.fila hI.col
  have hg' : (1-σ)/2*(∑ i, X i^2 + ∑ j, W j^2) ≤
      ∑ i, ∑ j, N i j*(X i+W j)^2 + (∑ i, X i - ∑ j, W j)^2/(2*m) := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) hg
    linarith
  obtain ⟨cX,cW⟩ := ccCota (β:=β+2*ζ) hm hms (zero_le_one.trans hC1) hγ (by positivity) hF hE hX hW hI.valor
    (fun i hi => by linarith [hI.fila i hi]) (fun j hj => by linarith [hI.col j hj]) hg'
    (fun i hi => by
      have e1 := hbk ⟨(R i).val,ccEnF.mp hi⟩
      rw [hbF i hi] at e1
      have e2 : |∑ j, N i j*ccOm R G Y φ i j| ≤ 2*ζ := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun j _ => hNom i j).trans ?_)
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) (hI.fila' i)
      have e3 : ∑ j, N i j*(X i+W j+ccOm R G Y φ i j) = ∑ j, N i j*(X i+W j) + ∑ j, N i j*ccOm R G Y φ i j := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => mul_add _ _ _
      rw [e3] at e1
      have e4 := abs_sub (∑ j, N i j*(X i+W j) + ∑ j, N i j*ccOm R G Y φ i j + ccDelta m X W)
        (∑ j, N i j*ccOm R G Y φ i j)
      rw [show ∑ j, N i j*(X i+W j) + ∑ j, N i j*ccOm R G Y φ i j + ccDelta m X W -
        ∑ j, N i j*ccOm R G Y φ i j = ∑ j, N i j*(X i+W j) + ccDelta m X W by ring] at e4
      linarith)
    (fun j hj => by
      have e1 := hbk ⟨n+(G j).val,ccEnE.mp hj⟩
      rw [hbE j hj] at e1
      have e2 : |∑ i, N i j*ccOm R G Y φ i j| ≤ 2*ζ := by
        refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hNom i j).trans ?_)
        rw [← sum_mul]
        exact mul_le_of_le_one_left (by positivity) (hI.col' j)
      have e3 : ∑ i, N i j*(X i+W j+ccOm R G Y φ i j) = ∑ i, N i j*(X i+W j) + ∑ i, N i j*ccOm R G Y φ i j := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun j _ => mul_add _ _ _
      rw [e3] at e1
      have e4 := abs_sub (∑ i, N i j*(X i+W j) + ∑ i, N i j*ccOm R G Y φ i j - ccDelta m X W)
        (∑ i, N i j*ccOm R G Y φ i j)
      rw [show ∑ i, N i j*(X i+W j) + ∑ i, N i j*ccOm R G Y φ i j - ccDelta m X W -
        ∑ i, N i j*ccOm R G Y φ i j = ∑ i, N i j*(X i+W j) - ccDelta m X W by ring] at e4
      linarith)
  have hfin : ‖x‖ ≤ ccK₂ C σ*(β+2*ζ) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
    rw [Real.norm_eq_abs,← ccExtDentro x k]
    rcases ccCasos hD k with ⟨i,_,hk⟩|⟨j,_,hk⟩|hk
    · rw [hk]; exact cX i
    · rw [hk]; exact cW j
    · refine (hobl _ hk).trans ?_
      nlinarith
  have hz : ccK₂ C σ*(β+2*ζ) = 3*ccK₂ C σ*β + 8*ccK₂ C σ*ε*‖x‖ := by
    change ccK₂ C σ*(β+2*(β+4*ε*‖x‖)) = _
    ring
  rw [hz] at hfin
  have := mul_le_mul_of_nonneg_right h2 hx0
  change ‖x‖ ≤ 6*ccK₂ C σ*β
  linarith

end
end ReinasLlegadaSeis
