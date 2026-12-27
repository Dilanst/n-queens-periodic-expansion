import ReinasFormulas.Meta
import ReinasTercero.Comun3

/-! # Cierres de las tablas y de los vectores de líneas muestreados

Sumas, productos, constantes, igualdad desde un tamaño, cotas y lectura de un vector de líneas en las casillas. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasMalla ReinasExistencia
noncomputable section
open scoped Classical

/-! ## 1. Funciones lipschitzianas -/

/-- Lipschitziana en el cuadrado. -/
def cm_Lip2 (p : ℝ → ℝ → ℝ) (L : ℝ) : Prop :=
  ∀ x y x' y' : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → x' ∈ Set.Icc (0:ℝ) 1 →
    y' ∈ Set.Icc (0:ℝ) 1 → |p x y - p x' y'| ≤ L * (|x-x'| + |y-y'|)

/-- Lipschitziana en un conjunto. -/
def cm_Lip1 (I : Set ℝ) (υ : ℝ → ℝ) (L : ℝ) : Prop := ∀ s ∈ I, ∀ t ∈ I, |υ s - υ t| ≤ L * |s-t|

theorem cm_Lip2.sube {p : ℝ → ℝ → ℝ} {L M : ℝ} (h : cm_Lip2 p L) (hM : L ≤ M) : cm_Lip2 p M :=
  fun x y x' y' a b c d => (h x y x' y' a b c d).trans (mul_le_mul_of_nonneg_right hM (by positivity))

theorem cm_Lip1.sube {I : Set ℝ} {υ : ℝ → ℝ} {L M : ℝ} (h : cm_Lip1 I υ L) (hM : L ≤ M) : cm_Lip1 I υ M :=
  fun s hs t ht => (h s hs t ht).trans (mul_le_mul_of_nonneg_right hM (abs_nonneg _))

theorem cm_Lip2.cota {p : ℝ → ℝ → ℝ} {L : ℝ} (h : cm_Lip2 p L) (hL : 0 ≤ L) :
    ∀ x y : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → |p x y| ≤ |p 0 0| + 2*L := by
  intro x y hx hy
  have k := h x y 0 0 hx hy (by norm_num) (by norm_num)
  have h1 : |x-0| + |y-0| ≤ 2 := by
    rw [sub_zero,sub_zero,abs_of_nonneg hx.1,abs_of_nonneg hy.1]; linarith [hx.2,hy.2]
  have h2 := abs_sub_abs_le_abs_sub (p x y) (p 0 0)
  have h3 : L * (|x-0| + |y-0|) ≤ L*2 := mul_le_mul_of_nonneg_left h1 hL
  linarith

theorem cm_Lip1.cota {I : Set ℝ} {υ : ℝ → ℝ} {L r : ℝ} (h : cm_Lip1 I υ L) (hL : 0 ≤ L) {t : ℝ} (ht : t ∈ I)
    (hr : ∀ s ∈ I, |s-t| ≤ r) : ∀ s ∈ I, |υ s| ≤ |υ t| + L*r := by
  intro s hs
  have k := h s hs t ht
  have h2 := abs_sub_abs_le_abs_sub (υ s) (υ t)
  have h3 : L*|s-t| ≤ L*r := mul_le_mul_of_nonneg_left (hr s hs) hL
  linarith

theorem cm_prod {a b a' b' A B x y : ℝ} (ha : |a| ≤ A) (hb' : |b'| ≤ B) (hx : |a-a'| ≤ x) (hy : |b-b'| ≤ y) :
    |a*b - a'*b'| ≤ A*y + B*x := by
  have hA : 0 ≤ A := (abs_nonneg _).trans ha
  have hx0 : 0 ≤ x := (abs_nonneg _).trans hx
  have e : a*b - a'*b' = a*(b-b') + (a-a')*b' := by ring
  rw [e]
  refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul ha hy (abs_nonneg _) hA
  · rw [abs_mul,mul_comm B]; exact mul_le_mul hx hb' (abs_nonneg _) hx0

/-- En todo tramo, los centros divididos por n. -/
theorem cm_centroEn {n : ℕ} (hn : 0 < n) (l : LinFis n) : centroL l.val/n ∈ tramoL l.val.1 := by
  obtain ⟨⟨F,v⟩,h⟩ := l
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have h : v ∈ lineasFis n F := enTodas.mp h
  cases F <;> simp only [lineasFis,mem_Ico,mem_Ioo] at h <;> simp only [centroL,tramoL,Set.mem_Icc]
  all_goals
    have h1 : ((v:ℤ):ℝ) = (v:ℝ) := rfl
    obtain ⟨a,b⟩ := h
  · have a' : (0:ℝ) ≤ v := by exact_mod_cast a
    have b' : (v:ℝ) + 1 ≤ n := by exact_mod_cast (by omega : v+1 ≤ (n:ℤ))
    exact ⟨by positivity,by rw [div_le_one hx]; linarith⟩
  · have a' : (0:ℝ) ≤ v := by exact_mod_cast a
    have b' : (v:ℝ) + 1 ≤ n := by exact_mod_cast (by omega : v+1 ≤ (n:ℤ))
    exact ⟨by positivity,by rw [div_le_one hx]; linarith⟩
  · have a' : -(n:ℝ) ≤ v := by exact_mod_cast (by omega : -(n:ℤ) ≤ v)
    have b' : (v:ℝ) ≤ n := by exact_mod_cast (by omega : v ≤ (n:ℤ))
    exact ⟨by rw [le_div_iff₀ hx]; linarith,by rw [div_le_one hx]; linarith⟩
  · have a' : (0:ℝ) ≤ v := by exact_mod_cast a
    have b' : (v:ℝ) + 1 ≤ 2*n := by exact_mod_cast (by omega : v+1 ≤ 2*(n:ℤ))
    exact ⟨by positivity,by rw [div_le_iff₀ hx]; linarith⟩

theorem cm_casillaEn {n : ℕ} (hn : 0 < n) (i : Fin n) : (((i:ℕ):ℝ)+1/2)/n ∈ Set.Icc (0:ℝ) 1 := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have b' : ((i:ℕ):ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  exact ⟨by positivity,by rw [div_le_one hx]; linarith⟩

/-- El centro de la línea de una casilla es la forma de la familia en el centro de la casilla. -/
theorem cm_centroLinea (n : ℕ) (F : Fam) (i j : Fin n) : centroL (lineaC n F (i,j)) =
    cf F 0 * (((i:ℕ):ℝ)+1/2) + cf F 1 * (((j:ℕ):ℝ)+1/2) := by
  cases F <;> simp [centroL,lineaC,idx,cf] <;> ring

/-! ## 2. Tablas -/

variable {T T' : ∀ n, Fin n → Fin n → ℝ}

theorem MuestraTabla.cota (h : MuestraTabla T) : ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ n ≥ N, 0 < n → ∀ i j,
    |T n i j| ≤ K := by
  obtain ⟨_,p,⟨L,hL⟩,C,N,hC,h⟩ := h
  have hp := (cm_Lip2.sube (p := p) hL (le_max_left L 0)).cota (le_max_right L 0)
  refine ⟨|p 0 0| + 2*max L 0 + C,N,by positivity,fun n hn hp0 i j => ?_⟩
  have h1 := h n hn hp0 i j
  have h2 := hp _ _ (cm_casillaEn hp0 i) (cm_casillaEn hp0 j)
  have h3 : C/(n:ℝ)^2 ≤ C := div_le_self hC (one_le_pow₀ (by exact_mod_cast hp0))
  have h4 := abs_sub_abs_le_abs_sub (T n i j) (p ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n))
  linarith

theorem MuestraTabla.mas (h : MuestraTabla T) (h' : MuestraTabla T') :
    MuestraTabla fun n i j => T n i j + T' n i j := by
  obtain ⟨r,p,⟨L,hL⟩,C,N,hC,h⟩ := h
  obtain ⟨r',p',⟨L',hL'⟩,C',N',hC',h'⟩ := h'
  refine ⟨r.co_mas r',fun x y => p x y + p' x y,⟨L+L',fun x y x' y' a b c d => ?_⟩,C+C',max N N',by positivity,
    fun n hn hp i j => ?_⟩
  · have e : p x y + p' x y - (p x' y' + p' x' y') = (p x y - p x' y') + (p' x y - p' x' y') := by ring
    rw [e,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hL x y x' y' a b c d) (hL' x y x' y' a b c d))
  · have e (a b c d : ℝ) : a + b - (c + d) = (a-c) + (b-d) := by ring
    rw [e,add_div C C']
    exact (abs_add_le _ _).trans (add_le_add (h n (le_of_max_le_left hn) hp i j)
      (h' n (le_of_max_le_right hn) hp i j))

theorem MuestraTabla.por (h : MuestraTabla T) (h' : MuestraTabla T') :
    MuestraTabla fun n i j => T n i j * T' n i j := by
  obtain ⟨K,M,hK,hT⟩ := h.cota
  obtain ⟨r,p,⟨L,hL⟩,C,N,hC,h⟩ := h
  obtain ⟨r',p',⟨L',hL'⟩,C',N',hC',h'⟩ := h'
  have q := (cm_Lip2.sube (p := p) hL (le_max_left L 0)).cota (le_max_right L 0)
  have q' := (cm_Lip2.sube (p := p') hL' (le_max_left L' 0)).cota (le_max_right L' 0)
  let A := |p 0 0| + 2*max L 0
  let A' := |p' 0 0| + 2*max L' 0
  refine ⟨r.co_mul r',fun x y => p x y * p' x y,⟨A*L'+A'*L,fun x y x' y' a b c d => ?_⟩,K*C'+A'*C,
    max M (max N N'),by positivity,fun n hn hp i j => ?_⟩
  · refine (cm_prod (q x y a b) (q' x' y' c d) (hL x y x' y' a b c d) (hL' x y x' y' a b c d)).trans (le_of_eq ?_)
    simp only [A,A']; ring
  · have hn' := le_of_max_le_right hn
    refine (cm_prod (hT n (le_of_max_le_left hn) hp i j) (q' _ _ (cm_casillaEn hp i) (cm_casillaEn hp j))
      (h n (le_of_max_le_left hn') hp i j) (h' n (le_of_max_le_right hn') hp i j)).trans (le_of_eq ?_)
    simp only [A']; ring

theorem cm_tablaCte (c : ℝ) : MuestraTabla fun _ _ _ => c :=
  ⟨co_tablaCte c,fun _ _ => c,⟨0,fun x y x' y' _ _ _ _ => by simp⟩,0,0,le_rfl,fun n _ _ i j => by simp⟩

theorem MuestraTabla.escala (h : MuestraTabla T) (c : ℝ) : MuestraTabla fun n i j => c * T n i j :=
  (cm_tablaCte c).por h

theorem MuestraTabla.menos (h : MuestraTabla T) (h' : MuestraTabla T') :
    MuestraTabla fun n i j => T n i j - T' n i j := by
  have := h.mas (h'.escala (-1))
  simpa only [neg_one_mul,← sub_eq_add_neg] using this

/-- Sólo cuentan los tamaños grandes. -/
theorem MuestraTabla.desde (h : MuestraTabla T) {M : ℕ} (e : ∀ n ≥ M, 0 < n → ∀ i j, T' n i j = T n i j) :
    MuestraTabla T' := by
  obtain ⟨r,p,hL,C,N,hC,h⟩ := h
  refine ⟨r.co_error (C := 0) (N := M) le_rfl fun n hn hp i j => by simp [e n hn hp i j],p,hL,C,max M N,hC,
    fun n hn hp i j => ?_⟩
  rw [e n (le_of_max_le_left hn) hp i j]
  exact h n (le_of_max_le_right hn) hp i j

/-- Una tabla muestreada muestrea un perfil en el sentido de `ReinasCoste`. -/
theorem MuestraTabla.perfil (h : MuestraTabla T) : ∃ p, MuestreaPerfil p T := by
  obtain ⟨_,p,⟨L,hL⟩,C,N,hC,h⟩ := h
  refine ⟨p,⟨L,hL⟩,fun ε hε => ?_⟩
  obtain ⟨M,hM⟩ := exists_nat_gt (C/ε)
  refine ⟨max (max N M) 1,fun n hn i j => ?_⟩
  have hp : 0 < n := le_of_max_le_right hn
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have h1 := h n (le_of_max_le_left (le_of_max_le_left hn)) hp i j
  have h2 : (M:ℝ) ≤ n := by exact_mod_cast le_of_max_le_right (le_of_max_le_left hn)
  have h3 : C ≤ ε*n := by
    rw [div_lt_iff₀ hε] at hM
    nlinarith
  calc (n:ℝ) * |T n i j - p ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n)|
      ≤ n * (C/(n:ℝ)^2) := mul_le_mul_of_nonneg_left h1 hx.le
    _ = C/n := by field_simp; ring
    _ ≤ ε := by rw [div_le_iff₀ hx]; exact h3

/-! ## 3. Vectores de líneas -/

variable {u v : ∀ n, LinFis n → ℝ}

theorem cm_radio (F : Fam) : ∃ t ∈ tramoL F, ∀ s ∈ tramoL F, |s-t| ≤ 2 := by
  refine ⟨0,by cases F <;> simp [tramoL],fun s hs => ?_⟩
  cases F <;> simp only [tramoL,Set.mem_Icc] at hs <;> rw [sub_zero,abs_le] <;> constructor <;> linarith [hs.1,hs.2]

theorem cm_cotaLinea {υ : Fam → ℝ → ℝ} (h : ∀ F, ∃ L : ℝ, ∀ s ∈ tramoL F, ∀ t ∈ tramoL F, |υ F s - υ F t| ≤ L * |s-t|) :
    ∃ L A : ℝ, 0 ≤ L ∧ 0 ≤ A ∧ (∀ F, cm_Lip1 (tramoL F) (υ F) L) ∧ ∀ F, ∀ s ∈ tramoL F, |υ F s| ≤ A := by
  choose L hL using h
  have hS (F : Fam) : L F ≤ ∑ G, |L G| :=
    (le_abs_self _).trans (single_le_sum (f := fun G => |L G|) (fun G _ => abs_nonneg _) (mem_univ F))
  have h0 : 0 ≤ ∑ G, |L G| := sum_nonneg fun _ _ => abs_nonneg _
  have hl (F : Fam) : cm_Lip1 (tramoL F) (υ F) (∑ G, |L G|) := cm_Lip1.sube (υ := υ F) (hL F) (hS F)
  choose t ht hr using cm_radio
  refine ⟨∑ G, |L G|,∑ G, (|υ G (t G)| + (∑ G, |L G|)*2),h0,sum_nonneg fun _ _ => by positivity,hl,fun F s hs => ?_⟩
  exact ((hl F).cota h0 (ht F) (hr F) s hs).trans (single_le_sum (f := fun G => |υ G (t G)| + (∑ G, |L G|)*2)
    (fun _ _ => by positivity) (mem_univ F))

theorem MuestraLinea.cota (h : MuestraLinea u) : ∃ (K : ℝ) (N : ℕ), 0 ≤ K ∧ ∀ n ≥ N, 0 < n → ∀ l, |u n l| ≤ K := by
  obtain ⟨_,υ,hL,C,N,hC,h⟩ := h
  obtain ⟨L,A,_,hA,_,q⟩ := cm_cotaLinea hL
  refine ⟨A+C,N,by positivity,fun n hn hp l => ?_⟩
  have h1 := h n hn hp l
  have h2 := q _ _ (cm_centroEn hp l)
  have h3 : C/(n:ℝ)^2 ≤ C := div_le_self hC (one_le_pow₀ (by exact_mod_cast hp))
  have h4 := abs_sub_abs_le_abs_sub (u n l) (υ l.val.1 (centroL l.val/n))
  linarith

theorem MuestraLinea.mas (h : MuestraLinea u) (h' : MuestraLinea v) : MuestraLinea fun n l => u n l + v n l := by
  obtain ⟨r,υ,hL,C,N,hC,h⟩ := h
  obtain ⟨r',υ',hL',C',N',hC',h'⟩ := h'
  refine ⟨r.co_mas r',fun F s => υ F s + υ' F s,fun F => ?_,C+C',max N N',by positivity,fun n hn hp l => ?_⟩
  · obtain ⟨L,hL⟩ := hL F
    obtain ⟨L',hL'⟩ := hL' F
    refine ⟨L+L',fun s hs t ht => ?_⟩
    have e : υ F s + υ' F s - (υ F t + υ' F t) = (υ F s - υ F t) + (υ' F s - υ' F t) := by ring
    rw [e,add_mul]
    exact (abs_add_le _ _).trans (add_le_add (hL s hs t ht) (hL' s hs t ht))
  · have e (a b c d : ℝ) : a + b - (c + d) = (a-c) + (b-d) := by ring
    rw [e,add_div]
    exact (abs_add_le _ _).trans (add_le_add (h n (le_of_max_le_left hn) hp l) (h' n (le_of_max_le_right hn) hp l))

theorem MuestraLinea.por (h : MuestraLinea u) (h' : MuestraLinea v) : MuestraLinea fun n l => u n l * v n l := by
  obtain ⟨K,M,hK,hu⟩ := h.cota
  obtain ⟨r,υ,hL,C,N,hC,h⟩ := h
  obtain ⟨r',υ',hL',C',N',hC',h'⟩ := h'
  obtain ⟨L,A,hL0,hA,lip,q⟩ := cm_cotaLinea hL
  obtain ⟨L',A',hL0',hA',lip',q'⟩ := cm_cotaLinea hL'
  refine ⟨r.co_mul r',fun F s => υ F s * υ' F s,fun F => ⟨A*L'+A'*L,fun s hs t ht => ?_⟩,K*C'+A'*C,
    max M (max N N'),by positivity,fun n hn hp l => ?_⟩
  · refine (cm_prod (q F s hs) (q' F t ht) (lip F s hs t ht) (lip' F s hs t ht)).trans (le_of_eq ?_); ring
  · have hn' := le_of_max_le_right hn
    refine (cm_prod (hu n (le_of_max_le_left hn) hp l) (q' _ _ (cm_centroEn hp l))
      (h n (le_of_max_le_left hn') hp l) (h' n (le_of_max_le_right hn') hp l)).trans (le_of_eq ?_)
    ring

/-- Una constante en cada familia. -/
theorem cm_lineaCte (c : Fam → ℝ) : MuestraLinea fun _ l => c l.val.1 :=
  ⟨co_lineaCte c,fun F _ => c F,fun F => ⟨0,fun s _ t _ => by simp⟩,0,0,le_rfl,fun n _ _ l => by simp⟩

theorem MuestraLinea.escala (h : MuestraLinea u) (c : ℝ) : MuestraLinea fun n l => c * u n l :=
  (cm_lineaCte fun _ => c).por h

theorem MuestraLinea.menos (h : MuestraLinea u) (h' : MuestraLinea v) : MuestraLinea fun n l => u n l - v n l := by
  have := h.mas (h'.escala (-1))
  simpa only [neg_one_mul,← sub_eq_add_neg] using this

theorem MuestraLinea.desde (h : MuestraLinea u) {M : ℕ} (e : ∀ n ≥ M, 0 < n → ∀ l, v n l = u n l) :
    MuestraLinea v := by
  obtain ⟨r,υ,hL,C,N,hC,h⟩ := h
  refine ⟨r.co_error (C := 0) (N := M) le_rfl fun n hn hp l => by simp [e n hn hp l],υ,hL,C,max M N,hC,
    fun n hn hp l => ?_⟩
  rw [e n (le_of_max_le_left hn) hp l]
  exact h n (le_of_max_le_right hn) hp l

/-- Leer un vector muestreado en la línea de la familia F de cada casilla da una tabla muestreada. -/
theorem MuestraLinea.lee (h : MuestraLinea u) (F : Fam) : MuestraTabla fun n i j => u n (ma_Lin n F (i,j)) := by
  obtain ⟨r,υ,hL,C,N,hC,h⟩ := h
  obtain ⟨L,A,hL0,_,lip,_⟩ := cm_cotaLinea hL
  have en {x y : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (hy : y ∈ Set.Icc (0:ℝ) 1) : cf F 0 * x + cf F 1 * y ∈ tramoL F := by
    cases F <;> simp [cf,tramoL] at * <;> constructor <;> linarith [hx.1,hx.2,hy.1,hy.2]
  have c0 : |cf F 0| ≤ 1 := by cases F <;> simp [cf]
  have c1 : |cf F 1| ≤ 1 := by cases F <;> simp [cf]
  refine ⟨r.co_lectura F,fun x y => υ F (cf F 0 * x + cf F 1 * y),⟨L,fun x y x' y' hx hy hx' hy' => ?_⟩,C,N,hC,
    fun n hn hp i j => ?_⟩
  · refine (lip F _ (en hx hy) _ (en hx' hy')).trans (mul_le_mul_of_nonneg_left ?_ hL0)
    have e : cf F 0 * x + cf F 1 * y - (cf F 0 * x' + cf F 1 * y') = cf F 0 * (x-x') + cf F 1 * (y-y') := by ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [abs_mul]
    · exact mul_le_of_le_one_left (abs_nonneg _) c0
    · exact mul_le_of_le_one_left (abs_nonneg _) c1
  · have k := h n hn hp (ma_Lin n F (i,j))
    have e : centroL (ma_Lin n F (i,j)).val/n = cf F 0 * ((((i:ℕ):ℝ)+1/2)/n) + cf F 1 * ((((j:ℕ):ℝ)+1/2)/n) := by
      rw [show (ma_Lin n F (i,j)).val = lineaC n F (i,j) from rfl,cm_centroLinea]; ring
    rwa [e] at k

end
end ReinasTercero
#print axioms ReinasTercero.MuestraTabla.por
#print axioms ReinasTercero.MuestraTabla.perfil
#print axioms ReinasTercero.MuestraLinea.lee
