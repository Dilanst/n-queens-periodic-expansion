import ReinasC2Filas

namespace ReinasC2Cierre.Mascaras
open Finset Metric ReinasFisica ReinasNexos ReinasEmpareja
open ReinasEstabilidad (OrdenFila Posicion)
open ReinasTrayecto (numerados Corto tramoD vivas atomos celda cuatroIgual)
open ReinasEnergia (idD idA)
open ReinasMascara (cuatro cardCuatro)
open ReinasC2Filas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

abbrev Sit (s : ℕ) := Fin s × Fin s
abbrev Ob (n : ℕ) := Fin (2*n) ⊕ Fin (2*n)
abbrev Tipo (n s : ℕ) := (Sit s ⊕ Sit s) ⊕ Ob n
abbrev Estado (n s : ℕ) := Newton.X s × (Ob n → ℂ)

variable {n t s : ℕ} {C σ α ε : ℝ}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {A : Finset (Sit s)}

/-- Diagonales del tablero original. Las dos familias tienen etiquetas disjuntas. -/
def nombre : Ob n → ℕ
  | .inl k => 2*n + k.val
  | .inr k => 4*n + k.val

def tramo (R G : Fin s → Fin n) (A : Finset (Sit s)) (k : Ob n) :=
  A.filter fun e => nombre k ∈ cuatro (R e.1) (G e.2)

theorem carga {π : OrdenFila n} {z : Posicion n} {R G : Fin (n-t) → Fin n}
    {M : Fin (n-t) → Fin (n-t) → ℝ} {u v : Fin (n-t) → ℝ}
    (hα : 0 ≤ α) (hc : Corto π t z α) (h : numerados π t z R G)
    (he : Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (k : Ob n) :
    (∑ e ∈ tramo R G (Precios.mascara π t z R G) k, M e.1 e.2) ≤ α*C := by
  let U := tramo R G (Precios.mascara π t z R G) k
  let f := fun e : Sit (n-t) => cuatro (R e.1) (G e.2)
  have hf : Function.Injective f := by
    intro i j hij
    obtain ⟨h₁,h₂⟩ := cuatroIgual hij
    exact Prod.ext (h.1 h₁) (h.2.1 h₂)
  have hm : U.image f ⊆ tramoD π t z (nombre k) := by
    intro S hS
    obtain ⟨e,he',rfl⟩ := mem_image.mp hS
    obtain ⟨ha,hk⟩ := mem_filter.mp he'
    exact mem_filter.mpr ⟨(celda _ _).mpr (mem_filter.mp ha).2,cardCuatro _ _,hk⟩
  have hC := zero_le_one.trans he.1.uno
  have hs : 0 < ((n-t:ℕ):ℝ) := by exact_mod_cast he.1.tam
  by_cases hue : U.Nonempty
  · obtain ⟨i,hi⟩ := hue
    have hv := (mem_filter.mp (mem_filter.mp hi).1).2 (mem_filter.mp hi).2
    have ht : 2*n ≤ nombre k := by cases k <;> simp only [nombre] <;> omega
    have hb := card_le_card hm
    rw [card_image_of_injective _ hf] at hb
    have hcard := ((Nat.cast_le (α:=ℝ)).mpr hb).trans ((div_le_iff₀ hs).mp (hc _ hv ht))
    rw [← mul_le_mul_iff_of_pos_left hs,mul_sum]
    refine (sum_le_sum fun e _ => (he.1.entrada e.1 e.2).2).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard hC).trans_eq (by ring)
  change (∑ e ∈ U, M e.1 e.2) ≤ _
  rw [not_nonempty_iff_eq_empty.mp hue,sum_empty]
  exact mul_nonneg hα hC

def ejes (M : Fin s → Fin s → ℝ) : (Sit s → ℂ) →L[ℂ] Newton.X s :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b => (fun i => ∑ j, (M i j:ℂ) * b (i,j),
      fun j => ∑ i, (M i j:ℂ) * b (i,j))
    map_add' := by intro x y; apply Prod.ext <;> funext i <;> simp [mul_add,sum_add_distrib]
    map_smul' := by intro a x; apply Prod.ext <;> funext i <;> simp [smul_eq_mul,mul_sum,mul_left_comm] }

def diagonales (M : Fin s → Fin s → ℝ) (U : Ob n → Finset (Sit s)) :
    (Sit s → ℂ) →L[ℂ] (Ob n → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b k => ∑ e ∈ U k, (M e.1 e.2:ℂ) * b e
    map_add' := by intro x y; funext k; simp [mul_add,sum_add_distrib]
    map_smul' := by intro a x; funext k; simp [smul_eq_mul,mul_sum,mul_left_comm] }

def par : Newton.X s →L[ℂ] (Sit s → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x e => x.1 e.1 + x.2 e.2
    map_add' := by intro x y; funext e; simp; ring
    map_smul' := by intro a x; funext e; simp [smul_eq_mul,mul_add] }

def cruz (R G : Fin s → Fin n) : (Ob n → ℂ) →L[ℂ] (Sit s → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x e => x (.inl (idD (R e.1) (G e.2))) + x (.inr (idA (R e.1) (G e.2)))
    map_add' := by intro x y; funext e; simp; ring
    map_smul' := by intro a x; funext e; simp [smul_eq_mul,mul_add] }

/-- Suma de desplazamientos en una torre, una reina o una vacante. -/
def lineas (R G : Fin s → Fin n) (a : Tipo n s) : Estado n s →L[ℂ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => match a with
      | .inl (.inl e) => par x.1 e
      | .inl (.inr e) => par x.1 e + cruz R G x.2 e
      | .inr k => x.2 k
    map_add' := by
      intro x y
      rcases a with (e | e) | k <;> simp
      ring
    map_smul' := by
      intro c x
      rcases a with (e | e) | k <;> simp [smul_eq_mul,mul_add] }

def reinas (z : Fin s → ℂ) : (Tipo n s → ℂ) →L[ℂ] (Sit s → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b e => z e.1*b (.inl (.inr e))
    map_add' := by intro x y; funext e; simp [mul_add]
    map_smul' := by intro a x; funext e; simp [smul_eq_mul,mul_left_comm] }

def mezcla (z : Fin s → ℂ) : (Tipo n s → ℂ) →L[ℂ] (Sit s → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b e => (1-z e.1)*b (.inl (.inl e)) + z e.1*b (.inl (.inr e))
    map_add' := by intro x y; funext e; simp; ring
    map_smul' := by intro a x; funext e; simp [smul_eq_mul,mul_add,mul_left_comm] }

def vacantes : (Tipo n s → ℂ) →L[ℂ] (Ob n → ℂ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun b k => b (.inr k)
    map_add' := by intro x y; rfl
    map_smul' := by intro a x; rfl }

def pesos (M : Fin s → Fin s → ℝ) (U : Ob n → Finset (Sit s)) (z : Fin s → ℂ) :
    (Tipo n s → ℂ) →L[ℂ] Estado n s :=
  ((ejes M).comp (mezcla z)).prod (vacantes + (diagonales M U).comp (reinas z))

def ajuste (M : Fin s → Fin s → ℝ) : Estado n s →L[ℂ] Estado n s :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x => (Newton.J M x.1 - ejes M (par x.1),0)
    map_add' := by intro x y; apply Prod.ext <;> simp; abel
    map_smul' := by intro a x; apply Prod.ext <;> simp [smul_sub] }

def expLinea (R G : Fin s → Fin n) (x : Estado n s) (a : Tipo n s) :=
  Complex.exp (lineas R G a x)

/-- Margen corregido de las dos clases de pesos M(1-zᵢ), Mzᵢ.
    La corrección de las líneas axiales usa el calibre de Newton.J. -/
def margen (M : Fin s → Fin s → ℝ) (R G : Fin s → Fin n) (U : Ob n → Finset (Sit s))
    (p : (Fin s → ℂ) × Estado n s) : Estado n s :=
  ajuste M p.2 + pesos M U p.1 (expLinea R G p.2) -
    (((fun _ => 1),(fun _ => 1)),(fun _ => 1))

variable {R G : Fin s → Fin n} {U : Ob n → Finset (Sit s)} {z : Fin s → ℂ}

theorem regular (M : Fin s → Fin s → ℝ) (R G : Fin s → Fin n) (U : Ob n → Finset (Sit s))
    (p : (Fin s → ℂ) × Estado n s) : AnalyticAt ℂ (margen M R G U) p := by
  have hx := (ContinuousLinearMap.snd ℂ (Fin s → ℂ) (Estado n s)).analyticAt p
  have hz : ∀ i, AnalyticAt ℂ (fun q : (Fin s → ℂ) × Estado n s => q.1 i) p :=
    analyticAt_pi_iff.mp ((ContinuousLinearMap.fst ℂ (Fin s → ℂ) (Estado n s)).analyticAt p)
  have he (a : Tipo n s) : AnalyticAt ℂ
      (fun q : (Fin s → ℂ) × Estado n s => expLinea R G q.2 a) p :=
    (((lineas R G a).analyticAt p.2).comp hx).cexp'
  have hm : AnalyticAt ℂ (fun q : (Fin s → ℂ) × Estado n s =>
      mezcla q.1 (expLinea R G q.2)) p :=
    AnalyticAt.pi fun e => ((analyticAt_const.sub (hz e.1)).mul (he (.inl (.inl e)))).add
      ((hz e.1).mul (he (.inl (.inr e))))
  have hr : AnalyticAt ℂ (fun q : (Fin s → ℂ) × Estado n s =>
      reinas q.1 (expLinea R G q.2)) p :=
    AnalyticAt.pi fun e => (hz e.1).mul (he (.inl (.inr e)))
  have hv : AnalyticAt ℂ (fun q : (Fin s → ℂ) × Estado n s =>
      vacantes (expLinea R G q.2)) p := AnalyticAt.pi fun k => he (.inr k)
  have h₁ := AnalyticAt.comp (f := fun q : (Fin s → ℂ) × Estado n s =>
      mezcla q.1 (expLinea R G q.2)) (x:=p) ((ejes M).analyticAt _) hm
  have h₂ := AnalyticAt.comp (f := fun q : (Fin s → ℂ) × Estado n s =>
      reinas q.1 (expLinea R G q.2)) (x:=p) ((diagonales M U).analyticAt _) hr
  exact ((((ajuste M).analyticAt p.2).comp hx).add (h₁.prod (hv.add h₂))).sub analyticAt_const

def deriva (R G : Fin s → Fin n) (x : Estado n s) : Estado n s →L[ℂ] (Tipo n s → ℂ) :=
  ContinuousLinearMap.pi fun a => expLinea R G x a • lineas R G a

theorem jacobiano (M : Fin s → Fin s → ℝ) (R G : Fin s → Fin n)
    (U : Ob n → Finset (Sit s)) (z : Fin s → ℂ) (x : Estado n s) :
    fderiv ℂ (fun y => margen M R G U (z,y)) x = ajuste M + (pesos M U z).comp (deriva R G x) := by
  have hd : HasFDerivAt (expLinea R G) (deriva R G x) x := by
    unfold expLinea deriva
    exact hasFDerivAt_pi.mpr fun a => (lineas R G a).hasFDerivAt.cexp
  exact (((ajuste M).hasFDerivAt.add ((pesos M U z).hasFDerivAt.comp x hd)).sub_const
    (((fun _ => 1),(fun _ => 1)),(fun _ => 1))).fderiv

theorem normaEjes (hm : Newton.Datos M C σ) (b : Sit s → ℂ) : ‖ejes M b‖ ≤ ‖b‖ := by
  apply (Newton.caja _ (norm_nonneg b)).mpr
  have hh (i j) : ‖(M i j:ℂ) * b (i,j)‖ ≤ M i j * ‖b‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hm.entrada i j).1]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm b _) (hm.entrada i j).1
  constructor
  · intro i
    change ‖∑ j, (M i j:ℂ) * b (i,j)‖ ≤ _
    refine (norm_sum_le _ _).trans ((sum_le_sum fun j _ => hh i j).trans_eq ?_)
    rw [← sum_mul,hm.filas,one_mul]
  intro j
  change ‖∑ i, (M i j:ℂ) * b (i,j)‖ ≤ _
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hh i j).trans_eq ?_)
  rw [← sum_mul,hm.columnas,one_mul]

theorem normaDiagonales (hm : Newton.Datos M C σ) (hε : 0 ≤ ε)
    (hu : ∀ k, ∑ e ∈ U k, M e.1 e.2 ≤ ε) (b : Sit s → ℂ) :
    ‖diagonales M U b‖ ≤ ε * ‖b‖ := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro k
  change ‖∑ e ∈ U k, (M e.1 e.2:ℂ) * b e‖ ≤ _
  refine (norm_sum_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (hu k) (norm_nonneg b)))
  rw [sum_mul]
  refine sum_le_sum fun e _ => ?_
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (hm.entrada _ _).1]
  exact mul_le_mul_of_nonneg_left (norm_le_pi_norm b _) (hm.entrada _ _).1

theorem cotaZ (hz : z ∈ ball (0:Fin s → ℂ) 8) (i : Fin s) : ‖z i‖ ≤ 8 :=
  (norm_le_pi_norm z i).trans (mem_ball_zero_iff.mp hz).le

theorem normaPesos (hm : Newton.Datos M C σ) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (hu : ∀ k, ∑ e ∈ U k, M e.1 e.2 ≤ ε) (hz : z ∈ ball (0:Fin s → ℂ) 8)
    (b : Tipo n s → ℂ) : ‖pesos M U z b‖ ≤ 17 * ‖b‖ := by
  rw [Prod.norm_def,max_le_iff]
  have hr : ‖reinas z b‖ ≤ 8*‖b‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro e
    change ‖z e.1 * b (.inl (.inr e))‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (cotaZ hz _) (norm_le_pi_norm b _) (norm_nonneg _) (by norm_num)
  constructor
  · refine (normaEjes hm (mezcla z b)).trans ?_
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro e
    have h' : ‖1-z e.1‖ ≤ 9 := (norm_sub_le _ _).trans (by
      rw [norm_one]; linarith only [cotaZ hz e.1])
    change ‖(1-z e.1)*b (.inl (.inl e)) + z e.1*b (.inl (.inr e))‖ ≤ _
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact (add_le_add (mul_le_mul h' (norm_le_pi_norm b _) (norm_nonneg _) (by norm_num))
      (mul_le_mul (cotaZ hz _) (norm_le_pi_norm b _) (norm_nonneg _) (by norm_num))).trans_eq (by ring)
  have hv : ‖vacantes b‖ ≤ ‖b‖ :=
    (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun k => norm_le_pi_norm b (.inr k)
  change ‖vacantes b + diagonales M U (reinas z b)‖ ≤ _
  refine (norm_add_le _ _).trans ?_
  have ht := (normaDiagonales hm hε hu (reinas z b)).trans
    (mul_le_of_le_one_left (norm_nonneg _) he)
  linarith only [hv,hr,ht,norm_nonneg b]

theorem parLe (x : Newton.X s) (e : Sit s) : ‖par x e‖ ≤ 2*‖x‖ := by
  rw [two_mul]
  exact (norm_add_le _ _).trans (add_le_add ((Newton.coords x).1 e.1) ((Newton.coords x).2 e.2))

theorem cruzLe (R G : Fin s → Fin n) (x : Ob n → ℂ) (e : Sit s) :
    ‖cruz R G x e‖ ≤ 2*‖x‖ := by
  rw [two_mul]
  change ‖x (.inl (idD (R e.1) (G e.2))) + x (.inr (idA (R e.1) (G e.2)))‖ ≤ _
  exact (norm_add_le _ _).trans (add_le_add (norm_le_pi_norm x _) (norm_le_pi_norm x _))

theorem lineasLe (R G : Fin s → Fin n) (x : Estado n s) (a : Tipo n s) :
    ‖lineas R G a x‖ ≤ 4*‖x‖ := by
  have hx : ‖x.1‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_left _ _
  have hy : ‖x.2‖ ≤ ‖x‖ := by rw [Prod.norm_def]; exact le_max_right _ _
  rcases a with (e | e) | k
  · exact (parLe x.1 e).trans (by linarith [norm_nonneg x])
  · change ‖par x.1 e + cruz R G x.2 e‖ ≤ _
    exact (norm_add_le _ _).trans (by linarith only [parLe x.1 e,cruzLe R G x.2 e,hx,hy])
  exact (norm_le_pi_norm x.2 k).trans (by linarith [norm_nonneg x])

theorem variacion (hm : Newton.Datos M C σ) (hε : 0 ≤ ε) (he : ε ≤ 1)
    (hu : ∀ k, ∑ e ∈ U k, M e.1 e.2 ≤ ε) (hz : z ∈ ball (0:Fin s → ℂ) 8)
    (R G : Fin s → Fin n) (x : Estado n s) (hx : 4*‖x‖ ≤ 1) :
    ‖fderiv ℂ (fun y => margen M R G U (z,y)) x -
      fderiv ℂ (fun y => margen M R G U (z,y)) 0‖ ≤ 544*‖x‖ := by
  rw [jacobiano,jacobiano,add_sub_add_left_eq_sub]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  change ‖pesos M U z (deriva R G x w) - pesos M U z (deriva R G 0 w)‖ ≤ _
  rw [← map_sub]
  refine (normaPesos hm hε he hu hz _).trans ?_
  have hd : ‖deriva R G x w - deriva R G 0 w‖ ≤ 8*‖x‖*(4*‖w‖) := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro a
    change ‖Complex.exp (lineas R G a x) * lineas R G a w -
      Complex.exp (lineas R G a 0) * lineas R G a w‖ ≤ _
    rw [map_zero,Complex.exp_zero,← sub_mul,norm_mul]
    have h := lineasLe R G x a
    exact mul_le_mul ((Complex.norm_exp_sub_one_le (h.trans hx)).trans
      (by linarith only [h] : 2*‖lineas R G a x‖ ≤ 8*‖x‖)) (lineasLe R G w a)
      (norm_nonneg _) (by positivity)
  exact (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 17)).trans_eq (by ring)

theorem inicio (hm : Newton.Datos M C σ) (hε : 0 ≤ ε)
    (hu : ∀ k, ∑ e ∈ U k, M e.1 e.2 ≤ ε) (hz : z ∈ ball (0:Fin s → ℂ) 8)
    (R G : Fin s → Fin n) : ‖margen M R G U (z,0)‖ ≤ 8*ε := by
  let b := fun e : Sit s => z e.1
  have hb : ‖b‖ ≤ 8 := (pi_norm_le_iff_of_nonneg (by norm_num)).mpr fun e => cotaZ hz _
  have ho : expLinea R G 0 = fun _ => 1 := by funext a; simp [expLinea]
  have hmz : mezcla z (fun _ : Tipo n s => (1:ℂ)) = (fun _ => 1) := by
    funext e
    change (1-z e.1)*1 + z e.1*1 = (1:ℂ)
    ring
  have ha : ejes M (fun _ => 1) = ((fun _ => 1),(fun _ => 1)) := by
    apply Prod.ext
    · funext i
      change ∑ j, (M i j:ℂ)*1 = 1
      simp only [mul_one,← Complex.ofReal_sum,hm.filas,Complex.ofReal_one]
    funext j
    change ∑ i, (M i j:ℂ)*1 = 1
    simp only [mul_one,← Complex.ofReal_sum,hm.columnas,Complex.ofReal_one]
  have hd : reinas z (fun _ : Tipo n s => (1:ℂ)) = b := by
    funext e
    exact mul_one _
  unfold margen
  simp only [map_zero,zero_add,ho]
  rw [Prod.norm_def,max_le_iff]
  constructor
  · change ‖ejes M (mezcla z (fun _ : Tipo n s => 1)) - ((fun _ => 1),(fun _ => 1))‖ ≤ _
    rw [hmz,ha,sub_self,norm_zero]
    positivity
  change ‖((fun _ => (1:ℂ)) + diagonales M U (reinas z (fun _ => 1))) - (fun _ => 1)‖ ≤ _
  rw [hd,add_sub_cancel_left]
  exact (normaDiagonales hm hε hu _).trans
    ((mul_le_mul_of_nonneg_left hb hε).trans_eq (mul_comm _ _))

def acopla (M : Fin s → Fin s → ℝ) (R G : Fin s → Fin n) (z : Fin s → ℂ) :
    (Ob n → ℂ) →L[ℂ] Newton.X s :=
  (ejes M).comp (LinearMap.toContinuousLinearMap {
    toFun := fun x e => z e.1 * cruz R G x e
    map_add' := by intro x y; funext e; simp [mul_add]
    map_smul' := by intro a x; funext e; simp [smul_eq_mul,mul_left_comm] })

theorem acoplaLe (hm : Newton.Datos M C σ) (hz : z ∈ ball (0:Fin s → ℂ) 8)
    (R G : Fin s → Fin n) : ‖acopla M R G z‖ ≤ 16 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  refine (normaEjes hm (fun e => z e.1 * cruz R G x e)).trans ?_
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro e
  rw [norm_mul]
  exact (mul_le_mul (cotaZ hz _) (cruzLe R G x e) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

theorem bloqueAxial (M : Fin s → Fin s → ℝ) (R G : Fin s → Fin n)
    (U : Ob n → Finset (Sit s)) (z : Fin s → ℂ) (x : Estado n s) :
    (fderiv ℂ (fun y => margen M R G U (z,y)) 0 x).1 =
      Newton.J M x.1 + acopla M R G z x.2 := by
  rw [jacobiano]
  change Newton.J M x.1 - ejes M (par x.1) + ejes M (mezcla z (deriva R G 0 x)) =
    Newton.J M x.1 + ejes M (fun e => z e.1 * cruz R G x.2 e)
  have hb : mezcla z (deriva R G 0 x) = par x.1 + fun e => z e.1 * cruz R G x.2 e := by
    funext e
    let a : Tipo n s := .inl (.inl e)
    let b : Tipo n s := .inl (.inr e)
    change (1-z e.1) * (Complex.exp (lineas R G a 0) * lineas R G a x) +
      z e.1 * (Complex.exp (lineas R G b 0) * lineas R G b x) = _
    rw [map_zero,map_zero,Complex.exp_zero]
    change (1-z e.1)*(1*par x.1 e) + z e.1*(1*(par x.1 e + cruz R G x.2 e)) =
      par x.1 e + z e.1 * cruz R G x.2 e
    ring
  rw [hb,map_add]
  abel

theorem bloqueOblicuo (hm : Newton.Datos M C σ) (hε : 0 ≤ ε)
    (hu : ∀ k, ∑ e ∈ U k, M e.1 e.2 ≤ ε) (hz : z ∈ ball (0:Fin s → ℂ) 8)
    (R G : Fin s → Fin n) (x : Estado n s) :
    ‖(fderiv ℂ (fun y => margen M R G U (z,y)) 0 x).2 - x.2‖ ≤ 32*ε*‖x‖ := by
  rw [jacobiano]
  have hv : vacantes (deriva R G 0 x) = x.2 := by
    funext k
    change Complex.exp (lineas R G (.inr k) 0) * lineas R G (.inr k) x = x.2 k
    rw [map_zero,Complex.exp_zero,one_mul]
    rfl
  change ‖(0 + (vacantes (deriva R G 0 x) + diagonales M U (reinas z (deriva R G 0 x)))) - x.2‖ ≤ _
  rw [zero_add,hv,add_sub_cancel_left]
  have hb : ‖reinas z (deriva R G 0 x)‖ ≤ 32*‖x‖ := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro e
    let a : Tipo n s := .inl (.inr e)
    change ‖z e.1 * (Complex.exp (lineas R G a 0) * lineas R G a x)‖ ≤ _
    rw [map_zero,Complex.exp_zero,one_mul,norm_mul]
    exact (mul_le_mul (cotaZ hz _) (lineasLe R G x a) (norm_nonneg _) (by norm_num)).trans_eq (by ring)
  exact (normaDiagonales hm hε hu _).trans
    ((mul_le_mul_of_nonneg_left hb hε).trans_eq (by ring))

def K (C σ : ℝ) := 1+17*(4*Escala.coste C (1-σ))

def umbral (C σ : ℝ) := 1 / (131072*(K C σ)^2*C)

theorem escala (hC : 1 ≤ C) (hσ : σ < 1) : 1 ≤ K C σ ∧ 0 < umbral C σ := by
  have h := sub_pos.mpr hσ
  have hc := zero_lt_one.trans_le hC
  have hA : 0 ≤ Escala.coste C (1-σ) := by unfold Escala.coste; positivity
  have hk : 1 ≤ K C σ := by unfold K; linarith
  have hk' := zero_lt_one.trans_le hk
  exact ⟨hk,by unfold umbral; positivity⟩

theorem pequeno (hC : 1 ≤ C) (hσ : σ < 1) (hα : 0 < α) (ht : α ≤ umbral C σ) :
    0 < α*C ∧ α*C ≤ 1 ∧ 32*K C σ*(α*C) ≤ 1/2 ∧
    4*(32*K C σ*(α*C)) ≤ 1 ∧ 64*(K C σ)^2*544*(α*C) < 1/2 := by
  have hk := (escala hC hσ).1
  have hp := zero_lt_one.trans_le hk
  have hc := zero_lt_one.trans_le hC
  have hε : 0 < α*C := by positivity
  have hu : α*(131072*(K C σ)^2*C) ≤ 1 := (le_div_iff₀ (by positivity)).mp ht
  have h₁ := mul_le_mul_of_nonneg_right hk hε.le
  have h₂ := mul_le_mul_of_nonneg_right (le_self_pow₀ hk (by decide : (2:ℕ) ≠ 0)) hε.le
  refine ⟨hε,?_,?_,?_,?_⟩ <;> linarith only [hu,h₁,h₂]

theorem inversor (hm : Newton.Datos M C (1-σ)) (hε : 0 ≤ ε)
    (hu : ∀ k, ∑ e ∈ U k, M e.1 e.2 ≤ ε) (hz : z ∈ ball (0:Fin s → ℂ) 8)
    (hs : 32*K C σ*ε ≤ 1/2) (R G : Fin s → Fin n) :
    ∀ x, ‖x‖ ≤ 2*K C σ*‖fderiv ℂ (fun y => margen M R G U (z,y)) 0 x‖ := by
  have hc := zero_lt_one.trans_le hm.capacidad
  have hg := hm.g0
  have hp := hm.pos
  have hcen (i j) : |Escala.cen M i j| ≤ C/s := by
    have hh : (s:ℝ)⁻¹ ≤ C/s := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right hm.capacidad (by positivity)
    rw [Escala.cen,abs_le]
    constructor <;> linarith only [hh,(hm.entrada i j).1,(hm.entrada i j).2,
      inv_nonneg.mpr (Nat.cast_nonneg s : (0:ℝ) ≤ s)]
  exact Hojas.bloques (Newton.J M).toContinuousLinearMap (acopla M R G z) _
    (by unfold Escala.coste; positivity : 0 ≤ 4*Escala.coste C (1-σ)) hε
    (Newton.inversor hp hm.filas hm.columnas hm.gap hg hm.g1 hm.capacidad hcen)
    (acoplaLe hm hz R G) (bloqueAxial M R G U z) (bloqueOblicuo hm hε hu hz R G) hs

def fisico (R G : Fin s → Fin n) (A : Finset (Sit s)) (M : Fin s → Fin s → ℝ) :=
  margen M R G (tramo R G A)

section Llegada

variable {π : OrdenFila n} {q : Posicion n} {I J : Fin (n-t) → Fin n}
    {D : Fin (n-t) → Fin (n-t) → ℝ} {f g : Fin (n-t) → ℝ}

theorem margenes (hσ : σ < 1) (hα : 0 < α) (ht : α ≤ umbral C σ)
    (hc : Corto π t q α) (h : numerados π t q I J)
    (he : Escala.Equilibrio (Precios.mascara π t q I J) C σ D f g) :
    let F := fisico I J (Precios.mascara π t q I J) D
    (∀ z ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ ≤ 32*K C σ*(α*C) → AnalyticAt ℂ F (z,x)) ∧
    (∀ z ∈ ball (0:Fin (n-t) → ℂ) 8, ‖F (z,0)‖ ≤ 8*(α*C)) ∧
    (∀ z ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ ≤ 2*K C σ * ‖fderiv ℂ (fun y => F (z,y)) 0 x‖) ∧
    (∀ z ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ ≤ 32*K C σ*(α*C) →
      ‖fderiv ℂ (fun y => F (z,y)) x - fderiv ℂ (fun y => F (z,y)) 0‖ ≤ 544*‖x‖) := by
  have hm := Fisico.deClase he hσ
  have hu := carga hα.le hc h he
  obtain ⟨hε,h₁,h₂,h₃,_⟩ := pequeno he.1.uno hσ hα ht
  exact ⟨fun z _ x _ => regular D I J _ (z,x),
    fun _ hz => inicio hm hε.le hu hz I J,
    fun _ hz => inversor hm hε.le hu hz h₂ I J,
    fun _ hz x hx => variacion hm hε.le h₁ hu hz I J x
      ((mul_le_mul_of_nonneg_left hx (by norm_num : (0:ℝ) ≤ 4)).trans h₃)⟩

theorem equilibrio (hσ : σ < 1) (hα : 0 < α) (ht : α ≤ umbral C σ)
    (hc : Corto π t q α) (h : numerados π t q I J)
    (he : Escala.Equilibrio (Precios.mascara π t q I J) C σ D f g) :
    let F := fisico I J (Precios.mascara π t q I J) D
    let r := 32*K C σ*(α*C)
    ∃ w : (Fin (n-t) → ℂ) → Estado n (n-t), AnalyticOnNhd ℂ w (ball 0 8) ∧
      ∀ z ∈ ball (0:Fin (n-t) → ℂ) 8, ‖w z‖ < r ∧ F (z,w z) = 0 ∧
        ∀ x, ‖x‖ ≤ r → F (z,x) = 0 → x = w z := by
  obtain ⟨ha,hb,hi,hd⟩ := margenes hσ hα ht hc h he
  obtain ⟨hε,_,_,_,hsm⟩ := pequeno he.1.uno hσ hα ht
  exact Hojas.equilibrio _ (zero_lt_one.trans_le (escala he.1.uno hσ).1) hε
    (by norm_num : (0:ℝ) ≤ 544) hsm ha hb hi hd

end Llegada

open ReinasInserta ReinasExtraccion

/-- Los márgenes y su continuación ya se han construido para la máscara.
    Q es el potencial con la normalización original de tra_caras.tex. -/
theorem datos {d J p : ℕ} {η ρ V W lam : ℝ} (a : ReinasFibras.Hoja.Escala lam)
    (π : OrdenFila n) (q : Posicion n) (hn : 0 < n)
    (hC : 1 ≤ C) (hσ : σ < 1) (hα : 0 < α) (ht : α ≤ umbral C σ)
    (hc : Corto π t q α) (hρ : ρ^2 ≤ 4/3) (hW : 0 ≤ W)
    (hw : 4 + 24*W ≤ caja (ReinasFibras.Hoja.comun a J))
    (h : ∀ (R G : Fin (n-t) → Fin n), numerados π t q R G →
      ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v →
      let c := ReinasEmpareja.Llegada.origen u v M
      let F := fisico R G (Precios.mascara π t q R G) M
      let r := 32*K C σ*(α*C)
      ∃ Q : (Fin (n-t) → ℂ) × Estado n (n-t) → ℂ,
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ < r → F (y,x) = 0 →
        AnalyticAt ℂ Q (y,x)) ∧
      (∀ (Y : Finset (Fin (n-t))) (b : ℂ), ‖b‖ = 4 → ∀ x, ‖x‖ < r →
        F (rayo Y b,x) = 0 → ‖Q (rayo Y b,x)‖ ≤ W*((n-t:ℕ):ℝ)^2) ∧
      (∀ x, ‖x‖ < r → F (bandera univ,x) = 0 → V = c + (Q (bandera univ,x)).re) ∧
      (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
        ∀ x, ‖x‖ < r → F (bandera Y,x) = 0 →
        ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
        masaActiva U w L = ReinasEmpareja.Campo.masa (Precios.mascara π t q R G)
          (Precios.original R G) Y ∧
        T L = c + (Q (bandera Y,x)).re ∧
        ReinasRamas.Llegada.Ramas a d n J p U w T L Y.card)) :
    ReinasC2Radios.Caras.Datos C σ a d J p η ρ π t q V := by
  obtain ⟨hε,_,_,_,hsm⟩ := pequeno hC hσ hα ht
  refine Hojas.datos (X:=Estado n (n-t)) a π q hn hρ hW hw
    (zero_lt_one.trans_le (escala hC hσ).1) hε (by norm_num : (0:ℝ) ≤ 544) hsm ?_
  intro R G hr M u v he
  obtain ⟨ha,hb,hi,hd⟩ := margenes hσ hα ht hc hr he
  obtain ⟨Q,hQ⟩ := h R G hr M u v he
  exact ⟨fisico R G (Precios.mascara π t q R G) M,Q,ha,hb,hi,hd,hQ⟩

/-- El calibre archivado en Newton.J sólo añade términos constantes,
    de signos opuestos en los dos ejes. -/
theorem calibre (hm : Newton.Datos M C σ) (x : Estado n s) :
    ajuste M x = (((fun _ => Newton.media x.1.1 - Newton.media x.1.2),
      (fun _ => Newton.media x.1.2 - Newton.media x.1.1)),0) := by
  have aux (w : Fin s → ℝ) (hw : ∑ i, w i = 1) (a b : Fin s → ℂ) (i : Fin s) :
      a i + (∑ j, ((w j - (s:ℝ)⁻¹:ℝ):ℂ) * b j) + Newton.media a -
      (∑ j, (w j:ℂ)*(a i + b j)) = Newton.media a - Newton.media b := by
    simp only [Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast,sub_mul,
      mul_add,sum_sub_distrib,sum_add_distrib,← sum_mul,← mul_sum,← Complex.ofReal_sum,
      hw,Complex.ofReal_one,Newton.media]
    ring
  refine Prod.ext (Prod.ext ?_ ?_) rfl
  · funext i
    exact aux (M i) (hm.filas i) x.1.1 x.1.2 i
  funext j
  change x.1.2 j + (∑ i, (Escala.cen M i j:ℂ) * x.1.1 i) + Newton.media x.1.2 -
      (∑ i, (M i j:ℂ) * (x.1.1 i + x.1.2 j)) = _
  have he := aux (fun i => M i j) (hm.columnas j) x.1.2 x.1.1 j
  simp_rw [show ∀ i, x.1.2 j + x.1.1 i = x.1.1 i + x.1.2 j from fun _ => add_comm _ _] at he
  exact he

/-- La igualdad de las dos sumas de casillas elimina el calibre.
    Así, cada cero del margen corregido equilibra las masas físicas. -/
theorem balance (hm : Newton.Datos M C σ) {x : Estado n s}
    (h : margen M R G U (z,x) = 0) :
    Newton.media x.1.1 = Newton.media x.1.2 ∧
      pesos M U z (expLinea R G x) = (((fun _ => 1),(fun _ => 1)),(fun _ => 1)) := by
  unfold margen at h
  rw [calibre hm,sub_eq_zero] at h
  let P := pesos M U z (expLinea R G x)
  have ht : (∑ i, P.1.1 i) = ∑ j, P.1.2 j := by
    let b := mezcla z (expLinea R G x)
    change (∑ i, ∑ j, (M i j:ℂ)*b (i,j)) = ∑ j, ∑ i, (M i j:ℂ)*b (i,j)
    rw [sum_comm]
  have hv := congrArg (fun u : Estado n s => (∑ i, u.1.1 i) - (∑ j, u.1.2 j)) h
  change ((∑ i, ((Newton.media x.1.1 - Newton.media x.1.2) + P.1.1 i)) -
    (∑ j, ((Newton.media x.1.2 - Newton.media x.1.1) + P.1.2 j))) =
    (∑ _ : Fin s, (1:ℂ)) - (∑ _ : Fin s, (1:ℂ)) at hv
  simp only [sum_add_distrib,ht,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sub_self] at hv
  have hs : (s:ℂ) ≠ 0 := by exact_mod_cast hm.pos.ne'
  have he : Newton.media x.1.1 = Newton.media x.1.2 := by
    apply sub_eq_zero.mp
    apply mul_left_cancel₀ (show (2:ℂ)*s ≠ 0 from mul_ne_zero (by norm_num) hs)
    linear_combination hv
  refine ⟨he,?_⟩
  rw [he,sub_self] at h
  exact (zero_add P).symm.trans h

open scoped ComplexConjugate

def refleja (x : Estado n s) : Estado n s :=
  ((fun i => conj (x.1.1 i),fun j => conj (x.1.2 j)),fun k => conj (x.2 k))

theorem reflejaLe (x : Estado n s) : ‖refleja x‖ ≤ ‖x‖ := by
  have h : ‖x‖ ≤ ‖x‖ := le_rfl
  have hp := norm_nonneg x
  rw [Prod.norm_def,max_le_iff] at h
  have hv := (pi_norm_le_iff_of_nonneg hp).mp h.2
  have hw := (Newton.caja x.1 hp).mp h.1
  change max ‖(refleja x).1‖ ‖(refleja x).2‖ ≤ _
  rw [max_le_iff,Newton.caja _ hp,pi_norm_le_iff_of_nonneg hp]
  simpa [refleja] using And.intro hw hv

theorem conjArgumento (R G : Fin s → Fin n) (x : Estado n s) (a : Tipo n s) :
    conj (lineas R G a x) = lineas R G a (refleja x) := by
  rcases a with (e|e)|k
  · change conj (x.1.1 e.1 + x.1.2 e.2) = conj (x.1.1 e.1) + conj (x.1.2 e.2)
    exact map_add _ _ _
  · change conj ((x.1.1 e.1 + x.1.2 e.2) +
      (x.2 (.inl (idD (R e.1) (G e.2))) + x.2 (.inr (idA (R e.1) (G e.2))))) = _
    simp only [map_add]
    rfl
  rfl

theorem conjLinea (R G : Fin s → Fin n) (x : Estado n s) (a : Tipo n s) :
    conj (expLinea R G x a) = expLinea R G (refleja x) a := by
  simp only [expLinea,← Complex.exp_conj,conjArgumento]

theorem reflejaCero (hm : Newton.Datos M C σ) {x : Estado n s}
    (h : margen M R G U (z,x) = 0) (hz : ∀ i, conj (z i) = z i) :
    margen M R G U (z,refleja x) = 0 := by
  obtain ⟨hμ,hP⟩ := balance hm h
  have hμ' : Newton.media (refleja x).1.1 = Newton.media (refleja x).1.2 := by
    simpa [refleja,Newton.media] using congrArg (fun c : ℂ => conj c) hμ
  unfold margen
  rw [calibre hm,hμ',sub_self]
  change (0 : Estado n s) + _ - _ = 0
  rw [zero_add,sub_eq_zero]
  refine Prod.ext (Prod.ext ?_ ?_) ?_
  · funext i
    have ht := congrArg (fun y : Estado n s => conj (y.1.1 i)) hP
    change conj (∑ j, (M i j:ℂ) * ((1-z i)*expLinea R G x (.inl (.inl (i,j))) +
      z i*expLinea R G x (.inl (.inr (i,j))))) = conj 1 at ht
    simp only [map_sum,map_mul,map_add,map_sub,map_one,Complex.conj_ofReal,hz,conjLinea] at ht
    exact ht
  · funext j
    have ht := congrArg (fun y : Estado n s => conj (y.1.2 j)) hP
    change conj (∑ i, (M i j:ℂ) * ((1-z i)*expLinea R G x (.inl (.inl (i,j))) +
      z i*expLinea R G x (.inl (.inr (i,j))))) = conj 1 at ht
    simp only [map_sum,map_mul,map_add,map_sub,map_one,Complex.conj_ofReal,hz,conjLinea] at ht
    exact ht
  funext k
  have ht := congrArg (fun y : Estado n s => conj (y.2 k)) hP
  change conj (expLinea R G x (.inr k) + ∑ e ∈ U k, (M e.1 e.2:ℂ) *
    (z e.1*expLinea R G x (.inl (.inr e)))) = conj 1 at ht
  simp only [map_sum,map_mul,map_add,map_one,Complex.conj_ofReal,hz,conjLinea] at ht
  exact ht

/-- Sobre el segmento real la rama de la máscara usa factores positivos.
    La unicidad es la del mismo equilibrio conjunto, en el mismo radio. -/
theorem segmento {π : OrdenFila n} {q : Posicion n} {I J : Fin (n-t) → Fin n}
    {D : Fin (n-t) → Fin (n-t) → ℝ} {f g : Fin (n-t) → ℝ}
    (hσ : σ < 1) (hα : 0 < α) (ht : α ≤ umbral C σ)
    (hc : Corto π t q α) (h : numerados π t q I J)
    (he : Escala.Equilibrio (Precios.mascara π t q I J) C σ D f g)
    (Y : Finset (Fin (n-t))) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    {x : Estado n (n-t)} (hx : ‖x‖ ≤ 32*K C σ*(α*C))
    (hz : fisico I J (Precios.mascara π t q I J) D (rayo Y b,x) = 0) :
    refleja x = x ∧ ∀ a, expLinea I J x a = (Real.exp (lineas I J a x).re : ℂ) := by
  obtain ⟨w,_,hw⟩ := equilibrio hσ hα ht hc h he
  have hr : rayo Y b ∈ ball (0:Fin (n-t) → ℂ) 8 := by
    have hv := (rayo Y).le_of_opNorm_le (normaRayo Y) (b:ℂ)
    rw [one_mul,Complex.norm_real,Real.norm_of_nonneg hb.1] at hv
    exact mem_ball_zero_iff.mpr ((hv.trans hb.2).trans_lt (by norm_num))
  have hcj (i) : conj (rayo Y b i) = rayo Y b i := by
    by_cases hi : i ∈ Y <;> simp [rayo,bandera,hi]
  have hbar := reflejaCero (R:=I) (G:=J) (U:=tramo I J (Precios.mascara π t q I J))
    (x:=x) (z:=rayo Y b) (Fisico.deClase he hσ) hz hcj
  have hu := (hw _ hr).2.2
  have hreal := (hu _ ((reflejaLe x).trans hx) hbar).trans (hu _ hx hz).symm
  refine ⟨hreal,fun a => ?_⟩
  have harg := conjArgumento I J x a
  rw [hreal] at harg
  have h0 : ((lineas I J a x).re : ℂ) = lineas I J a x :=
    Complex.conj_eq_iff_re.mp harg
  simp only [expLinea,Complex.ofReal_exp,h0]

theorem positivas {x : Estado n s} (hx : refleja x = x) (R G : Fin s → Fin n)
    (a : Tipo n s) : 0 < (expLinea R G x a).re := by
  have harg := conjArgumento R G x a
  rw [hx] at harg
  rw [expLinea,Complex.exp_re,Complex.conj_eq_iff_im.mp harg,Real.cos_zero,mul_one]
  exact Real.exp_pos _

theorem soporte (he : Escala.Equilibrio A C σ M u v) (e : Sit s) :
    0 < M e.1 e.2 ↔ e ∈ A := by
  have hu := prod_ne_zero_iff.mp (left_ne_zero_of_mul he.2.2.2.2.ne')
  have hv := prod_ne_zero_iff.mp (right_ne_zero_of_mul he.2.2.2.2.ne')
  have hh := he.2.2.2.1 e.1 e.2
  rw [Prod.mk.eta] at hh
  constructor
  · intro hp
    by_contra hn
    rw [if_neg hn] at hh
    exact (mul_ne_zero (mul_ne_zero (hu _ (mem_univ _)) (hv _ (mem_univ _))) hp.ne') hh.symm
  intro ha
  refine lt_of_le_of_ne (he.1.entrada _ _).1 ?_
  intro h0
  rw [if_pos ha,← h0,mul_zero] at hh
  exact one_ne_zero hh

/-- La separación real sobre el rayo conserva el soporte de la máscara.
    En b = 1 se anula la torre exactamente en las filas activas del soporte. -/
theorem pesosReales (he : Escala.Equilibrio A C σ M u v)
    (R G : Fin s → Fin n) (Y : Finset (Fin s)) {b : ℝ} (hb : b ∈ Set.Icc (0:ℝ) 1)
    {x : Estado n s} (hx : refleja x = x) (e : Sit s) :
    let y := if e.1 ∈ Y then b else 0
    let P := expLinea R G x
    let t := M e.1 e.2 * (1-y) * (P (.inl (.inl e))).re
    let r := M e.1 e.2 * y * (P (.inl (.inr e))).re
    (M e.1 e.2:ℂ) * mezcla (rayo Y b) P e = (t:ℂ) + (r:ℂ) ∧
    (M e.1 e.2:ℂ) * reinas (rayo Y b) P e = (r:ℂ) ∧
    0 ≤ t ∧ 0 ≤ r ∧ (0 < t ↔ e ∈ A ∧ y < 1) ∧ (0 < r ↔ e ∈ A ∧ 0 < y) := by
  let y := if e.1 ∈ Y then b else 0
  let P := expLinea R G x
  have hy : y ∈ Set.Icc (0:ℝ) 1 := by
    unfold y
    split
    · exact hb
    · exact ⟨le_rfl,zero_le_one⟩
  have hz : rayo Y b e.1 = (y:ℂ) := by
    by_cases h : e.1 ∈ Y <;> simp [rayo,bandera,y,h]
  have hP (a) : ((P a).re:ℂ) = P a :=
    Complex.conj_eq_iff_re.mp ((conjLinea R G x a).trans (by rw [hx]))
  have hM := (he.1.entrada e.1 e.2).1
  have aux (a : Tipo n s) (c : ℝ) (hc : 0 ≤ c) :
      0 ≤ M e.1 e.2*c*(P a).re ∧
        (0 < M e.1 e.2*c*(P a).re ↔ e ∈ A ∧ 0 < c) := by
    have hp : 0 < (P a).re := positivas hx R G a
    refine ⟨by positivity,?_⟩
    rw [← soporte he]
    constructor
    · intro ht
      constructor
      · exact lt_of_le_of_ne hM fun h0 => by rw [← h0,zero_mul,zero_mul] at ht; exact lt_irrefl _ ht
      exact lt_of_le_of_ne hc fun h0 => by rw [← h0,mul_zero,zero_mul] at ht; exact lt_irrefl _ ht
    rintro ⟨h₁,h₂⟩
    positivity
  have ht := aux (.inl (.inl e)) (1-y) (sub_nonneg.mpr hy.2)
  have hr := aux (.inl (.inr e)) y hy.1
  refine ⟨?_,?_,ht.1,hr.1,ht.2.trans (and_congr_right fun _ => sub_pos),hr.2⟩
  · change (M e.1 e.2:ℂ) * ((1-rayo Y b e.1)*P (.inl (.inl e)) +
      rayo Y b e.1*P (.inl (.inr e))) =
      ((M e.1 e.2*(1-y)*(P (.inl (.inl e))).re:ℝ):ℂ) +
      ((M e.1 e.2*y*(P (.inl (.inr e))).re:ℝ):ℂ)
    simp only [Complex.ofReal_mul,Complex.ofReal_sub,Complex.ofReal_one,hP,hz]
    ring
  change (M e.1 e.2:ℂ) * (rayo Y b e.1*P (.inl (.inr e))) =
    ((M e.1 e.2*y*(P (.inl (.inr e))).re:ℝ):ℂ)
  simp only [Complex.ofReal_mul,hP,hz,mul_assoc]

/-- En toda la bola usada para equilibrar, también en la solución,
    queda la cota 4 K del inverso final del artículo. -/
theorem inversoFinal {π : OrdenFila n} {q : Posicion n} {I J : Fin (n-t) → Fin n}
    {D : Fin (n-t) → Fin (n-t) → ℝ} {f g : Fin (n-t) → ℝ}
    (hσ : σ < 1) (hα : 0 < α) (ht : α ≤ umbral C σ)
    (hc : Corto π t q α) (h : numerados π t q I J)
    (he : Escala.Equilibrio (Precios.mascara π t q I J) C σ D f g)
    {y : Fin (n-t) → ℂ} (hy : y ∈ ball 0 8)
    {x : Estado n (n-t)} (hx : ‖x‖ ≤ 32*K C σ*(α*C)) :
    let F := fisico I J (Precios.mascara π t q I J) D
    ∀ v, ‖v‖ ≤ 4*K C σ * ‖fderiv ℂ (fun w => F (y,w)) x v‖ := by
  obtain ⟨_,_,hi,hd⟩ := margenes hσ hα ht hc h he
  obtain ⟨_,_,_,_,hsm⟩ := pequeno he.1.uno hσ hα ht
  exact Hojas.desplazado (zero_lt_one.trans_le (escala he.1.uno hσ).1) hsm
    (hi y hy) ((hd y hy x hx).trans (mul_le_mul_of_nonneg_left hx (by norm_num)))

end
end ReinasC2Cierre.Mascaras
