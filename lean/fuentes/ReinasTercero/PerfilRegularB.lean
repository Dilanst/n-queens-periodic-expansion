import ReinasTercero.PerfilRegularA
import ReinasMalla.Gana

/-! # Las cuatro integrales y los cuatro factores tienen dos diferencias a cada lado de su muro. Demostrado.

`pr_tres` pasa el lema de las dos diferencias a factores que sólo son lipschitzianos en su intervalo, con los
dos extremos afines. `pr_integral` lo lee en las cuatro familias: en filas y columnas, en toda la hoja; en
restas y sumas, a cada lado de la línea central, que es donde los extremos cambian de recta. `pr_factor` es el
paso a los factores del perfil, que son inversos de esas integrales. -/
namespace ReinasTercero
open Set ReinasTaylor ReinasGanancia ReinasOperador ReinasMalla MeasureTheory
noncomputable section

variable {B : ℝ}

/-- Tres factores en sus intervalos y dos extremos afines. -/
theorem pr_tres {f g h : ℝ → ℝ} {a₁ b₁ a₂ b₂ a₃ b₃ : ℝ} (o₁ : a₁ ≤ b₁) (o₂ : a₂ ≤ b₂) (o₃ : a₃ ≤ b₃)
    (hf : Cero a₁ b₁ B f) (hg : Cero a₂ b₂ B g) (hh : Cero a₃ b₃ B h) {A₁ A₂ A₃ : Peso}
    (h₁ : pr_Rumbo A₁) (h₂ : pr_Rumbo A₂) (h₃ : pr_Rumbo A₃) {a b u₀ m v₀ m' : ℝ} (hm : |m| ≤ 1)
    (hm' : |m'| ≤ 1) (hu : ∀ x ∈ Icc a b, 0 ≤ u₀+m*x ∧ u₀+m*x ≤ v₀+m'*x ∧ v₀+m'*x ≤ 1)
    (hd : ∀ x ∈ Icc a b, ∀ y ∈ Icc (u₀+m*x) (v₀+m'*x),
      A₁ x y ∈ Icc a₁ b₁ ∧ A₂ x y ∈ Icc a₂ b₂ ∧ A₃ x y ∈ Icc a₃ b₃) :
    pr_Dos a b (72*B^3) fun x => ∫ y in (u₀+m*x)..(v₀+m'*x), f (A₁ x y) * g (A₂ x y) * h (A₃ x y) := by
  obtain ⟨F,hF,eF⟩ := extension o₁ hf
  obtain ⟨G,hG,eG⟩ := extension o₂ hg
  obtain ⟨H,hH,eH⟩ := extension o₃ hh
  have hB : 0 ≤ B^3 := pow_nonneg hF.1 3
  let J (w₀ m x : ℝ) : ℝ := ∫ y in (0:ℝ)..(w₀+m*x), F (A₁ x y) * G (A₂ x y) * H (A₃ x y)
  have key {w₀ m x : ℝ} (hm : |m| ≤ 1) (hx : |w₀+m*x| ≤ 1) := pr_extremo hF hG hH h₁ h₂ h₃ (J := J w₀ m)
    (w := fun x => w₀+m*x) hm (fun x s => by ring) (fun _ => rfl) hx
  have cont (x : ℝ) : Continuous fun y => F (A₁ x y) * G (A₂ x y) * H (A₃ x y) := by
    have c1 := (h₁.buena hF 0).continua x
    have c2 := (h₂.buena hG 0).continua x
    have c3 := (h₃.buena hH 0).continua x
    simp only [add_zero] at c1 c2 c3
    exact (c1.mul c2).mul c3
  have ku (x : ℝ) (hx : x ∈ Icc a b) : |u₀+m*x| ≤ 1 := by
    obtain ⟨p,q,r⟩ := hu x hx
    rw [abs_of_nonneg p]; exact q.trans r
  have kv (x : ℝ) (hx : x ∈ Icc a b) : |v₀+m'*x| ≤ 1 := by
    obtain ⟨p,q,r⟩ := hu x hx
    rw [abs_of_nonneg (p.trans q)]; exact r
  have h0 : pr_Dos a b (72*B^3) fun x => J v₀ m' x - J u₀ m x := by
    refine ⟨by positivity,fun x hx => ?_,fun x hx y hy => ?_,fun x s t hx _ _ _ => ?_⟩
    · have k1 := (key hm' (kv x hx)).1
      have k2 := (key hm (ku x hx)).1
      exact (abs_sub _ _).trans ((add_le_add k1 k2).trans (by linarith))
    · have k1 := (key hm' (kv x hx)).2.1 (y-x)
      have k2 := (key hm (ku x hx)).2.1 (y-x)
      rw [add_sub_cancel] at k1 k2
      rw [Real.norm_eq_abs,show J v₀ m' y - J u₀ m y - (J v₀ m' x - J u₀ m x) =
        (J v₀ m' y - J v₀ m' x) - (J u₀ m y - J u₀ m x) by ring]
      have : 0 ≤ B^3*|y-x| := by positivity
      exact (abs_sub _ _).trans ((add_le_add k1 k2).trans (by linarith))
    · have k1 := (key hm' (kv x hx)).2.2 s t
      have k2 := (key hm (ku x hx)).2.2 s t
      rw [Real.norm_eq_abs,show ∀ p q r e p' q' r' e' : ℝ, p-p'-(q-q')-(r-r'-(e-e')) =
        (p-q-(r-e))-(p'-q'-(r'-e')) by intros; ring]
      exact (abs_sub _ _).trans ((add_le_add k1 k2).trans (le_of_eq (by ring)))
  refine h0.igual fun x hx => ?_
  dsimp only [J]
  rw [intervalIntegral.integral_interval_sub_left ((cont x).intervalIntegrable _ _)
    ((cont x).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le (hu x hx).2.1] at hy
  obtain ⟨p,q,r⟩ := hd x hx y hy
  rw [eF _ p,eG _ q,eH _ r]

/-- Los argumentos afines de los factores. -/
theorem pr_rumbo {A : Peso} (p q κ : ℝ) (hp : |p| ≤ 1) (hq : |q| ≤ 2) (hκ : |κ| ≤ 1) (h0 : p+q*κ = 0)
    (hA : ∀ x y, A x y = p*x+q*y) : pr_Rumbo A := by
  refine ⟨fun x y s t => ?_,κ,hκ,fun x y t => ?_⟩
  · rw [hA,hA,show p*(x+s)+q*(y+t)-(p*x+q*y) = p*s+q*t by ring]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_of_le_one_left (abs_nonneg _) hp
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right hq (abs_nonneg _)
  · rw [hA,hA]; linear_combination t*h0

/-! ## Las cuatro integrales -/

/-- Tramos de una hoja a los dos lados de su línea central. En las filas y las columnas no hay muro. -/
def pr_Trozo (i : Fin 6) (a b : ℝ) : Prop :=
  if i.val < 2 then a = 0 ∧ b = 1 else
  if i.val < 4 then (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) else (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)

/-- Los cuatro factores, lipschitzianos con la misma constante. -/
structure pr_Ceros (B : ℝ) (Q : Perfil) : Prop where
  r : Cero 0 1 B Q.fila
  c : Cero 0 1 B Q.columna
  d : Cero (-1) 1 B Q.resta
  s : Cero 0 2 B Q.suma

variable {Q : Perfil}

theorem pr_enFila (h : pr_Ceros B Q) : pr_Dos 0 1 (72*B^3) (ga_intFila Q) := by
  refine (pr_tres (u₀ := 0) (m := 0) (v₀ := 1) (m' := 0) zero_le_one (by norm_num) (by norm_num) h.c h.d h.s
    (A₁ := fun _ y => y) (A₂ := fun x y => x-y) (A₃ := fun x y => x+y)
    (pr_rumbo 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (pr_rumbo 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (pr_rumbo 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (by norm_num) (by norm_num) (fun x hx => by norm_num) fun x hx y hy => ?_).igual fun x _ => by
      simp only [ga_intFila,zero_mul,add_zero]
  simp only [mem_Icc,zero_mul,add_zero] at hx hy ⊢
  refine ⟨hy,⟨?_,?_⟩,?_,?_⟩ <;> linarith [hx.1,hx.2,hy.1,hy.2]

theorem pr_enColumna (h : pr_Ceros B Q) : pr_Dos 0 1 (72*B^3) (ga_intColumna Q) := by
  refine (pr_tres (u₀ := 0) (m := 0) (v₀ := 1) (m' := 0) zero_le_one (by norm_num) (by norm_num) h.r h.d h.s
    (A₁ := fun _ y => y) (A₂ := fun x y => y-x) (A₃ := fun x y => y+x)
    (pr_rumbo 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (pr_rumbo (-1) 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (pr_rumbo 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (by norm_num) (by norm_num) (fun x hx => by norm_num) fun x hx y hy => ?_).igual fun x _ => by
      simp only [ga_intColumna,zero_mul,add_zero]
  simp only [mem_Icc,zero_mul,add_zero] at hx hy ⊢
  refine ⟨hy,⟨?_,?_⟩,?_,?_⟩ <;> linarith [hx.1,hx.2,hy.1,hy.2]

/-- La resta, con extremos afines dados. -/
theorem pr_enResta (h : pr_Ceros B Q) {a b u₀ m v₀ m' : ℝ} (hm : |m| ≤ 1) (hm' : |m'| ≤ 1)
    (e : ∀ d ∈ Icc a b, max 0 (-d) = u₀+m*d ∧ min 1 (1-d) = v₀+m'*d) (h1 : -1 ≤ a) (h2 : b ≤ 1) :
    pr_Dos a b (72*B^3) (ga_intResta Q) := by
  refine (pr_tres (u₀ := u₀) (m := m) (v₀ := v₀) (m' := m') zero_le_one zero_le_one (by norm_num) h.r h.c h.s
    (A₁ := fun x y => x+y) (A₂ := fun _ y => y) (A₃ := fun x y => x+2*y)
    (pr_rumbo 1 1 (-1) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (pr_rumbo 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (pr_rumbo 1 2 (-1/2) (by norm_num) (by norm_num) (by rw [abs_le]; norm_num) (by norm_num)
      (by intros; ring)) hm hm' (fun x hx => ?_) fun x hx y hy => ?_).igual fun x hx => by
      simp only [ga_intResta]; rw [(e x hx).1,(e x hx).2]
  · rw [← (e x hx).1,← (e x hx).2]
    refine ⟨le_max_left _ _,?_,min_le_left _ _⟩
    apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
  · rw [← (e x hx).1,← (e x hx).2] at hy
    simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]

/-- La suma, con extremos afines dados. -/
theorem pr_enSuma (h : pr_Ceros B Q) {a b u₀ m v₀ m' : ℝ} (hm : |m| ≤ 1) (hm' : |m'| ≤ 1)
    (e : ∀ q ∈ Icc a b, max 0 (q-1) = u₀+m*q ∧ min 1 q = v₀+m'*q) (h1 : 0 ≤ a) (h2 : b ≤ 2) :
    pr_Dos a b (72*B^3) (ga_intSuma Q) := by
  refine (pr_tres (u₀ := u₀) (m := m) (v₀ := v₀) (m' := m') zero_le_one zero_le_one (by norm_num) h.r h.c h.d
    (A₁ := fun x y => x-y) (A₂ := fun _ y => y) (A₃ := fun x y => x-2*y)
    (pr_rumbo 1 (-1) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (pr_rumbo 0 1 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by intros; ring))
    (pr_rumbo 1 (-2) (1/2) (by norm_num) (by norm_num) (by rw [abs_le]; norm_num) (by norm_num)
      (by intros; ring)) hm hm' (fun x hx => ?_) fun x hx y hy => ?_).igual fun x hx => by
      simp only [ga_intSuma]; rw [(e x hx).1,(e x hx).2]
  · rw [← (e x hx).1,← (e x hx).2]
    refine ⟨le_max_left _ _,?_,min_le_left _ _⟩
    apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]
  · rw [← (e x hx).1,← (e x hx).2] at hy
    simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,?_,?_⟩ <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]

theorem pr_casosHoja (i : Fin 6) : i = 0 ∨ i = 1 ∨ (i = 2 ∨ i = 3) ∨ i = 4 ∨ i = 5 := by omega

/-- Las cuatro integrales de un perfil cualquiera con factores lipschitzianos, a cada lado del muro. -/
theorem pr_integral (h : pr_Ceros B Q) {i : Fin 6} {a b : ℝ} (ht : pr_Trozo i a b) :
    pr_Dos a b (72*B^3) (ga_int i Q) := by
  have resta (k : (a = -1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) : pr_Dos a b (72*B^3) (ga_intResta Q) := by
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine pr_enResta h (u₀ := 0) (m := -1) (v₀ := 1) (m' := 0) (by norm_num) (by norm_num) (fun d hd => ?_)
        le_rfl (by norm_num)
      rw [max_eq_right (by linarith [hd.2]),min_eq_left (by linarith [hd.2])]; constructor <;> ring
    · refine pr_enResta h (u₀ := 0) (m := 0) (v₀ := 1) (m' := -1) (by norm_num) (by norm_num) (fun d hd => ?_)
        (by norm_num) le_rfl
      rw [max_eq_left (by linarith [hd.1]),min_eq_right (by linarith [hd.1])]; constructor <;> ring
  have suma (k : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2)) : pr_Dos a b (72*B^3) (ga_intSuma Q) := by
    rcases k with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · refine pr_enSuma h (u₀ := 0) (m := 0) (v₀ := 0) (m' := 1) (by norm_num) (by norm_num) (fun d hd => ?_)
        le_rfl (by norm_num)
      rw [max_eq_left (by linarith [hd.2]),min_eq_right hd.2]; constructor <;> ring
    · refine pr_enSuma h (u₀ := -1) (m := 1) (v₀ := 1) (m' := 0) (by norm_num) (by norm_num) (fun d hd => ?_)
        (by norm_num) le_rfl
      rw [max_eq_right (by linarith [hd.1]),min_eq_left hd.1]; constructor <;> ring
  rcases pr_casosHoja i with rfl | rfl | (rfl | rfl) | rfl | rfl
  · obtain ⟨rfl,rfl⟩ := ht; exact pr_enFila h
  · obtain ⟨rfl,rfl⟩ := ht; exact pr_enColumna h
  · exact resta ht
  · exact resta ht
  · exact suma ht
  · exact suma ht

/-! ## Los factores del perfil -/

/-- La integral orientada de la biblioteca es la de intervalo. -/
theorem pr_area {l r z : ℝ} {f : ℝ → ℝ} (hlr : l ≤ r) (hf : ContinuousOn f (Icc l r)) (h : Area l r f z) :
    z = ∫ y in l..r, f y := by
  obtain ⟨G,hG,e⟩ := ga_tramo (a := 0) (b := 0) (u := fun _ => l) (v := fun _ => r) (F := fun _ => f)
    (fun _ _ => hlr) fun _ _ => hf
  have h0 : (0:ℝ) ∈ Icc (0:ℝ) 0 := ⟨le_rfl,le_rfl⟩
  rw [← e 0 h0]
  exact unicaArea h (primitivaArea (hG 0 h0) (left_mem_Icc.mpr hlr) (right_mem_Icc.mpr hlr))

theorem pr_ceroCont {a b : ℝ} {f : ℝ → ℝ} (h : Cero a b B f) : ContinuousOn f (Icc a b) :=
  ga_contReg (p := 0) ⟨B,h⟩

theorem pr_ceros {P : Perfil} (hp : Fisico P) : ∃ B, pr_Ceros B P := by
  obtain ⟨R,hR⟩ := hp.r
  obtain ⟨C,hC⟩ := hp.c
  obtain ⟨D,hD⟩ := hp.d
  obtain ⟨A,hA⟩ := hp.s
  have r0 := hR.1
  have c0 := hC.1
  have d0 := hD.1
  have a0 := hA.1
  exact ⟨R+C+D+A,aumenta (p := 0) hR (by linarith),aumenta (p := 0) hC (by linarith),
    aumenta (p := 0) hD (by linarith),aumenta (p := 0) hA (by linarith)⟩

/-- La vacante que se suma en las oblicuas. -/
def pr_vac (i : Fin 6) : ℝ := if i.val < 2 then 0 else 1

/-- Cada factor es el inverso de su integral, más la vacante. -/
theorem pr_ecuacion {P : Perfil} (hp : Fisico P) (h : pr_Ceros B P) (i : Fin 6) {x : ℝ}
    (hx : x ∈ Icc (iniZ i:ℝ) (finZ i)) :
    0 < ga_int i P x + pr_vac i ∧ ga_factor P i x = (ga_int i P x + pr_vac i)⁻¹ := by
  have cr := pr_ceroCont h.r
  have cc := pr_ceroCont h.c
  have cd := pr_ceroCont h.d
  have cs := pr_ceroCont h.s
  have resta (hx : x ∈ Icc (-1:ℝ) 1) : 0 < ga_intResta P x + 1 ∧ P.resta x = (ga_intResta P x + 1)⁻¹ := by
    obtain ⟨I,a,b,c⟩ := hp.resta x (by push_cast; exact hx)
    have := pr_area (by apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]) (by
      refine ((cr.comp (by fun_prop) ?_).mul (cc.mono ?_)).mul (cs.comp (by fun_prop) ?_)
      all_goals
        intro y hy
        simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
        constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]) a
    rw [this] at b c
    exact ⟨b,c⟩
  have suma (hx : x ∈ Icc (0:ℝ) 2) : 0 < ga_intSuma P x + 1 ∧ P.suma x = (ga_intSuma P x + 1)⁻¹ := by
    obtain ⟨I,a,b,c⟩ := hp.suma x (by push_cast; exact hx)
    have := pr_area (by apply max_le <;> apply le_min <;> linarith [hx.1,hx.2]) (by
      refine ((cr.comp (by fun_prop) ?_).mul (cc.mono ?_)).mul (cd.comp (by fun_prop) ?_)
      all_goals
        intro y hy
        simp only [mem_Icc,max_le_iff,le_min_iff] at hy ⊢
        constructor <;> linarith [hy.1.1,hy.1.2,hy.2.1,hy.2.2]) a
    rw [this] at b c
    exact ⟨b,c⟩
  rcases pr_casosHoja i with rfl | rfl | (rfl | rfl) | rfl | rfl
  · have hx' : x ∈ Icc (0:ℝ) 1 := by simpa [iniZ,finZ] using hx
    obtain ⟨I,a,b,c⟩ := hp.fila x (by push_cast; exact hx')
    have := pr_area zero_le_one (by
      refine (cc.mul (cd.comp (by fun_prop) ?_)).mul (cs.comp (by fun_prop) ?_)
      all_goals
        intro y hy
        constructor <;> dsimp only <;> linarith [hx'.1,hx'.2,hy.1,hy.2]) a
    rw [this] at b c
    exact ⟨b,c⟩
  · have hx' : x ∈ Icc (0:ℝ) 1 := by simpa [iniZ,finZ] using hx
    obtain ⟨I,a,b,c⟩ := hp.columna x (by push_cast; exact hx')
    have := pr_area zero_le_one (by
      refine (cr.mul (cd.comp (by fun_prop) ?_)).mul (cs.comp (by fun_prop) ?_)
      all_goals
        intro y hy
        constructor <;> dsimp only <;> linarith [hx'.1,hx'.2,hy.1,hy.2]) a
    rw [this] at b c
    exact ⟨b,c⟩
  · exact resta (by simpa [iniZ,finZ] using hx)
  · exact resta (by simpa [iniZ,finZ] using hx)
  · exact suma (by simpa [iniZ,finZ] using hx)
  · exact suma (by simpa [iniZ,finZ] using hx)

theorem pr_trozoDentro {i : Fin 6} {a b : ℝ} (h : pr_Trozo i a b) : (iniZ i:ℝ) ≤ a ∧ b ≤ finZ i := by
  obtain ⟨⟨a0,a1,a2,a3,a4,a5⟩,b0,b1,b2,b3,b4,b5⟩ := tablaHojas
  rcases pr_casosHoja i with rfl | rfl | (rfl | rfl) | rfl | rfl
  · obtain ⟨rfl,rfl⟩ := h; rw [a0,b0]; norm_num
  · obtain ⟨rfl,rfl⟩ := h; rw [a1,b1]; norm_num
  · rw [a2,b2]; rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  · rw [a3,b3]; rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  · rw [a4,b4]; rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num
  · rw [a5,b5]; rcases h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> norm_num

/-- El factor de cada hoja está acotado en la hoja. -/
theorem pr_cotaFactor {P : Perfil} (h : pr_Ceros B P) (i : Fin 6) :
    Cero (iniZ i:ℝ) (finZ i) B (ga_factor P i) := by
  rcases pr_casosHoja i with rfl | rfl | (rfl | rfl) | rfl | rfl
  · simpa [iniZ,finZ] using h.r
  · simpa [iniZ,finZ] using h.c
  · simpa [iniZ,finZ] using h.d
  · simpa [iniZ,finZ] using h.d
  · simpa [iniZ,finZ] using h.s
  · simpa [iniZ,finZ] using h.s

/-- Dos diferencias de los cuatro factores del perfil, a cada lado del muro. -/
theorem pr_factor {P : Perfil} (hp : Fisico P) (h : pr_Ceros B P) :
    ∃ C, ∀ (i : Fin 6) (a b : ℝ), pr_Trozo i a b → pr_Dos a b C (ga_factor P i) := by
  have hB := h.r.1
  refine ⟨B + B^2*(72*B^3+1) + 2*(B^3*(72*B^3+1)^2),fun i a b ht => ?_⟩
  obtain ⟨h1,h2⟩ := pr_trozoDentro ht
  have hv : |pr_vac i| ≤ 1 := by unfold pr_vac; split_ifs <;> norm_num
  refine (((pr_integral h ht).mas (pr_Dos.cte hv)).inverso hB fun x hx => ?_).igual fun x hx =>
    (pr_ecuacion hp h i ⟨h1.trans hx.1,hx.2.trans h2⟩).2
  obtain ⟨k1,k2⟩ := pr_ecuacion hp h i ⟨h1.trans hx.1,hx.2.trans h2⟩
  refine ⟨k1,?_⟩
  rw [← k2]
  exact (le_abs_self _).trans ((pr_cotaFactor h i).2.1 x ⟨h1.trans hx.1,hx.2.trans h2⟩)

end
end ReinasTercero
