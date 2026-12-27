import ReinasTercero.PerfilRegularB
import ReinasMalla.Potencias

/-! # Las columnas de las potencias del operador tienen dos diferencias en norma. Demostrado.

Contra un vector unitario u, la columna de K^(S+1) es la imagen por K de K^(S+1) u, que está representado por
una función lipschitziana en cada hoja, con constante uniforme en u. Esa imagen es una suma de integrales como
las de `pr_integral`, con un factor multiplicado por la función. La constante no depende de u, así que la cota
vale en norma. -/
namespace ReinasTercero
open Set ReinasTaylor ReinasGanancia ReinasOperador ReinasL2 ReinasMalla MeasureTheory
noncomputable section
open scoped Classical

variable {P : Perfil} {B C T : ℝ}

/-! ## 1. La imagen de una función lipschitziana en cada hoja -/

/-- Constante de los factores del perfil cambiado. -/
def pr_cteCambio (B T : ℝ) : ℝ := 2^(0+1)*B*T + B

theorem pr_cambia (h : pr_Ceros B P) {φ : ℝ → ℝ} (j : Fin 6) (hφ : Cero (iniZ j:ℝ) (finZ j) T φ) :
    pr_Ceros (pr_cteCambio B T) (ga_cambia P j φ) := by
  have hB := h.r.1
  have hT := hφ.1
  have h1 : B ≤ pr_cteCambio B T := le_add_of_nonneg_left (by positivity)
  have h2 : 2^(0+1)*B*T ≤ pr_cteCambio B T := le_add_of_nonneg_right hB
  have r1 := aumenta (p := 0) h.r h1
  have c1 := aumenta (p := 0) h.c h1
  have d1 := aumenta (p := 0) h.d h1
  have s1 := aumenta (p := 0) h.s h1
  have por {a b : ℝ} {g : ℝ → ℝ} (hg : Cero a b B g) (hφ : Cero a b T φ) :
      Cero a b (pr_cteCambio B T) fun z => g z * φ z :=
    aumenta (p := 0) (productoSuave (p := 0) hg hφ) h2
  obtain ⟨⟨a0,a1,a2,a3,a4,a5⟩,b0,b1,b2,b3,b4,b5⟩ := tablaHojas
  rcases pr_casosHoja j with rfl | rfl | (rfl | rfl) | rfl | rfl
  · rw [a0,b0] at hφ; push_cast at hφ; exact ⟨por h.r hφ,c1,d1,s1⟩
  · rw [a1,b1] at hφ; push_cast at hφ; exact ⟨r1,por h.c hφ,d1,s1⟩
  · rw [a2,b2] at hφ; push_cast at hφ; exact ⟨r1,c1,por h.d hφ,s1⟩
  · rw [a3,b3] at hφ; push_cast at hφ; exact ⟨r1,c1,por h.d hφ,s1⟩
  · rw [a4,b4] at hφ; push_cast at hφ; exact ⟨r1,c1,d1,por h.s hφ⟩
  · rw [a5,b5] at hφ; push_cast at hφ; exact ⟨r1,c1,d1,por h.s hφ⟩

theorem pr_det (i j : Fin 6) : |(if enlace i j then |detL i j| else 0)| ≤ 2 := by
  have : |detL i j| ≤ 2 := by
    unfold detL ax ay
    split_ifs <;> norm_num
  split_ifs
  · rwa [abs_abs]
  · norm_num

theorem pr_anchos (j : Fin 6) : 0 < anchoHoja j ∧ anchoHoja j ≤ 2 ∧ |1/anchoHoja j| ≤ 1 := by
  unfold anchoHoja; split_ifs <;> norm_num [abs_le]

/-- Constante de la imagen. -/
def pr_cteImagen (B C T : ℝ) : ℝ := ∑ _j : Fin 6, 1*(2*(4*(C*(72*(pr_cteCambio B T)^3))) + T)

/-- Dos diferencias de la imagen de un vector representado por una función lipschitziana en cada hoja. -/
theorem pr_imagen (hp : Fisico P) (h : pr_Ceros B P)
    (hC : ∀ (i : Fin 6) (a b : ℝ), pr_Trozo i a b → pr_Dos a b C (ga_factor P i)) {f : Linea → ℝ}
    {v : Espacio} (hf : Representa f v) (hT : ∀ j, Cero (iniZ j:ℝ) (finZ j) T fun z => f (j,z)) {i : Fin 6}
    {a b : ℝ} (ht : pr_Trozo i a b) : pr_Dos a b (pr_cteImagen B C T) fun s => imagen P v (i,s) := by
  have hc : ∀ j, ContinuousOn (fun z => f (j,z)) (Icc (origenHoja j) (finHoja j)) := fun j => by
    rw [← (ga_extremos j).1,← (ga_extremos j).2]; exact pr_ceroCont (hT j)
  obtain ⟨h1,h2⟩ := pr_trozoDentro ht
  -- La parte axial es una constante.
  have cte (j : Fin 6) : |proy i j * ∫ z in origenHoja j..finHoja j, f (j,z)| ≤ T := by
    have k1 : |proy i j| ≤ 1/2 := (pendientes (i,0) j).2.2
    have k2 : |∫ z in origenHoja j..finHoja j, f (j,z)| ≤ T*2 := by
      have : ∀ z ∈ Set.uIoc (origenHoja j) (finHoja j), ‖f (j,z)‖ ≤ T := fun z hz => by
        rw [uIoc_of_le (ga_origenLe j)] at hz
        refine (hT j).2.1 z ?_
        rw [(ga_extremos j).1,(ga_extremos j).2]; exact ⟨hz.1.le,hz.2⟩
      refine (intervalIntegral.norm_integral_le_of_norm_le_const (f := fun z => f (j,z)) this).trans ?_
      refine mul_le_mul_of_nonneg_left ?_ (hT j).1
      rw [finHoja,add_sub_cancel_left,abs_of_pos (pr_anchos j).1]
      exact (pr_anchos j).2.1
    exact (pr_por k1 k2).trans (le_of_eq (by ring))
  refine (pr_Dos.total Finset.univ (F := fun j s => (1/anchoHoja j) *
    ((if enlace i j then |detL i j| else 0) * (ga_factor P i s * ga_int i (ga_cambia P j fun z => f (j,z)) s) +
      proy i j * ∫ z in origenHoja j..finHoja j, f (j,z))) fun j _ =>
    ((((hC i a b ht).por (pr_integral (pr_cambia h j (hT j)) ht)).escala (pr_det i j)).mas
      (pr_Dos.cte (cte j))).escala (pr_anchos j).2.2).igual fun s hs => ?_
  rw [ga_imagen hp hf hc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [ga_hoja P _ i j s ⟨h1.trans hs.1,hs.2.trans h2⟩]

/-! ## 2. De cada vector a la norma -/

theorem pr_norma {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {z : E} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ u : E, ‖u‖ ≤ 1 → |innerₗ E z u| ≤ c) : ‖z‖ ≤ c := by
  by_cases hz : z = 0
  · rw [hz,norm_zero]; exact hc
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have k := h (‖z‖⁻¹ • z) (by rw [norm_smul,norm_inv,norm_norm,inv_mul_cancel₀ hn.ne'])
  rw [map_smul,innerₗ_apply,real_inner_self_eq_norm_sq,smul_eq_mul,pow_two,inv_mul_cancel_left₀ hn.ne',
    abs_of_pos hn] at k
  exact k

theorem pr_debil {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {a b : ℝ} {φ : ℝ → E} (hC : 0 ≤ C)
    (h : ∀ u : E, ‖u‖ ≤ 1 → pr_Dos a b C fun x => innerₗ E (φ x) u) : pr_Dos a b C φ := by
  refine ⟨hC,fun x hx => pr_norma hC fun u hu => (h u hu).cota x hx,
    fun x hx y hy => pr_norma (by positivity) fun u hu => ?_,
    fun x s t h0 h1 h2 h3 => pr_norma (by positivity) fun u hu => ?_⟩
  · have := (h u hu).lip x hx y hy
    simpa only [map_sub,LinearMap.sub_apply] using this
  · have := (h u hu).dos x s t h0 h1 h2 h3
    simpa only [map_sub,LinearMap.sub_apply] using this

/-! ## 3. Las columnas -/

theorem pr_cotaImagen (hp : Fisico P) {M : ℝ} (hM : ControlH P M) (w : Espacio) (x : Linea) :
    |imagen P w x| ≤ 6*M*‖w‖ + 1 := by
  have h := cotaPuntual hp hM w x
  have hM0 := hM.1
  have hq : (0:ℝ) ≤ 6*M*‖w‖ := by positivity
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (M*‖w‖)]

/-- Las columnas de K^(S+1), con S ≥ 1: acotadas, lipschitzianas en la hoja entera y con dos diferencias a cada
lado del muro central, todo en norma. -/
theorem pr_columnas (hp : Fisico P) (S : ℕ) : ∃ C, 0 ≤ C ∧
    (∀ i, ∀ s ∈ Icc (iniZ i:ℝ) (finZ i), ‖((operador hp)^(S+1+1)) (columnas P (i,s))‖ ≤ C) ∧
    (∀ i, ∀ s ∈ Icc (iniZ i:ℝ) (finZ i), ∀ t ∈ Icc (iniZ i:ℝ) (finZ i),
      ‖((operador hp)^(S+1+1)) (columnas P (i,t)) - ((operador hp)^(S+1+1)) (columnas P (i,s))‖ ≤ C*|t-s|) ∧
    ∀ i a b, pr_Trozo i a b → pr_Dos a b C fun s => ((operador hp)^(S+1+1)) (columnas P (i,s)) := by
  obtain ⟨M,hM⟩ := controlH hp
  obtain ⟨B,hB⟩ := pr_ceros hp
  obtain ⟨C,hC⟩ := pr_factor hp hB
  have hM0 := hM.1
  let K := operador hp
  let t (q : ℕ) : ℝ := 6*M*‖K^q‖ + 1
  have t0 (q : ℕ) : 0 ≤ t q := by positivity
  have acota (q : ℕ) (u : Espacio) (hu : ‖u‖ ≤ 1) (x : Linea) : |imagen P ((K^q) u) x| ≤ t q := by
    refine (pr_cotaImagen hp hM _ x).trans (add_le_add_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) 1)
    exact ((K^q).le_opNorm u).trans (mul_le_of_le_one_right (norm_nonneg _) hu)
  have lip (q : ℕ) (u : Espacio) (hu : ‖u‖ ≤ 1) (i : Fin 6) (s : ℝ) (hs : s ∈ Icc (iniZ i:ℝ) (finZ i)) (r : ℝ)
      (hr : r ∈ Icc (iniZ i:ℝ) (finZ i)) :
      |imagen P ((K^(q+1)) u) (i,r) - imagen P ((K^(q+1)) u) (i,s)| ≤ 390*M*t q*|r-s| := by
    refine (imagenLip hp hM (representaPotencia hp q u) (t0 q) (acota q u hu) i (domZ hs.1 hs.2)
      (domZ hr.1 hr.2)).trans (le_of_eq (by ring))
  let T := t (S+1) + 390*M*t S
  have hT (u : Espacio) (hu : ‖u‖ ≤ 1) (j : Fin 6) :
      Cero (iniZ j:ℝ) (finZ j) T fun z => imagen P ((K^(S+1)) u) (j,z) := by
    have p1 := t0 (S+1)
    have p2 : 0 ≤ 390*M*t S := mul_nonneg (by positivity) (t0 S)
    refine ⟨add_nonneg p1 p2,fun x _ => (acota (S+1) u hu _).trans (le_add_of_nonneg_right p2),
      fun x hx y hy => (lip S u hu j x hx y hy).trans ?_⟩
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left p1) (abs_nonneg _)
  have dual (u : Espacio) (x : Linea) :
      innerₗ Espacio ((K^(S+1+1)) (columnas P x)) u = imagen P ((K^(S+1+1)) u) x :=
    adjuntaPotencia hp (S+1+1) (columnas P x) u
  have dos (i : Fin 6) (a b : ℝ) (ht : pr_Trozo i a b) (u : Espacio) (hu : ‖u‖ ≤ 1) :
      pr_Dos a b (pr_cteImagen B C T) fun s => innerₗ Espacio ((K^(S+1+1)) (columnas P (i,s))) u := by
    simp only [dual]
    exact pr_imagen hp hB hC (representaPotencia hp (S+1) u) (hT u hu) ht
  have p0 : 0 ≤ pr_cteImagen B C T := (dos 0 0 1 ⟨rfl,rfl⟩ 0 (by simp)).pos
  have p1 := t0 (S+1+1)
  have p2 : 0 ≤ 390*M*t (S+1) := mul_nonneg (by positivity) (t0 _)
  refine ⟨t (S+1+1) + 390*M*t (S+1) + pr_cteImagen B C T,by positivity,fun i s _ => ?_,fun i s hs r hr => ?_,
    fun i a b ht => pr_debil (by positivity) fun u hu => (dos i a b ht u hu).sube (by linarith)⟩
  · refine (pr_norma p1 fun u hu => ?_).trans (by linarith)
    rw [dual]; exact acota _ u hu _
  · refine (pr_norma (c := 390*M*t (S+1)*|r-s|) (by positivity) fun u hu => ?_).trans
      (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
    have := lip (S+1) u hu i s hs r hr
    rw [map_sub,LinearMap.sub_apply]
    change |innerₗ Espacio ((K^(S+1+1)) (columnas P (i,r))) u -
      innerₗ Espacio ((K^(S+1+1)) (columnas P (i,s))) u| ≤ _
    rw [dual,dual]
    exact this

end
end ReinasTercero
