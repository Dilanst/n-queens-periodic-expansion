import ReinasTaylor.EnunciadosPrimitiva

namespace ReinasTaylor
open Set

/-- El supremo de las sumas inferiores sobre cadenas crecientes da una
primitiva. Al insertar un punto, la suma inferior aumenta o se mantiene
y la superior disminuye o se mantiene. Sólo se usan puntos de la pieza. -/
theorem primitiva : LeyPrimitiva := by
  intro a b L f hab hL hf
  have ha : a ∈ Icc a b := ⟨le_rfl, hab⟩
  let A := fun x y : ℝ => f x * (y-x) - L/2 * (y-x)^2
  let B := fun x y : ℝ => f x * (y-x) + L/2 * (y-x)^2
  have hAB (x y : ℝ) : A x y ≤ B x y := by
    dsimp only [A, B]
    linarith only [mul_nonneg hL (sq_nonneg (y-x))]
  have corte (x y z : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b)
      (hxy : x ≤ y) (hyz : y ≤ z) :
      A x z ≤ A x y + A y z ∧ B x y + B y z ≤ B x z := by
    have h := hf x hx y hy
    rw [abs_of_nonneg (sub_nonneg.mpr hxy), abs_le] at h
    dsimp only [A, B]
    constructor
    · linarith only [mul_le_mul_of_nonneg_right h.1 (sub_nonneg.mpr hyz)]
    · linarith only [mul_le_mul_of_nonneg_right h.2 (sub_nonneg.mpr hyz)]
  -- Las sumas de cadenas finitas forman la menor familia cerrada
  -- por la semilla en a y el paso que añade un último tramo.
  let Cerrada := fun R : ℝ → Set ℝ => 0 ∈ R a ∧
    ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → ∀ s ∈ R x, s + A x y ∈ R y
  let P := fun y : ℝ => {s : ℝ | ∀ R : ℝ → Set ℝ, Cerrada R → s ∈ R y}
  have hP : Cerrada P := by
    constructor
    · intro R hR
      exact hR.1
    · intro x hx y hy hxy s hs R hR
      exact hR.2 x hx y hy hxy s (hs R hR)
  have hne (y : ℝ) (hy : y ∈ Icc a b) : (P y).Nonempty :=
    ⟨_, hP.2 a ha y hy hy.1 0 hP.1⟩
  have hB : Cerrada (fun y => {s | s ≤ B a y}) := by
    constructor
    · change (0:ℝ) ≤ B a a
      simp [B]
    · intro x hx y _ hxy s hs
      exact (add_le_add hs (hAB x y)).trans (corte a x y ha hx hx.1 hxy).2
  have hbound (y s : ℝ) (hs : s ∈ P y) : s ≤ B a y :=
    hs (fun z => {t | t ≤ B a z}) hB
  have hb (y : ℝ) : BddAbove (P y) := ⟨B a y, fun _ hs => hbound y _ hs⟩
  let G := fun y : ℝ => sSup (P y)
  have hGa : G a = 0 := by
    refine le_antisymm ?_ (le_csSup (hb a) hP.1)
    have h : G a ≤ B a a := csSup_le (hne a ha) (hbound a)
    simpa [B] using h
  -- Si el último tramo z → y cruza x, se inserta x para controlar
  -- la suma hasta x. Si empieza a su derecha, se usa la cota anterior.
  let R := fun y => {s | s ∈ P y ∧ ∀ x ∈ Icc a b, x ≤ y → s ≤ G x + B x y}
  have hcruce : Cerrada R := by
    constructor
    · refine ⟨hP.1, ?_⟩
      intro x hx hxa
      have hxa' := le_antisymm hxa hx.1
      rw [hxa', hGa]
      simp [B]
    · intro z hz y hy hzy s hs
      refine ⟨hP.2 z hz y hy hzy s hs.1, ?_⟩
      intro x hx hxy
      rcases le_total z x with hzx | hxz
      · have hpre : s + A z x ≤ G x := le_csSup (hb x) (hP.2 z hz x hx hzx s hs.1)
        linarith only [hpre, (corte z x y hz hx hzx hxy).1, hAB x y]
      · linarith only [hs.2 x hx hxz, hAB z y, (corte x z y hx hz hxz hzy).2]
  have derecha (x y : ℝ) (hx : x ∈ Icc a b) (hy : y ∈ Icc a b) (hxy : x ≤ y) :
      |G y - G x - f x * (y-x)| ≤ L/2 * (y-x)^2 := by
    have hlo : G x ≤ G y - A x y := by
      refine csSup_le (hne x hx) ?_
      intro s hs
      exact le_sub_iff_add_le.mpr (le_csSup (hb y) (hP.2 x hx y hy hxy s hs))
    have hhi : G y ≤ G x + B x y := by
      refine csSup_le (hne y hy) ?_
      intro s hs
      exact (hs R hcruce).2 x hx hxy
    dsimp only [A] at hlo
    dsimp only [B] at hhi
    rw [abs_le]
    constructor <;> linarith only [hlo, hhi]
  -- En un incremento hacia la izquierda se cambia el punto de
  -- evaluación del término lineal. Lipschitz aporta otro L |y-x|².
  refine ⟨G, hGa, ?_⟩
  intro x hx ε hε
  have hK : 0 < 3*L/2 + 1 := by linarith only [hL]
  refine ⟨ε / (3*L/2+1), div_pos hε hK, ?_⟩
  intro y hy hδ
  have hrest : |G y - G x - f x * (y-x)| ≤ 3*L/2 * |y-x|^2 := by
    rw [sq_abs]
    rcases le_total x y with hxy | hyx
    · exact (derecha x y hx hy hxy).trans
        (mul_le_mul_of_nonneg_right (by linarith only [hL]) (sq_nonneg _))
    · have hr := abs_le.mp (derecha y x hy hx hyx)
      have hl := hf y hy x hx
      rw [abs_of_nonneg (sub_nonneg.mpr hyx), abs_le] at hl
      have h₁ := mul_le_mul_of_nonneg_right hl.1 (sub_nonneg.mpr hyx)
      have h₂ := mul_le_mul_of_nonneg_right hl.2 (sub_nonneg.mpr hyx)
      rw [abs_le]
      constructor <;> linarith only [hr.1, hr.2, h₁, h₂]
  refine hrest.trans ?_
  have hm := mul_le_mul_of_nonneg_right ((le_div_iff₀ hK).mp hδ) (abs_nonneg (y-x))
  linarith only [hm, sq_nonneg |y-x|]

end ReinasTaylor
