import ReinasFirmada.Fases

namespace ReinasFirmada.Fases
open Finset MeasureTheory Filter ReinasDoble.Borde ReinasRefina.Marcos ReinasDiscos.Ancla
open ReinasComponentes.Llegada (densidad densidadUno integrando Mayorante mayoranteDeCrecimiento
  parcialesZ)
open ReinasRecorte (logUnif)
open MvPolynomial
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

local instance periodoRadial : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

variable {s : ℕ} {D : Fin s → Fin s → ℝ} {e : ℤ} {L R ρ : ℝ}

/-- Un modo con peso nulo aporta uno para exponentes cero. En los demás
    grados la misma fórmula da cero sin dividir por el peso. -/
def nucleo (a : ℝ) (m n : ℕ) (t : ℝ) : ℂ :=
  (eje 0 t:ℂ) * paridad (a * max t 0) m n

theorem nucleoDiagonal (a : ℝ) (m : ℕ) :
    nucleo a m m = fun t => ((a:ℂ)^m * (m.factorial:ℂ)) *
      Complex.ofReal ((Set.Ioi (0:ℝ)).indicator (densidad m) t) := by
  funext t
  by_cases ht : t ∈ Set.Ioi (0:ℝ)
  · rw [nucleo,eje,Set.indicator_of_mem ht,paridad,if_pos rfl,
      max_eq_left (show 0 ≤ t from le_of_lt ht),Set.indicator_of_mem ht,densidad,
      zero_sub,neg_one_mul,Complex.ofReal_div,Complex.ofReal_mul,
      Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_natCast,mul_pow]
    have h : (m.factorial:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
    rw [mul_assoc ((a:ℂ)^m) (m.factorial:ℂ),mul_div_cancel₀ _ h,mul_left_comm]
  · simp only [nucleo,eje,Set.indicator,if_neg ht,Complex.ofReal_zero,zero_mul,mul_zero]

theorem integralModo (a : ℝ) (m n : ℕ) :
    Integrable (nucleo a m n) ∧ (∫ t, nucleo a m n t) = diagonalModo a m n := by
  by_cases h : m = n
  · subst n
    let F := (Set.Ioi (0:ℝ)).indicator (densidad m)
    have hi : Integrable F := (densidadUno m).1.integrable_indicator measurableSet_Ioi
    rw [nucleoDiagonal,diagonalModo,if_pos rfl]
    refine ⟨(Integrable.ofReal (𝕜:=ℂ) hi).const_mul _,?_⟩
    rw [integral_const_mul,integral_complex_ofReal,integral_indicator measurableSet_Ioi,
      (densidadUno m).2,Complex.ofReal_one,mul_one]
  · have he : nucleo a m n = fun _ => 0 := by
      funext t
      simp [nucleo,paridad,h]
    rw [he,diagonalModo,if_neg h]
    exact ⟨integrable_zero _ _ _,integral_zero _ _⟩

def producto (D : Fin s → Fin s → ℝ) (d : Eje s →₀ ℕ) (i : Fin s) :=
  nucleo (sigma D i) (d (Sum.inl i)) (d (Sum.inr i))

theorem separaRadios (D : Fin s → Fin s → ℝ) (he : e ≠ 0)
    (d : Eje s →₀ ℕ) (c : ℂ) :
    ReinasRefina.Marcos.exterior volume (lectura D (fases e) (monomial d c)) =
      fun x => c * ∏ i, producto D d i (x i) := by
  funext x
  rw [ReinasRefina.Marcos.exterior,angularCompleta D he,radial,Complex.ofReal_prod,mul_left_comm,
    ← prod_mul_distrib]
  rfl

theorem productoIntegrable (D : Fin s → Fin s → ℝ) (d : Eje s →₀ ℕ) :
    Integrable (fun x : Fin s → ℝ => ∏ i, producto D d i (x i)) :=
  Integrable.fintype_prod (f:=producto D d) fun i =>
    (integralModo (sigma D i) (d (Sum.inl i)) (d (Sum.inr i))).1

theorem productoDiagonal (D : Fin s → Fin s → ℝ) (d : Eje s →₀ ℕ) :
    (∫ x : Fin s → ℝ, ∏ i, producto D d i (x i)) = diagonal D d := by
  rw [integral_fintype_prod_eq_prod (Fin s) (E:=fun _ => ℝ) (producto D d),diagonal]
  exact prod_congr rfl fun i _ =>
    (integralModo (sigma D i) (d (Sum.inl i)) (d (Sum.inr i))).2

/-- Ley radial y angular para cualquier matriz y todo grado, con la misma
    medida producto normalizada en todas las orientaciones no nulas. -/
theorem ley (D : Fin s → Fin s → ℝ) (he : e ≠ 0) :
    LeyRadial D volume (fases e) := by
  intro d c
  refine ⟨⟨lecturaIntegrable D e d c,?_⟩,?_⟩
  · rw [separaRadios D he]
    exact (productoIntegrable D d).const_mul c
  · unfold momento media
    rw [separaRadios D he,integral_const_mul,productoDiagonal]

theorem leyInversa (D : Fin s → Fin s → ℝ) (he : e ≠ 0) :
    LeyRadial D volume (inversa (fases e)) := by
  rw [opuesta]
  exact ley D (neg_ne_zero.mpr he)

/-- Los márgenes bastan para construir los dos campos de Wick. -/
theorem campos (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1) :
    Nonempty (Campos D (volume : Measure (Toro s))) := by
  letI := probabilidad s
  exact camposDeMomentos hf hc (modulo 1) (momentosDeLey (ley D one_ne_zero))
    (momentosDeLey (leyInversa D one_ne_zero))

theorem crecimiento (hd : Clase D L ρ) (hr : 0 ≤ R) (hg : R*ρ < 1)
    (hf : ∀ i, ∑ j, D i j = 1) (hc : ∀ j, ∑ i, D i j = 1)
    (z : ℂ) (hz : ‖z‖ ≤ R) :
    (∫ t : ℝ in Set.Ioi 0, ‖integrando D z t‖) ≤ Real.exp (coste L ρ R * Real.sqrt s) := by
  letI := probabilidad s
  obtain ⟨g⟩ := campos hf hc
  exact crecimientoGamma hd hr hg g z hz

/-- Al pasar de un tamaño de menor a otro cambia el toro. La constante
    y el umbral son comunes a todas las matrices de la clase. -/
theorem mayorante {Rext M B W : ℝ} (hR : 0 < R) (he : R < Rext)
    (hg : Rext*ρ < 1) (hM : 0 ≤ M) (hB : (M+1)*Real.exp W ≤ B) :
    ∀ᶠ s : ℕ in atTop, ∀ (D : Fin s → Fin s → ℝ) (P : ℂ → ℂ),
      Clase D L ρ → (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
      (∀ z ∈ Metric.closedBall (0:ℂ) R, logUnif s - (P z).re ≤ W) →
      (∀ y : ℂ, ‖y‖ = Rext → ‖parcialesZ D y‖ ≤ M) → Mayorante D P R B := by
  filter_upwards [mayoranteDeCrecimiento (coste L ρ Rext) hR he hM hB] with s hs
  intro D P hd hf hc hw hm
  exact hs D P hw (parcialesDeBorde (hR.trans he) hm)
    (crecimiento hd (hR.trans he).le hg hf hc)

end
end ReinasFirmada.Fases
