import ReinasOperador.EnunciadosEnergia

namespace ReinasOperador
open MeasureTheory

theorem brechaPos : LeyBrechaPos := by
  intro α β hα hβ
  unfold brechaEnergia
  exact lt_min zero_lt_one (lt_min (by positivity) (by positivity))

theorem energiaTres {α β p : ℝ} (hp : α ≤ p) : 3 * brechaEnergia α β ≤ p := by
  have h : brechaEnergia α β ≤ α/3 := (min_le_right _ _).trans (min_le_left _ _)
  linarith

theorem energiaCuatro {α β h : ℝ} (hh : β ≤ h) : 4 * brechaEnergia α β ≤ h := by
  have hu : brechaEnergia α β ≤ β/4 := (min_le_right _ _).trans (min_le_right _ _)
  linarith

/-- Se escribe x como la suma de x+d+a, -d y -a. -/
theorem energiaCelda {δ p : ℝ} (hδ : 0 ≤ δ) (hp : 3*δ ≤ p) (x d a : ℝ) :
    δ*x^2 ≤ p*(x+d+a)^2 + 3*δ*(d^2+a^2) := by
  have hx : x^2 ≤ 3*((x+d+a)^2 + d^2 + a^2) := by
    linarith only [sq_nonneg (x+d+a+d), sq_nonneg (x+d+a+a), sq_nonneg (d-a)]
  linarith only [mul_le_mul_of_nonneg_left hx hδ,
    mul_le_mul_of_nonneg_right hp (sq_nonneg (x+d+a))]

/-- La proyección cancela el posible signo negativo del producto de medias.
Queda la contribución no negativa del cuadrado de la suma dividido por dos. -/
theorem energiaUnir {S X Y O P V r c δ : ℝ} (hδ : 0 ≤ δ) (h1 : δ ≤ 1)
    (hX : X = S - O + 2*r*c) (hY : Y ≤ O)
    (hP : δ*X ≤ P + 3*δ*Y) (hV : 4*δ*O ≤ V) :
    δ*S ≤ P + V + (r-c)^2/2 := by
  have hS : S ≤ X + O + (r-c)^2/2 := by linarith only [hX, sq_nonneg (r+c)]
  linarith only [mul_le_mul_of_nonneg_left hS hδ, mul_le_mul_of_nonneg_left hY hδ,
    hP, hV, mul_le_mul_of_nonneg_right h1 (sq_nonneg (r-c))]

theorem coercivaEnergia : LeyCoercivaEnergia := by
  intro E Ω Λ _ _ _ _ K μ ν p h α β hα hβ hp hh hx u
  obtain ⟨x⟩ := hx u
  let δ := brechaEnergia α β
  have hδ : 0 ≤ δ := (brechaPos hα hβ).le
  rw [x.energia]
  refine energiaUnir hδ (min_le_left _ _) x.axial x.oblicua ?_ ?_
  · rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add x.intP (x.intDA.const_mul (3*δ))]
    refine integral_mono_ae (x.intRC.const_mul δ)
      (x.intP.add (x.intDA.const_mul (3*δ))) ?_
    exact hp.mono fun y hy =>
      energiaCelda hδ (energiaTres hy) (x.r y + x.c y) (x.d y) (x.a y)
  · rw [← integral_const_mul]
    refine integral_mono_ae (x.intV.const_mul (4*δ)) x.intH ?_
    exact hh.mono fun z hz => mul_le_mul_of_nonneg_right
      (energiaCuatro (α := α) hz) (sq_nonneg (x.v z))

section
variable {ι : Type} [Fintype ι] {n : ℕ} {s : ℝ}

theorem energiaMediaMono (hs : 0 ≤ s) {f g : ι → ℝ} (hle : ∀ i, f i ≤ g i) :
    mediaLinea s f ≤ mediaLinea s g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => hle i) hs

theorem energiaMediaAdd (s : ℝ) (f g : ι → ℝ) :
    mediaLinea s (fun i => f i + g i) = mediaLinea s f + mediaLinea s g := by
  unfold mediaLinea
  rw [Finset.sum_add_distrib, mul_add]

theorem energiaMediaMul (s b : ℝ) (f : ι → ℝ) :
    mediaLinea s (fun i => b * f i) = b * mediaLinea s f := by
  unfold mediaLinea
  rw [← Finset.mul_sum, mul_left_comm]

theorem energiaMediaConst (hs : s * (n:ℝ) = 1) (b : ℝ) :
    mediaLinea s (fun _ : Fin n => b) = b := by
  simp [mediaLinea, Finset.sum_const, nsmul_eq_mul, ← mul_assoc, hs]

theorem energiaCeldaAdd (s : ℝ) (f g : Fin n → Fin n → ℝ) :
    mediaCelda s (fun i j => f i j + g i j) = mediaCelda s f + mediaCelda s g := by
  simp only [mediaCelda, energiaMediaAdd]

theorem energiaCeldaMul (s b : ℝ) (f : Fin n → Fin n → ℝ) :
    mediaCelda s (fun i j => b * f i j) = b * mediaCelda s f := by
  simp only [mediaCelda, energiaMediaMul]

/-- La geometría de cada familia oblicua se usa únicamente en la inyección
de las etiquetas a lo largo de una fila. -/
theorem energiaElevacion (hs : 0 ≤ s) (hn : s * (n:ℝ) = 1)
    {D : Fin n → Fin n → ι} (hD : ∀ i, Function.Injective (D i)) (d : ι → ℝ) :
    mediaCelda s (fun i j => d (D i j) ^ 2) ≤ mediaLinea s (fun k => d k ^ 2) := by
  classical
  let f := fun k => d k ^ 2
  have hf (i : Fin n) : mediaLinea s (fun j => f (D i j)) ≤ mediaLinea s f := by
    apply mul_le_mul_of_nonneg_left _ hs
    have h : ∑ k ∈ Finset.univ.image (D i), f k ≤ ∑ k, f k :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun k _ _ => sq_nonneg (d k))
    rw [Finset.sum_image (hD i).injOn] at h
    exact h
  exact (energiaMediaMono hs hf).trans_eq (energiaMediaConst hn _)

theorem energiaAxial (hn : s * (n:ℝ) = 1) (r c : Fin n → ℝ) :
    mediaCelda s (fun i j => (r i + c j)^2) =
      mediaLinea s (fun i => r i ^ 2) + mediaLinea s (fun j => c j ^ 2) +
        2 * mediaLinea s r * mediaLinea s c := by
  have hf (i : Fin n) : mediaLinea s (fun j => (r i + c j)^2) =
      r i ^ 2 + (2 * mediaLinea s c) * r i + mediaLinea s (fun j => c j ^ 2) := by
    rw [show (fun j => (r i + c j)^2) =
        (fun j => r i ^ 2 + (2 * r i) * c j + c j ^ 2) by funext j; ring]
    rw [energiaMediaAdd, energiaMediaAdd, energiaMediaMul, energiaMediaConst hn]
    ring
  unfold mediaCelda
  simp_rw [hf]
  rw [energiaMediaAdd, energiaMediaAdd, energiaMediaMul, energiaMediaConst hn]
  ring

theorem energiaHolgura (hs : 0 ≤ s) {δ : ℝ} {h : ι → ℝ}
    (hh : ∀ k, 4*δ ≤ h k) (d : ι → ℝ) :
    4*δ * mediaLinea s (fun k => d k ^ 2) ≤ mediaLinea s (fun k => h k * d k ^ 2) := by
  rw [← energiaMediaMul]
  exact energiaMediaMono hs fun k => mul_le_mul_of_nonneg_right (hh k) (sq_nonneg _)

theorem energiaDeCorte {D A : Fin n → Fin n → ι} {p : Fin n → Fin n → ℝ}
    {hD hA : ι → ℝ} {α β S Q : ℝ} (hs : 0 ≤ s) (hn : s * (n:ℝ) = 1)
    (hDin : ∀ i, Function.Injective (D i)) (hAin : ∀ i, Function.Injective (A i))
    (hα : 0 < α) (hβ : 0 < β) (hp : ∀ i j, α ≤ p i j)
    (hDh : ∀ k, β ≤ hD k) (hAh : ∀ k, β ≤ hA k)
    (x : CorteTablero s D A p hD hA S Q) : brechaEnergia α β * S ≤ Q := by
  let δ := brechaEnergia α β
  have hδ : 0 ≤ δ := (brechaPos hα hβ).le
  have hX := energiaAxial hn x.r x.c
  have hY := add_le_add (energiaElevacion hs hn hDin x.d) (energiaElevacion hs hn hAin x.a)
  rw [← energiaCeldaAdd] at hY
  rw [x.energia]
  refine energiaUnir (X := mediaCelda s (fun i j => (x.r i + x.c j)^2))
    hδ (min_le_left _ _) ?_ hY ?_ ?_
  · linarith only [x.norma, hX]
  · rw [← energiaCeldaMul, ← energiaCeldaMul, ← energiaCeldaAdd]
    exact energiaMediaMono hs fun i => energiaMediaMono hs fun j =>
      energiaCelda hδ (energiaTres (hp i j)) (x.r i + x.c j) (x.d (D i j)) (x.a (A i j))
  · rw [mul_add]
    exact add_le_add (energiaHolgura hs (fun k => energiaCuatro (α := α) (hDh k)) x.d)
      (energiaHolgura hs (fun k => energiaCuatro (α := α) (hAh k)) x.a)

end

theorem coercivaTablero : LeyCoercivaTablero := by
  intro E ι _ _ _ n K s D A p hD hA α β hs hn hDin hAin hα hβ hp hDh hAh hx u
  obtain ⟨x⟩ := hx u
  exact energiaDeCorte hs hn hDin hAin hα hβ hp hDh hAh x

end ReinasOperador
