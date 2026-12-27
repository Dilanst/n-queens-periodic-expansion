import ReinasEtiquetas.Comun

/-! Coeficientes exactos de la masa de parciales y criterio de comparación
por división sucesiva en cero. No requiere intercambiar sumas infinitas. -/
namespace ReinasCatalogo.Lectura
open ReinasInserta ReinasComponentes.Llegada Finset Filter
open scoped Classical Topology
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2000

def lee : ℕ → (ℂ → ℂ) → ℂ
  | 0, f => f 0
  | n+1, f => lee n (dslope f 0)

variable {f g : ℂ → ℂ} {q : ℕ}

theorem pendiente (h : AnalyticAt ℂ f 0) : AnalyticAt ℂ (dslope f 0) 0 := by
  obtain ⟨p,hp⟩ := h
  exact ⟨_,hp.has_fpower_series_dslope_fslope⟩

theorem diferencia (f : ℂ → ℂ) (z : ℂ) : z * dslope f 0 z = f z - f 0 := by
  simpa only [sub_zero,smul_eq_mul] using sub_smul_dslope f 0 z

theorem suficiente (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : ∀ j < q, lee j f = lee j g) :
    DivisibleOrigen q (fun z => f z - g z) := by
  induction q generalizing f g with
  | zero =>
    refine ⟨fun z => f z - g z,hf.differentiableAt.sub hg.differentiableAt,Eventually.of_forall fun z => ?_⟩
    simp
  | succ q ih =>
    have h₀ : f 0 = g 0 := h 0 (by omega)
    obtain ⟨p,hp,he⟩ := ih (pendiente hf) (pendiente hg)
      (fun j hj => h (j+1) (by omega))
    refine ⟨p,hp,?_⟩
    filter_upwards [he] with z hz
    rw [pow_succ',mul_assoc,← hz,mul_sub,diferencia,diferencia,h₀,sub_sub_sub_cancel_right]

theorem necesaria (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (h : DivisibleOrigen q (fun z => f z - g z)) :
    ∀ j < q, lee j f = lee j g := by
  induction q generalizing f g with
  | zero => exact fun j hj => False.elim (by omega)
  | succ q ih =>
    obtain ⟨p,hp,he⟩ := h
    have h₀ : f 0 = g 0 := sub_eq_zero.mp (by simpa only [zero_pow (Nat.succ_ne_zero q),
      zero_mul] using he.self_of_nhds)
    intro j hj
    cases j with
    | zero => exact h₀
    | succ j =>
      refine ih (pendiente hf) (pendiente hg) ?_ j (by omega)
      refine ⟨p,hp,?_⟩
      filter_upwards [he] with z hz
      by_cases h0 : z = 0
      · subst z
        rw [dslope_same,dslope_same,← deriv_sub hf.differentiableAt hg.differentiableAt]
        have he' : (fun z => f z - g z) =ᶠ[𝓝 (0:ℂ)] (fun z => z * (z^q * p z)) := by
          filter_upwards [he] with t ht
          rw [ht,pow_succ',mul_assoc]
        rw [he'.deriv_eq]
        have d := (hasDerivAt_id' (0:ℂ)).mul ((((hasDerivAt_id' (0:ℂ)).differentiableAt.pow q).mul hp).hasDerivAt)
        simpa using d.deriv
      · apply mul_left_cancel₀ h0
        rw [mul_sub,diferencia,diferencia,h₀,sub_sub_sub_cancel_right,hz,pow_succ',mul_assoc]

theorem leeSuma {α : Type} (s : Finset α) (F : α → ℂ → ℂ)
    (h : ∀ i ∈ s, AnalyticAt ℂ (F i) 0) (j : ℕ) :
    lee j (fun z => ∑ i ∈ s, F i z) = ∑ i ∈ s, lee j (F i) := by
  induction j generalizing F with
  | zero => rfl
  | succ j ih =>
    have hs : dslope (fun z => ∑ i ∈ s, F i z) 0 =
        fun z => ∑ i ∈ s, dslope (F i) 0 z := by
      funext z
      by_cases hz : z = 0
      · subst z
        simp only [dslope_same]
        exact deriv_sum fun i hi => (h i hi).differentiableAt
      · apply mul_left_cancel₀ hz
        simp only [mul_sum,diferencia,sum_sub_distrib]
    rw [lee,hs,ih (fun i => dslope (F i) 0) (fun i hi => pendiente (h i hi))]
    rfl

theorem monomio (a : ℂ) (j k : ℕ) :
    lee j (fun z => z^k * a) = if k = j then a else 0 := by
  induction j generalizing a k with
  | zero =>
    cases k with
    | zero => simp [lee]
    | succ k => simp [lee]
  | succ j ih =>
    cases k with
    | zero =>
      have hz : dslope (fun z : ℂ => z^0 * a) 0 = fun _ => 0 := by
        funext z
        by_cases h0 : z = 0
        · subst z; simp [dslope_same]
        · apply mul_left_cancel₀ h0; rw [diferencia];simp
      rw [lee,hz]
      simpa using ih (0:ℂ) 0
    | succ k =>
      have hs : dslope (fun z : ℂ => z^(k+1) * a) 0 = fun z => z^k * a := by
        funext z
        by_cases h0 : z = 0
        · subst z
          rw [dslope_same]
          simp only [pow_succ',mul_assoc]
          have d := (hasDerivAt_id' (0:ℂ)).mul
            ((((hasDerivAt_id' (0:ℂ)).differentiableAt.pow k).mul (differentiableAt_const a)).hasDerivAt)
          simpa using d.deriv
        · apply mul_left_cancel₀ h0
          rw [diferencia,zero_pow (Nat.succ_ne_zero k),zero_mul,sub_zero,pow_succ',mul_assoc]
      rw [lee,hs,ih]
      simp

theorem precio {s : ℕ} (Y : Fin s → Fin s → ℝ) (j : ℕ) :
    lee j (parcialesZ Y) =
      ∑ U ∈ ReinasComponentes.Llegada.parciales s with U.card = j, ((∏ e ∈ U, centrada Y e : ℝ):ℂ) := by
  unfold parcialesZ
  rw [leeSuma]
  · simp only [monomio,sum_filter]
  · intro i _
    exact ((show AnalyticAt ℂ (fun z : ℂ => z) 0 from analyticAt_id).fun_pow _).fun_mul analyticAt_const

end
end ReinasCatalogo.Lectura
