import ReinasNewton.CongeladaMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
set_option maxHeartbeats 1200000
variable {n : ℕ}

theorem gramResolvente (hn : 0 < n) (y b : Indice n → ℝ) :
    GramFirme (fun i => Real.exp (y i)) (fun i => Real.exp (y i) * b i) (resolvente y b) := by
  rw [resolvente,dif_pos hn]
  exact Classical.choose_spec (existeFirme (w := fun i => Real.exp (y i))
    (b := fun i => Real.exp (y i) * b i) hn (fun _ => Real.exp_pos _)).exists

theorem restaResolvente (hn : 0 < n) (y b c : Indice n → ℝ) :
    resolvente y b - resolvente y c = resolvente y (b - c) := by
  have hb := gramResolvente hn y b
  have hc := gramResolvente hn y c
  refine (existeFirme hn (fun i => Real.exp_pos (y i))).unique ?_
    (gramResolvente hn y (b-c))
  refine ⟨(espacioNewton n).sub_mem hb.1 hc.1,?_⟩
  intro t ht
  simp only [Pi.sub_apply,mul_sub,sub_mul,sum_sub_distrib]
  rw [hb.2 t ht,hc.2 t ht]

theorem diferenciaResolvente {y b c : Indice n → ℝ} {L U R : ℝ}
    (hn : 0 < n) (hl : 0 < L) (hu : 0 < U) (hr : 0 ≤ R)
    (hy : ∀ i, Real.exp (y i) ∈ Set.Icc L U) (h : ∀ i, |b i - c i| ≤ R) :
    ∀ i, |resolvente y b i - resolvente y c i| ≤ 8*tasa L U*(U*R) := by
  have hd (i) : |Real.exp (y i) * (b-c) i| ≤ U*R := by
    rw [abs_mul,abs_of_pos (Real.exp_pos _),Pi.sub_apply]
    exact mul_le_mul (hy i).2 (h i) (abs_nonneg _) hu.le
  have he := firme hn hl hu (mul_nonneg hu.le hr) hy hd (gramResolvente hn y (b-c))
  rw [← restaResolvente hn y b c] at he
  exact he

theorem restoCongelado (x y : ℝ) :
    Real.exp y * colaExp (x-y) = Real.exp x - Real.exp y - Real.exp y * (x-y) := by
  rw [colaExp,mul_sub,mul_sub,← Real.exp_add,add_sub_cancel,mul_one]

/-- La discrepancia entre el paso de Newton y una raíz es la proyección
del resto exponencial con pesos fijados en el punto de partida. -/
theorem errorResolvente {b x y s : Indice n → ℝ} (hn : 0 < n)
    (hx : RaizProy (espacioNewton n) (masas n) b x)
    (hs : PasoNewton (espacioNewton n) (masas n) b y s) :
    s - x = resolvente y (fun i => colaExp (x i - y i)) := by
  refine (existeFirme hn (fun i => Real.exp_pos (y i))).unique ?_
    (gramResolvente hn y (fun i => colaExp (x i - y i)))
  refine ⟨(espacioNewton n).sub_mem hs.1 hx.1,?_⟩
  intro t ht
  have eq := (hs.2 t ht).trans (hx.2 t ht).symm
  apply sub_eq_zero.mp
  refine Eq.trans ?_ (sub_eq_zero.mpr eq)
  rw [← sum_sub_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [Pi.sub_apply,restoCongelado]
  ring

theorem identidadCongelada {F : Perfil} {Y : ℕ → Indice n → ℝ} {x : Tabla n}
    (hn : 0 < n) (hy : Trayecto F n Y) (hx : Exacta x) :
    ∀ i, levanta x i - Y 0 i = (Y 1 i - Y 0 i) -
      resolvente (Y 0) (fun j => colaExp (levanta x j - Y 0 j)) i := by
  intro i
  rw [← errorResolvente hn (raizTabla hx) (hy.2 0),Pi.sub_apply]
  ring

end
end ReinasNewton
