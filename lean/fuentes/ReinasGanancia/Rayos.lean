import ReinasGanancia.EnunciadosRayos

namespace ReinasGanancia
open Set

/-- Para pendientes distintas se orienta la diferencia para que sea
positiva. El cruce multiplicado por 12m es entero, de modo que solo
puede producirse fuera del intervalo abierto o en uno de sus extremos. -/
theorem ordenRayo : LeyOrdenRayo := by
  intro m a b u v hm limpio hu hv
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have h12 : 0 ≤ ((12*m : ℕ):ℝ) := Nat.cast_nonneg _
  have divisor (d : ℤ) (hl : 1 ≤ d) (hr : d ≤ 4) : ∃ q : ℤ, 0 < q ∧ q*d = 12 := by
    interval_cases d
    · exact ⟨12, by norm_num, by norm_num⟩
    · exact ⟨6, by norm_num, by norm_num⟩
    · exact ⟨4, by norm_num, by norm_num⟩
    · exact ⟨3, by norm_num, by norm_num⟩
  have cruce {f g : ℝ → ℝ} {i j k l : ℤ}
      (hf : ∀ x : ℝ, 2*(m:ℝ)*f x = (m:ℝ)*i*x+j)
      (hg : ∀ x : ℝ, 2*(m:ℝ)*g x = (m:ℝ)*k*x+l)
      (hl : 1 ≤ i-k) (hr : i-k ≤ 4) : Antes a b f g ∨ Antes a b g f := by
    obtain ⟨q, hq, hd⟩ := divisor (i-k) hl hr
    have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    have hd' : (q:ℝ) * ((i:ℝ)-k) = 12 := by exact_mod_cast hd
    have hp : 0 < (q:ℝ) * (2*(m:ℝ)) := by positivity
    have eq (x : ℝ) :
        (q:ℝ)*(2*(m:ℝ))*f x - (q:ℝ)*(2*(m:ℝ))*g x =
        ((12*m : ℕ):ℝ) * x - ((q*(l-j) : ℤ):ℝ) := by
      calc
        _ = (q:ℝ) * (2*(m:ℝ)*f x - 2*(m:ℝ)*g x) := by ring
        _ = ((q:ℝ)*((i:ℝ)-k))*(m:ℝ)*x - ((q*(l-j) : ℤ):ℝ) := by
          rw [hf, hg]
          push_cast
          ring
        _ = _ := by rw [hd']; push_cast; ring
    rcases limpio (q*(l-j)) with ha | hb
    · right
      intro x hx
      apply le_of_mul_le_mul_left _ hp
      apply sub_nonneg.mp
      rw [eq]
      exact sub_nonneg.mpr (ha.trans (mul_le_mul_of_nonneg_left hx.1 h12))
    · left
      intro x hx
      apply le_of_mul_le_mul_left _ hp
      apply sub_nonpos.mp
      rw [eq]
      exact sub_nonpos.mpr ((mul_le_mul_of_nonneg_left hx.2 h12).trans hb)
  obtain ⟨i,j,hi,hi',eu⟩ := hu
  obtain ⟨k,l,hk,hk',ev⟩ := hv
  rcases lt_trichotomy i k with lt | eq | gt
  · exact (cruce ev eu (by omega) (by omega)).symm
  · subst k
    have hp : 0 < 2*(m:ℝ) := by positivity
    rcases le_total (j:ℝ) (l:ℝ) with h | h
    · left
      intro x _
      apply le_of_mul_le_mul_left _ hp
      rw [eu, ev]
      exact add_le_add le_rfl h
    · right
      intro x _
      apply le_of_mul_le_mul_left _ hp
      rw [eu, ev]
      exact add_le_add le_rfl h
  · exact cruce eu ev (by omega) (by omega)

/-- La caja usa el menor valor de u en los dos extremos y el mayor de v.
La construcción sigue siendo válida si a = b o si los rayos coinciden. -/
theorem cajaRayos : LeyCajaRayos := by
  intro m a b u v hm hab h
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hp : 0 < 2*(m:ℝ) := by positivity
  have recta {f : ℝ → ℝ} (hf : Rayo m f) : ∃ s c, f = eje s c := by
    obtain ⟨i,j,_,_,he⟩ := hf
    refine ⟨(i:ℝ)/2, (j:ℝ)/(2*m), ?_⟩
    funext x
    unfold eje
    apply mul_left_cancel₀ hp.ne'
    rw [he, mul_add, mul_div_cancel₀ _ hp.ne']
    ring
  have limites {f : ℝ → ℝ} {s c : ℝ} (hf : f = eje s c) (x : ℝ) (hx : x ∈ Icc a b) :
      min (f a) (f b) ≤ f x ∧ f x ≤ max (f a) (f b) := by
    rw [hf]
    unfold eje
    rcases le_total 0 s with hs | hs
    · exact ⟨(min_le_left _ _).trans (add_le_add (mul_le_mul_of_nonneg_left hx.1 hs) le_rfl),
        (add_le_add (mul_le_mul_of_nonneg_left hx.2 hs) le_rfl).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (add_le_add (mul_le_mul_of_nonpos_left hx.2 hs) le_rfl),
        (add_le_add (mul_le_mul_of_nonpos_left hx.1 hs) le_rfl).trans (le_max_left _ _)⟩
  obtain ⟨s,c,hu⟩ := recta h.ini
  obtain ⟨t,d,hv⟩ := recta h.fin
  refine ⟨s,t,min (u a) (u b),max (v a) (v b),hab,?_,⟨c,hu⟩,⟨d,hv⟩,?_⟩
  · exact (min_le_left _ _).trans ((h.le a ⟨le_rfl, hab⟩).trans (le_max_left _ _))
  · intro x hx
    have lo := (limites hu x hx).1
    have up := (limites hv x hx).2
    exact ⟨⟨lo, (h.le x hx).trans up⟩, ⟨lo.trans (h.le x hx), up⟩⟩

theorem rayoMin : LeyRayoMin := by
  intro m a b u v hm hl hu hv
  rcases ordenRayo hm hl hu hv with h | h
  · exact ⟨u, hu, fun x hx => (min_eq_left (h x hx)).symm⟩
  · exact ⟨v, hv, fun x hx => (min_eq_right (h x hx)).symm⟩

theorem rayoMax : LeyRayoMax := by
  intro m a b u v hm hl hu hv
  rcases ordenRayo hm hl hu hv with h | h
  · exact ⟨v, hv, fun x hx => (max_eq_right (h x hx)).symm⟩
  · exact ⟨u, hu, fun x hx => (max_eq_left (h x hx)).symm⟩

end ReinasGanancia
