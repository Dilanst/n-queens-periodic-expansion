import Puente3

/-! # Consecuencias elementales del enunciado del tercer coeficiente

Son la segunda parte de `cor:classes`: c₃ se repite cada seis, todo periodo suyo es múltiplo de
tres y, si B₂ no es cero, también de dos. En particular c₃ no es constante. -/
namespace Elemental
noncomputable section

theorem signoPar (z : ℤ) (m : ℕ) : ((-1:ℝ))^(z+2*m) = (-1)^z := by
  rw [zpow_add₀ (by norm_num),zpow_mul]
  norm_num

/-- Lo que se lee de la fórmula, para la serie del desarrollo. -/
theorem periodos (h : EnunciadoTercero) {c : ℕ → ℤ → ℝ} (hc : Desarrollo c) :
    (∀ z, c 3 (z+6) = c 3 z) ∧ ∀ m : ℕ, (∀ z, c 3 (z+m) = c 3 z) → 3 ∣ m := by
  obtain ⟨⟨f,d,s,hP⟩,c₀,_,hu,h⟩ := h
  obtain ⟨hb,K,B,hz⟩ := h f d s hP
  rw [hu c hc]
  refine ⟨fun z => ?_,fun m hm => ?_⟩
  · have e : (3:ℤ) ∣ z+6 ↔ (3:ℤ) ∣ z := by omega
    rw [hz,hz,show z+6 = z+2*(3:ℕ) by norm_num,signoPar]
    simp only [show z+2*((3:ℕ):ℤ) = z+6 by norm_num,e]
  · by_contra k
    have h2 : c₀ 3 (0+2*m) = c₀ 3 0 := by
      rw [show (0:ℤ)+2*m = 0+m+m by ring,hm,hm]
    have n2 : ¬ (3:ℤ) ∣ 0+2*m := by omega
    rw [hz,hz,signoPar,if_neg n2,if_pos (dvd_zero _)] at h2
    linarith

/-- Si B₂ no es cero, todo periodo es par, luego el mínimo es seis. -/
theorem periodoPar {c : ℕ → ℤ → ℝ} {K B b : ℝ}
    (hz : ∀ z : ℤ, c 3 z = K + B * (-1)^z + b * ((if (3:ℤ) ∣ z then 1 else 0) - 1/3)) (hB : B ≠ 0) {m : ℕ}
    (hm : ∀ z, c 3 (z+m) = c 3 z) : 2 ∣ m := by
  by_contra k
  obtain ⟨j,hj⟩ : ∃ j, m = 2*j+1 := ⟨m/2,by omega⟩
  have h3 : c 3 (3*m) = c 3 0 := by
    rw [show (3:ℤ)*m = 0+m+m+m by ring,hm,hm,hm]
  have e : ((-1:ℝ))^((3:ℤ)*m) = -1 := by
    rw [show (3:ℤ)*m = 1+2*((3*j+1:ℕ):ℤ) by rw [hj]; push_cast; ring,signoPar]; norm_num
  rw [hz,hz,e,if_pos (dvd_mul_right _ _),if_pos (dvd_zero _),zpow_zero] at h3
  exact hB (by linarith)

/-- c₃ no es constante. -/
theorem noConstante (h : EnunciadoTercero) {c : ℕ → ℤ → ℝ} (hc : Desarrollo c) : ¬ ∃ u, ∀ z, c 3 z = u := by
  rintro ⟨u,hu⟩
  have := (periodos h hc).2 1 fun z => by rw [hu,hu]
  omega

/-- La diferencia entre las clases 0 y 2 módulo seis, y entre la 3 y la 1, es b₃. -/
theorem saltos (h : EnunciadoTercero) {c : ℕ → ℤ → ℝ} (hc : Desarrollo c) {f d s : ℝ → ℝ}
    (hP : PerfilContinuo f d s) : c 3 0 - c 3 2 = b3 f d s ∧ c 3 3 - c 3 1 = b3 f d s := by
  obtain ⟨_,c₀,_,hu,h⟩ := h
  obtain ⟨_,K,B,hz⟩ := h f d s hP
  rw [hu c hc]
  constructor
  · rw [hz,hz,if_pos (by decide),if_neg (by decide)]; norm_num; ring
  · rw [hz,hz,if_pos (by decide),if_neg (by decide),show ((-1:ℝ))^(3:ℤ) = (-1)^(1:ℤ) by norm_num]; ring

end
end Elemental
#print axioms Elemental.periodos
#print axioms Elemental.saltos
#print axioms Elemental.periodoPar
