import ReinasC2Absorcion

/-!
# Existe la escala que pide `Llegada`

El exponente lam sale sólo de los radios r y R, que se fijan antes de J. Todo lo que depende de J (la cota W del
germen, el tope de las ramas) se absorbe en el campo libre `reserva`.
-/

namespace ReinasLlegadaSeis
open ReinasFibras.Hoja (Escala tope comun)
noncomputable section

/-- Exponente de los tres círculos de radios r, 1 y R. -/
def exponente (r R : ℝ) : ℝ := Real.log R / (Real.log R - Real.log r)

theorem exponentePos {r R : ℝ} (hr : 0 < r) (hr1 : r < 1) (hR : 1 < R) :
    0 < exponente r R ∧ exponente r R ≤ 1 := by
  have h1 := Real.log_pos hR
  have h2 := Real.log_neg hr hr1
  have h3 : 0 < Real.log R - Real.log r := by linarith
  exact ⟨div_pos h1 h3, (div_le_one h3).mpr (by linarith)⟩

/-- Escala con todos los parámetros elegidos y una reserva mayor que cualquier S dado. -/
theorem haceEscala {b K r R ρ : ℝ} (C W S : ℝ) (hb : 0 < b) (hK : 1 ≤ K) (hr : 0 < r) (hr' : r ≤ 1/288)
    (hR : 1 < R) (hρ : 0 ≤ ρ) (hg : R*ρ < 1) :
    ∃ a : Escala (exponente r R), a.c = b/2 ∧ a.K = K ∧ a.r = r ∧ a.R = R ∧ a.ρ = ρ ∧ a.C = C ∧ a.W = W ∧
      S ≤ a.reserva ∧ ReinasDiscos.Ancla.techo a.C a.E a.ρ + 1 + a.W ≤ a.reserva := by
  have hr1 : r < 1 := by linarith
  obtain ⟨hl,hl1⟩ := exponentePos hr hr1 hR
  have h1 := Real.log_pos hR
  have h2 := Real.log_neg hr hr1
  let δ := (1-R*ρ)/(2*(ρ+1))
  have hδ : 0 < δ := div_pos (by linarith) (by positivity)
  have hY : (R+δ)*ρ < 1 := by
    have h : δ*ρ ≤ (1-R*ρ)/2 := by
      change (1-R*ρ)/(2*(ρ+1))*ρ ≤ _
      rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    linarith [add_mul R δ ρ]
  let E := R+δ/3
  refine ⟨{ c := b/2, K := K, r := r, R := R, E := E, X := R+2*δ/3, Y := R+δ, ρ := ρ, C := C, W := W,
            T := 0, reserva := max S (ReinasDiscos.Ancla.techo C E ρ + 1 + W), hc := by positivity, hk := hK,
            hr := hr, hr0 := hr', hR := by linarith, he := by change R < R+δ/3; linarith,
            hx := by change R+δ/3 < R+2*δ/3; linarith, hy := by linarith, hρ := hρ, hg := hY, hl := hl,
            hl1 := hl1, enlace := ?_, ht := le_rfl },
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,le_max_left _ _,le_max_right _ _⟩
  rw [exponente,div_mul_cancel₀ _ (by linarith : Real.log R - Real.log r ≠ 0)]

theorem reservaTope {lam : ℝ} (a : Escala lam) (J : ℕ) : a.reserva ≤ tope a J := le_max_left _ _

/-- La escala de `Llegada`: el exponente se elige antes de J y las cinco condiciones se cumplen a la vez, con
cualquier cota W del germen y dejando sitio en el tope para cualquier constante S. -/
theorem escalaExiste {C σ b : ℝ} (hσ : σ < 1) (hb : 0 < b) :
    ∃ lam : ℝ, 0 < lam ∧ ∀ (J : ℕ) (W S : ℝ), ∃ (a : Escala lam) (d : ℕ),
      a.C = 2*C ∧ a.ρ = 1-(1-max σ 0)/2 ∧ 2*a.c ≤ b ∧
      ReinasDiscos.Ancla.techo a.C a.E a.ρ + 1 + a.W ≤ tope a J ∧ 2 ≤ a.R^d ∧
      a.W = W ∧ S ≤ comun a J := by
  let ρ := 1-(1-max σ 0)/2
  have hσ' : max σ 0 < 1 := max_lt hσ one_pos
  have h0 : 0 ≤ max σ 0 := le_max_right _ _
  have hρ : 0 < ρ := by change 0 < 1-(1-max σ 0)/2; linarith
  have hρ1 : ρ < 1 := by change 1-(1-max σ 0)/2 < 1; linarith
  let R := 1 + (1-ρ)
  have hR : 1 < R := by change 1 < 1+(1-ρ); linarith
  have hg : R*ρ < 1 := by change (1+(1-ρ))*ρ < 1; nlinarith
  refine ⟨exponente (1/288) R,(exponentePos (by norm_num) (by norm_num) hR).1,?_⟩
  intro J W S
  obtain ⟨a,h1,_,_,h4,h5,h6,h7,h8,h9⟩ := haceEscala (K:=1) (2*C) W (max S 0) hb le_rfl
    (by norm_num : (0:ℝ) < 1/288) le_rfl hR hρ.le hg
  obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt 2 hR
  have ht := reservaTope a J
  refine ⟨a,d,h6,h5,by rw [h1]; linarith,h9.trans ht,by rw [h4]; exact hd.le,h7,?_⟩
  have := le_max_left S 0
  have := le_max_right S 0
  change S ≤ 2*tope a J
  linarith

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.escalaExiste
