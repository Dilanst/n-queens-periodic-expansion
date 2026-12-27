import ReinasNewton.FirmeMeta

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
variable {n : ℕ}

def rho (w : Indice n → ℝ) (i : Fin n) : ℝ :=
  1 - (∑ j, w (.inl (i,j))) / n

def kappa (w : Indice n → ℝ) (j : Fin n) : ℝ :=
  1 - (∑ i, w (.inl (i,j))) / n

def mediaRho (w : Indice n → ℝ) := (∑ i, rho w i) / n

/-- La media se resta una sola vez para corregir a la vez ambos márgenes. -/
def fuenteCelda (w : Indice n → ℝ) (z : Fin n × Fin n) : ℝ :=
  rho w z.1 + kappa w z.2 - mediaRho w

/-- Una etiqueta sin casillas conserva su propia vacante. -/
def fuenteOblicua (w : Indice n → ℝ) (F : Eti n) (k : Fin (2*n)) (v : ℝ) : ℝ :=
  1 - v - (∑ z ∈ sitio F k, (w (.inl z) + fuenteCelda w z)) / n

def fuente (w : Indice n → ℝ) : Indice n → ℝ :=
  Sum.elim (fuenteCelda w) (Sum.elim
    (fun k => fuenteOblicua w idD k (w (.inr (.inl k))))
    (fun k => fuenteOblicua w idA k (w (.inr (.inr k)))))

def LeyFuenteGram : Prop :=
  ∀ {n : ℕ} {y s : Indice n → ℝ}, 0 < n → y ∈ espacioNewton n →
    (PasoNewton (espacioNewton n) (masas n) (blancoNewton n) y s ↔
      let w := fun i => Real.exp (y i)
      GramFirme w (fuente w) (s-y))

def LeyFuentePaso : Prop :=
  ∀ {n : ℕ} {F : Perfil} {Y : ℕ → Indice n → ℝ}, 0 < n → Trayecto F n Y →
    ∀ k : ℕ, let w := fun i => Real.exp (Y k i)
    GramFirme w (fuente w) (Y (k+1) - Y k)

def LeyFuenteInicial : Prop :=
  ∀ {n : ℕ} {F : Perfil} {Y : ℕ → Indice n → ℝ}, 0 < n → Trayecto F n Y →
    let w := fun i => Real.exp (Y 0 i)
    GramFirme w (fuente w) (Y 1 - Y 0)

/-- La cota depende sólo de la precisión de los cuatro márgenes. -/
def LeyFuenteTabla : Prop :=
  ∀ {n : ℕ} {y : Tabla n} {ε : ℝ}, 0 < n → 0 ≤ ε → ErrorTabla y ε →
    ∀ i, |fuente (fun j => Real.exp (levanta y j)) i| ≤ 4*ε

def LeyFuenteFisica : Prop :=
  ∀ {F : Perfil}, Fisico F → Normal F →
    ∃ L U C : ℝ, 0 < L ∧ 0 < U ∧ 0 ≤ C ∧
    ∀ (n : ℕ), 0 < n → ∀ Y, Trayecto F n Y →
      let w := fun i => Real.exp (Y 0 i)
      GramFirme w (fuente w) (Y 1 - Y 0) ∧
      ∀ i, w i ∈ Set.Icc L U ∧ |fuente w i| ≤ C/(n:ℝ)^2 ∧
        |Y 1 i - Y 0 i| ≤ 8*tasa L U*C/(n:ℝ)^2

end
end ReinasNewton
