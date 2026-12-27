import ReinasCoste.FilasMeta

/-!
# Enunciados corregidos: las tablas físicas sólo desde un tamaño N

La hipótesis `∀ n, 0 < n → TablaFis c K n (P n)` de `FilasMeta` no la cumple ninguna familia: en
n = 1 la única casilla tiene margen uno y la diagonal principal pide a lo sumo 1 − c, con c > 0. Las leyes que
la usan son por tanto vacías. Aquí se enuncian las mismas leyes con la hipótesis desde un N (`TablasDesde`) y un
control de que esa hipótesis sí se cumple, junto con el muestreo de un perfil (`ControlTablasDesde`).

No se importa `SoporteL2` ni `MeasureTheory`.
-/

namespace ReinasCoste

open Finset Filter Topology ReinasExistencia ReinasOperador

/-- Tablas físicas con constantes c y K para todo tamaño n ≥ N. -/
def TablasDesde (c K : ℝ) (P : ∀ n, Fin n → Fin n → ℝ) : Prop :=
  ∃ N : ℕ, ∀ n : ℕ, N ≤ n → 0 < n → TablaFis c K n (P n)

/-- Como `LeyCapasAcotadas`, con las tablas físicas desde un tamaño N. -/
def LeyCapasAcotadasDesde : Prop :=
  ∀ (c K : ℝ) (P : ∀ n, Fin n → Fin n → ℝ), TablasDesde c K P →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ (M : ℕ → ℝ) (N₀ : ℕ), Summable M ∧
        (∀ S n : ℕ, N₀ ≤ n → 0 < n → |(n : ℝ) ^ D.coste.toNat *
          (valor (tableroTrunc n (P n) θ (S + 1)) D - valor (tableroTrunc n (P n) θ S) D)| ≤ M S) ∧
        ∀ n : ℕ, N₀ ≤ n → 0 < n →
          Tendsto (fun S => valor (tableroTrunc n (P n) θ S) D) atTop
            (𝓝 (valor (tableroFis n (P n)) D))

/-- Como `LeyMayoranteCampo`, con las tablas físicas desde un tamaño N. -/
def LeyMayoranteCampoDesde : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), TablasDesde c K P →
    MuestreaPerfil p P →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ (δ M : ℕ → ℝ) (N₀ : ℕ), Summable M ∧ ∀ S n : ℕ, N₀ ≤ n → 0 < n →
        (n : ℝ) * |(n : ℝ) ^ D.coste.toNat *
          (valor (tableroTrunc n (P n) θ (S + 1)) D - valor (tableroTrunc n (P n) θ S) D) - δ S| ≤ M S

/-- Como `LeyMayoranteDiadica`, con las tablas físicas desde un tamaño N. -/
def LeyMayoranteDiadicaDesde : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), TablasDesde c K P →
    MuestreaPerfil p P →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ (M : ℕ → ℝ) (N₀ : ℕ), Summable M ∧ ∀ S n : ℕ, N₀ ≤ n → 0 < n →
        (n : ℝ) * |(n : ℝ) ^ D.coste.toNat *
            (valor (tableroTrunc n (P n) θ (S + 1)) D - valor (tableroTrunc n (P n) θ S) D) -
          ((2 * n : ℕ) : ℝ) ^ D.coste.toNat *
            (valor (tableroTrunc (2 * n) (P (2 * n)) θ (S + 1)) D -
              valor (tableroTrunc (2 * n) (P (2 * n)) θ S) D)| ≤ M S

/-- Como `LeyL4Diagrama`, con las tablas físicas desde un tamaño N. -/
def LeyL4DiagramaDesde : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), TablasDesde c K P →
    MuestreaPerfil p P → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ τ : ℝ, ReinasExistencia.Plano (fun n : ℕ => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D) τ

/-- Como `LeyL4DiagramaLimite`, con las tablas físicas desde un tamaño N. -/
def LeyL4DiagramaLimiteDesde : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), TablasDesde c K P →
    MuestreaPerfil p P → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ τ : ℝ, Tendsto (fun n : ℕ => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D) atTop (𝓝 τ)

/-- Como `LeyL4`, con las tablas físicas desde un tamaño N. -/
def LeyL4Desde : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), TablasDesde c K P →
    MuestreaPerfil p P → ∀ j : ℕ, 1 ≤ j →
    ∃ (N : ℕ) (coef : Fin N → ℝ) (L : Fin N → List Diagrama) (τ : Fin N → ℝ),
      (∀ t, ∀ D ∈ L t, D.Valido ∧ D.Conexo) ∧
      (∀ t, ((L t).map fun D => D.coste.toNat).sum = j) ∧
      (∀ n : ℕ, 0 < n → (n : ℝ) ^ j * B j (tableroFis n (P n)) =
        ∑ t, coef t * ((L t).map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) ∧
      (∀ t, ReinasExistencia.Plano (fun n : ℕ => coef t *
        ((L t).map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) (τ t)) ∧
      ReinasExistencia.Plano (fun n : ℕ => (n : ℝ) ^ j * B j (tableroFis n (P n))) (∑ t, τ t)

/-- Como `LeyL4Limite`, con las tablas físicas desde un tamaño N. -/
def LeyL4LimiteDesde : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), TablasDesde c K P →
    MuestreaPerfil p P → ∀ j : ℕ, 1 ≤ j →
    ∃ (N : ℕ) (coef : Fin N → ℝ) (L : Fin N → List Diagrama) (τ : Fin N → ℝ),
      (∀ t, ∀ D ∈ L t, D.Valido ∧ D.Conexo) ∧
      (∀ t, ((L t).map fun D => D.coste.toNat).sum = j) ∧
      (∀ n : ℕ, 0 < n → (n : ℝ) ^ j * B j (tableroFis n (P n)) =
        ∑ t, coef t * ((L t).map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) ∧
      (∀ t, Tendsto (fun n : ℕ => coef t *
        ((L t).map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) atTop
          (𝓝 (τ t))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ j * B j (tableroFis n (P n))) atTop (𝓝 (∑ t, τ t))

/-- Como `LeyFilasC2`, con las tablas físicas desde un tamaño N. -/
def LeyFilasC2Desde : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), TablasDesde c K P →
    MuestreaPerfil p P →
    (∃ τ₂ : ℝ, ReinasExistencia.Plano (fun n : ℕ => (n : ℝ) ^ 1 * B 1 (tableroFis n (P n))) τ₂) ∧
      ∃ τ₃ : ℝ, Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * B 2 (tableroFis n (P n))) atTop (𝓝 τ₃)

/-- Control de no vacuidad: alguna familia de tablas cumple `TablasDesde` y muestrea un perfil lipschitziano. -/
def ControlTablasDesde : Prop :=
  ∃ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), TablasDesde c K P ∧ MuestreaPerfil p P

end ReinasCoste
