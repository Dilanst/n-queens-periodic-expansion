import ReinasEquilibrio

namespace ReinasEstabilidad
open ReinasAnaliticas ReinasExistencia ReinasTaylor ReinasGanancia ReinasEnergia ReinasOperador
noncomputable section

/-- K2 (11). Basta un corte de cualquier grado positivo de una sola fila. -/
def LeyMallaOnce : Prop :=
  ∀ {u : ℕ → ℝ} {a : ℕ → ℕ → ℝ} {p : ℕ} {t : ℝ},
    1 ≤ p → Corte u a p → Plano u t →
    (∀ n, a 0 n = t) ∧ (∀ n, a 1 n = 0) ∧ ErrorO 2 (fun n => u n - t)

/-- Los árboles se permiten distintos para cada precisión. Incluso el corte
de grado cero da el mismo término constante. -/
def LeyMallaRama : Prop :=
  ∀ {F : Perfil} {u : ℕ → ℝ} {t : ℝ}, Fisico F →
    (∀ p, ReinasOperador.Rama F p u) → Plano u t →
    ErrorO 2 (fun n => u n - t) ∧
    (∀ p, ∃ a, Corte u a p) ∧
    ∀ p a, Corte u a p → (∀ n, a 0 n = t) ∧ (1 ≤ p → ∀ n, a 1 n = 0)

/-- La contribución estacionaria y la de las contracciones se estiman
por separado con la escala o(1/n). -/
def LeyJuntaPlana : Prop :=
  ∀ {a B : ℕ → ℕ → ℝ} {j : ℕ} {x y : ℝ},
    Plano (a j) x → Plano (fun n => (n:ℝ)^j * B j n) y →
    Plano (junta a B j) (x+y)

/-- K2 (12). Cualquier múltiplo común de los períodos de las entradas de
una diagonal es un período en ℤ. Las dos primeras constantes sólo necesitan
las dos primeras filas planas. La tercera identidad admite cualquier corte
cuadrático de la primera fila. -/
def TrianguloZ (R : ℕ → ℝ) (u : ℕ → ℕ → ℝ) : Prop :=
  (∃! c, SerieZ R c) ∧
  ∃ A : ℕ → ℕ → ℕ → ℝ,
    (∀ j, 1 ≤ j → ∀ p, Corte (u j) (A j) p) ∧
    (∀ j, 1 ≤ j → ∀ p a, Corte (u j) a p → ∀ i, i ≤ p → a i = A j i) ∧
    ∀ c, SerieZ R c →
      (∀ s, 1 ≤ s → (∀ n : ℕ, c s n = Diagonal A s n) ∧
        ∀ m : ℕ, (∀ i < s, ∃ p, 0 < p ∧ Periodo (A (i+1) (s-1-i)) p ∧ p ∣ m) →
          PeriodoZ (c s) m) ∧
      ∀ x y, Plano (u 1) x → Plano (u 2) y →
        (∀ z : ℤ, c 1 z = x ∧ c 2 z = y) ∧
        ErrorO 3 (fun n => R n - (x / n + y / (n:ℝ)^2)) ∧
        ∀ t, Plano (u 3) t → ∀ a, Corte (u 1) a 2 → ∀ n : ℕ, c 3 n = a 2 n + t

def LeyTrianguloZ : Prop :=
  ∀ (R : ℕ → ℝ) (u : ℕ → ℕ → ℝ), Transferencia R u → Mallas u → TrianguloZ R u

/-- Versión para el predictor. La existencia y unicidad de la serie se
obtienen antes de pedir tasas para las dos contribuciones de cada coste. -/
def LeyCoeficientesPredictor : Prop :=
  ∀ (F : Perfil) (D : OrdenMotor) (P det M₂ : ℕ → ℝ) (B T : ℕ → ℕ → ℝ) (J L b : CampoRaiz),
    Fisico F → PaquetesDeFila D →
    (∀ k : ℕ, 1 ≤ k → ∃ m : ℕ, ∀ n ≥ m, 0 < n →
      (D k n).p = inicial P det B T k n ∧
      ∀ i < k, T (i+1) n = coefStirling (i+1)/(n:ℝ)^(i+1)) →
    DatosArranque det M₂ B T J L → SumaAcotada J → SumaAcotada L → SumaAcotada b →
    (∀ j : ℕ, 1 ≤ j → ∀ p : ℕ, ReinasOperador.Rama F p (junta (estacionarios J L b) B j)) →
    let R := residuoLog Q (logPredictor P det J L b)
    (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ TrianguloZ R (junta (estacionarios J L b) B) ∧
    ∀ d τ : ℕ → ℝ,
      (∀ j, 1 ≤ j → j ≤ 2 → Plano (estacionarios J L b j) (d (j-1))) →
      (∀ j, 1 ≤ j → j ≤ 2 → Plano (fun n => (n:ℝ)^j * B j n) (τ (j+1))) →
      (∀ c, SerieZ R c → ∀ z : ℤ, c 1 z = d 0 + τ 2 ∧ c 2 z = d 1 + τ 3) ∧
      ErrorO 3 (fun n => R n - ((d 0 + τ 2) / n + (d 1 + τ 3) / (n:ℝ)^2))

end
end ReinasEstabilidad
