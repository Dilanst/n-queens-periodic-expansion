import ReinasTrayecto

namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasEstabilidad Finset

/-- Una fila o columna aún viva pierde a lo sumo tres casillas en una jugada. -/
def LeyCambioEje : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z z' : Posicion n} {k : Fin n} {j : ℕ} (h : t < n),
    ParcialLegal π t z → k ∈ columnas π t h z → z' = coloca π t h z k →
    j < 2*n → j ∈ vivas π (t+1) z' →
      tramoD π (t+1) z' j ⊆ tramoD π t z j ∧
        (tramoD π t z j \ tramoD π (t+1) z' j).card ≤ 3

/-- Sobre una partición fija del eje, F y G son los objetivos antes y después
de colocar la reina. La discrepancia se normaliza por el tamaño del tablero. -/
def LeyPasoEje : Prop :=
  ∀ {n t l : ℕ} {π : OrdenFila n} {z : Posicion n} {j : ℕ} {K : ℝ}
    (I : Finset ℕ → Fin l) (F G : Fin l → ℝ),
    t < n → ParcialLegal π (t+1) z → j < 2*n → j ∈ vivas π (t+1) z →
    (∑ k, |F k - G k|) ≤ K/(n:ℝ) →
    j ∈ vivas π t (restringe π t z) ∧
      (∑ k, |observaOblicua (tramoD π (t+1) z j) I n k - G k|) ≤
        (∑ k, |observaOblicua (tramoD π t (restringe π t z) j) I n k - F k|) + (K+3)/(n:ℝ)

end ReinasDiscrepancia
