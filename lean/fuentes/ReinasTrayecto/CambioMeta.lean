import ReinasTrayecto.SalidaMeta

namespace ReinasTrayecto
open ReinasPaso ReinasEstabilidad Finset

/-- Una oblicua que sigue viva pierde a lo sumo una casilla por cada otra familia. -/
def LeyCambio : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z z' : Posicion n} {k : Fin n} {j : ℕ} (h : t < n),
    ParcialLegal π t z → k ∈ columnas π t h z → z' = coloca π t h z k →
    2*n ≤ j → j ∈ vivas π (t+1) z' →
      tramoD π (t+1) z' j ⊆ tramoD π t z j ∧
        (tramoD π t z j \ tramoD π (t+1) z' j).card ≤ 3

end ReinasTrayecto
