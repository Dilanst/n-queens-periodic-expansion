import ReinasRecorte.Empalme
import ReinasRecorte.Longitud
import ReinasRecorte.Puertos

namespace ReinasRecorte
open ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Un único soporte en grados y costes, antes de sumar o tomar normas. -/
def SoporteAbierto (N : ℕ) (T : ℕ → Serie2) : Prop :=
  ∀ a < N, ∀ j g, T j (a+1) g ≠ 0 → g ≤ a+1+5*j ∧ j ≤ a+1+3*g

def descarte (N J : ℕ) (T : ℕ → Serie2) (i a : ℕ) : ℂ :=
  ∑ g ∈ range (gradoAux N J + 1), T (J+1+i) (a+1) g

/-- Las dos sumas infinitas que aparecen a continuación tienen soporte finito
    por separado. No se permutan dos series infinitas. -/
theorem parteRectangulo {N J a : ℕ} {T : ℕ → Serie2}
    (ha : a < N) (ht : SoporteAbierto N T) :
    (∑ g ∈ range (gradoAux N J+1), ∑' j, T j (a+1) g) =
      (∑ j ∈ range (J+1), ∑' g, T j (a+1) g) +
        ∑ i ∈ range (costeMax N J-J), descarte N J T i a := by
  have h₁ (g : ℕ) (hg : g ∈ range (gradoAux N J+1)) :
      (∑' j, T j (a+1) g) = ∑ j ∈ range (costeMax N J+1), T j (a+1) g := by
    apply tsum_eq_sum
    intro j hj
    by_contra hn
    have hh := (ht a ha j g hn).2
    rw [mem_range] at hg hj
    unfold gradoAux at hg
    unfold costeMax at hj
    omega
  have h₂ (j : ℕ) (hj : j ∈ range (J+1)) :
      (∑' g, T j (a+1) g) = ∑ g ∈ range (gradoAux N J+1), T j (a+1) g := by
    apply tsum_eq_sum
    intro g hg
    by_contra hn
    have hh := (ht a ha j g hn).1
    rw [mem_range] at hg hj
    unfold gradoAux at hg
    omega
  rw [sum_congr rfl h₁, sum_congr rfl h₂, sum_comm]
  have hj : costeMax N J+1 = J+1 + (costeMax N J-J) := by unfold costeMax; omega
  rw [hj, sum_range_add]
  rfl

/-- Criterio local. Los costes positivos parten de cada diagrama por separado.
    El coste cero y la parte estacionaria conservan la misma convención en las
    dos lecturas. -/
theorem aperturaDesdeRedes {Z P L : ℂ → ℂ} {r b C D : ℝ} {J n s : ℕ}
    (W : ℕ → Palabras) (U V : ℕ → Serie2)
    (hb : b*(n:ℝ) ≤ s) (hs : 0 < s) (hN : ordenInsercion J n ≤ s)
    (hr : 0 ≤ r) (hC : 0 ≤ C) (hD : 0 ≤ D) (hc : 32*r*D ≤ 1)
    (hl : AnalyticAt ℂ L 0) (h0 : Complex.exp (P 0) = Z 0)
    (hw : ∀ a < ordenInsercion J n, PorLongitud (W a) a s r D)
    (hu : ∀ j, 0 < j → j ≤ costeMax (ordenInsercion J n) J →
      Asignaciones (ordenInsercion J n) (gradoAux (ordenInsercion J n) J) j C s (U j) ∧
      Asignaciones (ordenInsercion J n) (gradoAux (ordenInsercion J n) J) j C s (V j))
    (ht : SoporteAbierto (ordenInsercion J n) (marca U V))
    (hF : ∀ a < ordenInsercion J n,
       ((2*r)^(a+1)) • coefGermen (desfase Z L) a = valorTorres (W a) s)
    (hDg : ∀ a < ordenInsercion J n, ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ((1/(s:ℝ))^g) • tablaIns (W a) g = ∑' j, marca U V j (a+1) g)
    (hP : ∀ a < ordenInsercion J n, ((2*r)^(a+1)) • coefGermen (relativo P L) a =
       ∑ j ∈ range (J+1), ∑' g, marca U V j (a+1) g) :
    Apertura Z P r b (baseDiagramas*C) J n := by
  let N := ordenInsercion J n
  refine ⟨s,L,W,descarte N J (marca U V),hb,hs,hN,hl,h0,
    fun a ha => pagaLog hr hD hc (hw a ha),?_,hF,?_⟩
  · exact desdeAsignaciones hC (by positivity) U V hu (fun _ _ _ _ => rfl)
  · intro a ha
    rw [hP a ha]
    exact (Finset.sum_congr rfl fun g hg => hDg a ha g
      (Nat.le_of_lt_succ (mem_range.mp hg))).trans (parteRectangulo ha ht)

end
end ReinasRecorte
