import ReinasMascara.MarcoMetaV2
import ReinasMascara.AxialMeta
import ReinasMascara.GeometriaMeta
namespace ReinasMascara
open ReinasPaso Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {m n r s : ℕ}

def axialDe (q : Fin s → ℝ) (π : Fin s → Option (Fin m × Fin m)) (i j : Fin m) :=
  ∑ t, if π t = some (i,j) then q t else 0

/-- Sólo antecesor. m ejes vivos de cada tipo, etiquetas originales y matriz de casillas. -/
structure Padre (m n : ℕ) (a : Fin s → Finset (Fin r)) (q : Fin s → ℝ)
    (z : Fin r → ℝ) (O : Finset (Fin r)) (C b c γ : ℝ) : Prop where
  tam : b*(n:ℝ) ≤ m
  aridad : ∀ t, (a t).card = 1 ∨ (a t).card = 4
  lineas : ∃ L : Fin r → ℕ, Function.Injective L ∧
    (∀ t, (a t).card ≤ 1 ∨ ∃ i j : Fin n, (a t).image L = cuatro i j) ∧
    (∀ t u, ∀ i j : Fin n, (a t).image L = cuatro i j → (a u).image L = cuatro i j → t = u)
  pos : ∀ t, 0 < q t
  eq : equilibrioEn a univ q univ
  dif : ∀ t, (a t).card = 4 → q t ≤ C/(m:ℝ)
  vac : ∀ j ∈ O, ∃ t, a t = {j} ∧ c ≤ q t
  bethe : ∃ w : Fin r → ℝ, ∀ i, semilla a q i = Real.exp (lectura a w i)
  ejes : ∃ (F G : Fin m → Fin r) (π : Fin s → Option (Fin m × Fin m)),
    Function.Injective F ∧ Function.Injective G ∧
    Disjoint (univ.image F) (univ.image G) ∧ Oᶜ = univ.image F ∪ univ.image G ∧
    (∀ i, z (F i) = 1) ∧ (∀ i, z (G i) = -1) ∧ (∀ j ∈ O, z j = 0) ∧
    (∀ t, a t ∩ Oᶜ = match π t with
       | none => ∅
       | some (i,j) => {F i,G j}) ∧
    segunda (axialDe q π) γ

def LeyPuente : Prop :=
  ∀ {m n r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ}
    {z : Fin r → ℝ} {O : Finset (Fin r)} {C b c γ : ℝ},
    0 < n → 0 < C → 0 < b → 0 < γ → γ ≤ 1 →
    Padre m n a q z O C b c γ → Regular a q z O ((C/b)/(n:ℝ)) c γ

end
end ReinasMascara
