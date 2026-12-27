import ReinasPaso.Base
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n : ℕ}
abbrev Historia (n : ℕ) := ℕ × Posicion n
abbrev Freno (n : ℕ) := ℕ → Posicion n → Prop

def sinSalida (σ : OrdenFila n) (F : Freno n) (k : ℕ) (z : Posicion n) : Prop :=
  ∀ j < k, ¬F j (restringe σ j z)

def tramoReal (σ : OrdenFila n) (F : Freno n) (t : ℕ) : Finset (Historia n) :=
  ((range (t+1)).product (univ : Finset (Posicion n))).filter
    (fun a => ParcialLegal σ a.1 a.2 ∧ sinSalida σ F a.1 a.2 ∧ (a.1 = t ∨ F a.1 a.2))

def prevReal (σ : OrdenFila n) (t : ℕ) (a : Historia n) : Historia n :=
  if a.1 ≤ t then a else (t,restringe σ t a.2)

def saleEn (σ : OrdenFila n) (F : Freno n) (T : ℕ) (x : OrdenFila n) (t : ℕ) :=
  t = T ∨ F t (leeRuta σ t x)

def instante (σ : OrdenFila n) (F : Freno n) (T : ℕ) (x : OrdenFila n) :=
  Nat.find (show ∃ t, saleEn σ F T x t from ⟨T,Or.inl rfl⟩)

def etiqueta (σ : OrdenFila n) (F : Freno n) (T : ℕ) (x : OrdenFila n) : Historia n :=
  (instante σ F T x,leeRuta σ (instante σ F T x) x)

def valorParado (p : ℝ) (P : ℕ → Posicion n → ℝ) (a : Historia n) :=
  potencialRuta p P a.1 a.2

def sigueHijos (σ : OrdenFila n) (t : ℕ) (z : Posicion n) :=
  (nivel σ (fun _ _ => True) (t+1)).filter fun y => restringe σ t y = z

def hijosReales (σ : OrdenFila n) (F : Freno n) (t : ℕ) (a : Historia n) :=
  (tramoReal σ F (t+1)).filter fun y => prevReal σ t y = a

def LeySalida : Prop :=
  ∀ {n : ℕ} (σ : OrdenFila n) (F : Freno n) (T : ℕ),
    (∀ x, Legal x → etiqueta σ F T x ∈ tramoReal σ F T) ∧
    (∀ a ∈ tramoReal σ F T, ∀ x, etiqueta σ F T x = a ↔
      ∀ i ∈ filasRuta σ a.1, x i = a.2 i) ∧
    (∀ t : ℕ, ∀ y ∈ tramoReal σ F (t+1), prevReal σ t y ∈ tramoReal σ F t) ∧
    tramoReal σ F 0 = {(0,id)}

def LeyBifurca : Prop :=
  ∀ {n : ℕ} (σ : OrdenFila n) (F : Freno n) (t : ℕ) (a : Historia n),
    a ∈ tramoReal σ F t →
    (F a.1 a.2 → hijosReales σ F t a = {a}) ∧
    (¬ F a.1 a.2 → a.1 = t ∧ hijosReales σ F t a =
      (sigueHijos σ t a.2).image (fun z => (t+1,z)))

end
end ReinasPaso
