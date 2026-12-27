import ReinasEstabilidad.Base
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

def dif (x y : Tabla n) : Tabla n :=
 ⟨fun i => x.r i - y.r i, fun j => x.c j - y.c j,
  fun k => x.d k - y.d k, fun k => x.a k - y.a k⟩

def tasa (L U : ℝ) := (1 + 1000*U/L)/L

def Maximo (t : Tabla n) (b : ℝ) : Prop :=
  (∀ i, |t.r i| ≤ b) ∧ (∀ i, |t.c i| ≤ b) ∧
  (∀ k, |t.d k| ≤ b) ∧ (∀ k, |t.a k| ≤ b)

def LeyBalance : Prop :=
  ∀ {n : ℕ} {x y : Tabla n} {L U ε η : ℝ}, 0 < L →
   Banda x L U → Banda y L U → ErrorTabla x ε → ErrorTabla y η →
   carga (dif x y) ≤ (n:ℝ)*((ε+η)/L)*norma (dif x y)

def LeyMax : Prop :=
  ∀ {n : ℕ} {x y : Tabla n} {L U ε η : ℝ}, 0 < n → 0 < L → 0 < U →
   Banda x L U → Banda y L U → ErrorTabla x ε → ErrorTabla y η →
   norma (dif x y) ≤ 1000*(n:ℝ)*((ε+η)/L) →
   Maximo (dif x y) (tasa L U * (ε+η))

def LeyEstabilidad : Prop :=
 ∀ {n : ℕ} {x y : Tabla n} {L U ε η : ℝ}, 0 < n → 0 < L → 0 < U → 0 ≤ ε → 0 ≤ η →
   Banda x L U → Banda y L U → ErrorTabla x ε → ErrorTabla y η →
   x.r = x.c → y.r = y.c →
   Maximo (dif x y) (tasa L U * (ε+η)) ∧
   (∀ i j, |p x i j - p y i j| ≤ 4*U*tasa L U*(ε+η))

end
end ReinasEstabilidad
