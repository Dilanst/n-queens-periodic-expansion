import ReinasEquilibrio.Base
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Filter Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n m : ℕ}

/-- Fuera de la malla se asigna cero. Sólo los valores nodales entran en el criterio. -/
def tablaPerfil (x : Tabla n) : Perfil :=
  ⟨Function.extend (@medio n) (fun i => Real.exp (x.r i)) (fun _ => 0),
   Function.extend (@medio n) (fun j => Real.exp (x.c j)) (fun _ => 0),
   Function.extend (nd n) (fun k => Real.exp (x.d k)) (fun _ => 0),
   Function.extend (na n) (fun k => Real.exp (x.a k)) (fun _ => 0)⟩

def limiteNodos (C : ℝ) := Real.exp 4000 * (1+C)

def LeyNodosExactos : Prop :=
  ∀ {n : ℕ} {x : Tabla n} {C : ℝ}, 0 < n → 0 ≤ C → Exacta x →
    Saltos x.r (C/n) → Saltos x.c (C/n) → Saltos x.d (C/n) → Saltos x.a (C/n) →
    NodosPerfil n (limiteNodos C) (tablaPerfil x) ∧ Margenes n (tablaPerfil x) 0

end
end ReinasEquilibrio
