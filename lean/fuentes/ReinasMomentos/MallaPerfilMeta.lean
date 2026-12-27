import ReinasMomentos.MallaAlta
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset
noncomputable section
set_option maxHeartbeats 950000

open ReinasGanancia ReinasEstabilidad

/-- Cada factor puede tener una sección afín racional diferente. El factor
suave exterior a admite signo. Se permite repetir secciones. -/
def LeySeccionesS : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ {β : Type} (s : Finset β) (L : β → Seccion)
    (g : Malla) (a : ℝ → ℝ) (p : ℕ) (A : ℝ),
    (∀ j ∈ s, RacionalL (L j) ∧ EnTablero g (L j)) →
    Suave g.iz g.de (p+1) A a →
    Piezas p (g.suma (fun x => a x * ∏ j ∈ s, densidad P (L j) x))

/-- Productos de pesos iniciales sobre una coordenada libre de centros.
La hipótesis de incidencia se expresa directamente sobre los índices físicos. -/
def LeyInicialS : Prop :=
  ∀ {P : Perfil} {Y : Caminos}, Fisico P → Normal P →
    ∀ {β : Type} (s : Finset β) (L : β → Seccion) (a : ℝ → ℝ)
      (e : ∀ n, Fin n → β → Fin n × Fin n),
    (∀ j ∈ s, RacionalL (L j) ∧ EnTablero centrosClase (L j)) →
    (∀ p : ℕ, ∃ A, Suave 0 1 (p+1) A a) →
    (∃ N, ∀ n ≥ N, 0 < n → Trayecto P n (Y n) ∧
      ∀ i : Fin n, ∀ j ∈ s,
        medio (e n i j).1 = (L j).sx * medio i + (L j).tx ∧
        medio (e n i j).2 = (L j).sy * medio i + (L j).ty) →
    let u := momentoProducto (fun _ => univ) 1 s (fun _ i => a (medio i)) e Y (fun _ => 1) 0
    ∃ A, ∀ p, Corte u A p ∧ ReinasOperador.Rama P p u

end
end ReinasMomentos

