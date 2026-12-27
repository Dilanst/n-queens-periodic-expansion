import ReinasL2.Accion

namespace ReinasL2
open ReinasOperador ReinasTaylor ReinasGanancia MeasureTheory
noncomputable section

/-- La elección sólo empaqueta como aplicación lineal continua la función
acción que ya se ha especificado en todos los vectores. -/
def operador {P : Perfil} (hp : Fisico P) : Espacio →L[ℝ] Espacio :=
  Classical.choose (lineal hp)

def LeyCoincide : Prop :=
  ∀ {P : Perfil} (hp : Fisico P), (∀ v, operador hp v = accion P v) ∧
    (∀ {M}, ControlH P M → ‖operador hp‖ ≤ 6*M)

def LeySecciones : Prop :=
  ∀ {P : Perfil} (hp : Fisico P), SeccionesL2 P (columnas P) (operador hp) Representa

def LeyUnicoVector : Prop :=
  ∀ {f u v}, Representa f u → Representa f v → u = v

def LeyUnico : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) (c : Linea → Espacio) (K : Espacio →L[ℝ] Espacio),
    SeccionesL2 P c K Representa → c = columnas P ∧ K = operador hp

def LeyConstruccion : Prop :=
  ∀ {P : Perfil}, Fisico P →
    ∃! t : (Linea → Espacio) × (Espacio →L[ℝ] Espacio), SeccionesL2 P t.1 t.2 Representa

def LeyIntegralAccion : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) {v f}, Representa f v →
    Representa (fun x => ∫ y, Hfis P y x * f y ∂tab) (operador hp v)

def LeyBilineal : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) {f g u v}, Representa f u → Representa g v →
    innerₗ Espacio (operador hp u) v = ∫ x, (∫ y, Hfis P y x * f y ∂tab) * g x ∂tab

def forma (P : Perfil) (f : Linea → ℝ) :=
    (∫ x, f x * f x ∂tab) + ∫ x, (∫ y, Hfis P y x * f y ∂tab) * f x ∂tab

def LeyForma : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) {f u}, Representa f u →
    ‖u‖^2 = (∫ x, f x * f x ∂tab) ∧
    innerₗ Espacio (u + operador hp u) u = forma P f

end
end ReinasL2
