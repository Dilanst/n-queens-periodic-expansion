import ReinasLeyHC2.LeyMeta

namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
open ReinasTrayecto ReinasEstabilidad ReinasPaso ReinasDiscrepancia
variable {n J : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

/-- La información observada incluye la altura de parada, las columnas elegidas
y la lista ordenada de filas hasta esa altura. El resto del orden queda oculto. -/
abbrev Vista (n : ℕ) := Historia n × (Fin n → Option (Fin n))
abbrev Oculto (n : ℕ) := Σ _ : OrdenFila n, Historia n

def vista (π : OrdenFila n) (a : Historia n) : Vista n :=
  (a, fun i => if i.val < a.1 then some (π i) else none)

def tablero (X : Proceso n) (b ρ : ℝ) : Niveles (Oculto n) (Vista n) where
  nivel t := (univ : Finset (OrdenFila n)).sigma fun π => tramoReal π ((para X b ρ).F π) t
  peso y := (probRuta y.1 (rutaPeso X y.1) y.2).toNNReal / Fintype.card (OrdenFila n)
  leer y := vista y.1 y.2
  padre t y := ⟨y.1, prevReal y.1 t y.2⟩
  raiz := ((0,id),fun _ => none)

def malaVista (X : Proceso n) (b ρ : ℝ) (v : Vista n) : Prop :=
  ¬ ∃ π : OrdenFila n, vista π v.1 = v ∧ bueno (para X b ρ) π v.1

def fallaRuta (X : Proceso n) (b ρ : ℝ) (l : List (Vista n)) : Prop :=
  malaVista X b ρ (ultimoHC (tablero X b ρ).raiz l)

def LeyVista : Prop :=
  ∀ {n : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ : ℝ}, X.desvio = totalTC D →
    ∀ π a, malaVista X b ρ (vista π a) ↔ ¬ bueno (para X b ρ) π a

def LeyTablero : Prop :=
  ∀ {n J : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}, 0 < ρ → Zona X J b ρ C c γ U →
    Coherente (tablero X b ρ) (parada b n)

def LeyMasaHC : Prop :=
  ∀ {n J : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ C c γ U : ℝ},
    X.desvio = totalTC D → 0 < ρ → Zona X J b ρ C c γ U →
    let L := tablero X b ρ
    masaMala (para X b ρ) (rutaPeso X) =
      (avg masas (rutas (nucleo L) 0 (parada b n) L.raiz) (mark masas (fallaRuta X b ρ))).val

end
end ReinasLeyHC2
