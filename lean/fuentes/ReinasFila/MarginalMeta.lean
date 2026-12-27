import ReinasFila.EjeMeta
namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}


abbrev Seleccion (D : DatosTC n) := Bool × Fin D.p → Bool

def signo (D : DatosTC n) (s : Seleccion D) (i : Bool × Fin D.p) : ℝ := if s i then 1 else -1

def centro (D : DatosTC n) (s : Seleccion D) (k : Fin 2) : ℝ :=
  ∑ i, signo D s i * D.N.w i k

def ejeFirmado (D : DatosTC n) (s : Seleccion D) : Vista n → ℝ :=
  desvEje (fun r => signo D s (D.eje r.val)) (fun k => signo D s (D.eje (n+k.val)))
    (centro D s 1) (centro D s 0)

def LeyEncierra : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n),
    (∀ s, |ejeFirmado D s (vista π (t,z))| ≤ marginal D π t z) ∧
    ∃ s, ejeFirmado D s (vista π (t,z)) = marginal D π t z

def LeySaltoMarginal : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) (s : Seleccion D) (π : OrdenFila n), t < n →
    ∀ (z : Posicion n) (r k : Fin n), r ∈ (filasRuta π t)ᶜ → k ∈ columnasDe π t z r →
      |cambio (ejeFirmado D s) (vista π (t,z)) (inserta π t z r k)| ≤ 4

def LeyMediaMarginal : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {X : Proceso n} {C c γ : ℝ},
    t < n → Perfil π t z (X.masas π t z) C c γ →
    ∀ (D : DatosTC n) (s : Seleccion D),
      (∑ r ∈ (filasRuta π t)ᶜ, fila X π t z
        (cambio (ejeFirmado D s) (vista π (t,z))) r) =
        -(n:ℝ) * (ejeFirmado D s (vista π (t,z)) + centro D s 0)

def LeyCotaMarginal : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {X : Proceso n} {C c γ b : ℝ},
    0 < b → t < parada b n → Perfil π t z (X.masas π t z) C c γ →
    ∀ (D : DatosTC n), (∀ i, D.N.w i 0 = 0) → ∀ s,
      |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z
        (cambio (ejeFirmado D s) (vista π (t,z))) r| ≤
        ((n-t : ℕ) : ℝ) * ((1/b) * marginal D π t z)
end
end ReinasFila
