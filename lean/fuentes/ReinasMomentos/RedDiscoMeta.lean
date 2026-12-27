import ReinasMomentos.Comparacion
import ReinasMomentos.DiscoMargen
import ReinasMomentos.BandasFisica
namespace ReinasMomentos
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasNewton Finset Filter Topology
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000
variable {n : ℕ}
open ReinasOperador ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas

variable {ι : ℕ → Type} {β : Type}

/-- Un único vector holomorfo por malla, elegido antes de escoger la red. -/
def Familia (X : ∀ n, Tabla n) (V : ∀ n, ℂ → Indice n → ℂ) : Prop :=
  ∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ V n 0 = 0 ∧
    (∀ t, ‖t‖ ≤ radioT bajo alto →
      bolaC (radioC bajo alto) (V n t) ∧ CampoC (levanta (X n)) t (V n t) ∧
      ∀ i, ‖masaC (levanta (X n)) (V n t) i‖ ≤ 2*alto) ∧
    (∀ i, AnalyticOnNhd ℂ (fun t => V n t i) discoP ∧
      AnalyticOnNhd ℂ (fun t => masaC (levanta (X n)) (V n t) i) discoP)

def productoC (X : ∀ n, Tabla n) (V : ∀ n, ℂ → Indice n → ℂ)
    (S : ∀ n, Finset (ι n)) (d : ℕ) (s : Finset β) (w : ∀ n, ι n → ℝ)
    (e : ∀ n, ι n → β → Indice n) (n : ℕ) (t : ℂ) : ℂ :=
  (∑ i ∈ S n, (w n i : ℂ) * ∏ j ∈ s, masaC (levanta (X n)) (V n t) (e n i j)) / (n:ℂ)^d

def LeyRadioRed : Prop :=
  ∀ {F : Perfil} {Y : Caminos} {X : ∀ n, Tabla n} {V}, Familia X V →
    ∀ {ι : ℕ → Type} {β : Type} {S : ∀ n, Finset (ι n)} {d : ℕ} {w : ∀ n, ι n → ℝ},
    DatosProducto F Y S d w → ∀ (s : Finset β) (e : ∀ n, ι n → β → Indice n),
    let c := campoCauchy margenCauchy (productoC X V S d s w e)
    RadioUniforme c ∧ SumaAcotada c

/-- Se eligen una sola vez la rama holomorfa, el perfil y la trayectoria.
El producto cuadrático sigue exactamente la misma rama para todos los grados. -/
def LeyDiscoTablero : Prop :=
  ∃ (F : Perfil) (Y : Caminos) (X : ∀ n, Tabla n) (V : ∀ n, ℂ → Indice n → ℂ),
    Fisico F ∧ Normal F ∧ valida F Y ∧ Familia X V ∧
    (∀ n ≥ 128, ∀ i, HasDerivAt (fun t => potencialC (levanta (X n)) (V n t) i)
      (respuestaDos X n i : ℂ) 0) ∧
    (∀ n ≥ 128, ∀ t, ‖t‖ ≤ radioT bajo alto → ∀ i,
      let p := masaC (levanta (X n)) (V n t) i
      1/2 ≤ ‖1 - t*p‖ ∧ 1/2 ≤ ‖1 - 4*t*p‖) ∧
    let e := fun (n : ℕ) (z : Fin n × Fin n) (_ : Bool) => (Sum.inl z : Indice n)
    let c := campoCauchy margenCauchy (productoC X V casillasDobles 2 parDoble pesoDoble e)
    RadioUniforme c ∧ SumaAcotada c ∧
      ∀ n ≥ 128, (productoC X V casillasDobles 2 parDoble pesoDoble e n 0).re = masaFisicaDos X n

def LeyCruzCirculo : Prop :=
  ∀ {F : Perfil} {X : ∀ n, Tabla n} {Y : Caminos} {g : ∀ n, ℂ → Indice n → ℂ},
    Fisico F → Normal F →
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto F n (Y n)) →
    PruebaEnCirculo X g → ∀ {I J M}, CruzFisica F I J M →
    ∀ {A L R}, PartidaS I (1/2) A L R → TrozosS J →
    ∃ t, Area 0 1 J t ∧ ∀ b : ℕ → ℕ → ℝ, Ciclica (b 0) → Ciclica (b 1) →
      let c := dosTerminos (dosTerminos (mitadCoef L R) (coefS t 0)) b
      (Corte (masaFisicaDos X) c 3 ↔ Corte (observaDos Y (primeraPrueba g)) b 1) ∧
      (∀ n, c 2 n = precioMitad L R n + t + b 0 n) ∧ (∀ n, c 3 n = b 1 n)

end
end ReinasMomentos
