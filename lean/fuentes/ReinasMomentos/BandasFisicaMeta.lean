import ReinasMomentos.BandasPar
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset ReinasGanancia ReinasEstabilidad
noncomputable section
set_option maxHeartbeats 1800000

open ReinasEquilibrio ReinasAnaliticas

/-- Una única lectura de Gram es el dato que queda tras las dos paredes de la
malla inicial. b es cualquier candidato periódico a esta lectura. -/
def LeyCruzCompleta : Prop :=
  ∀ {P : Perfil} {X : ∀ n, Tabla n} {Y : Caminos},
    Fisico P → Normal P →
    (∀ n ≥ 128, Exacta (X n) ∧ (X n).r = (X n).c ∧ Trayecto P n (Y n)) →
    ∀ {I J M}, CruzFisica P I J M →
    ∀ {A L R}, PartidaS I (1/2) A L R → TrozosS J →
    ∃ t, Area 0 1 J t ∧ ∀ b : ℕ → ℕ → ℝ, Ciclica (b 0) → Ciclica (b 1) →
      let c := dosTerminos (dosTerminos (mitadCoef L R) (coefS t 0)) b
      (Corte (masaFisicaDos X) c 3 ↔ Corte (observaDos Y (respuestaDos X)) b 1) ∧
      (∀ n, c 0 n = areaPartida (1/2) L R) ∧
      (∀ n, c 1 n = 0) ∧
      (∀ n, c 2 n = precioMitad L R n + t + b 0 n) ∧
      (∀ n, c 3 n = b 1 n)

def LeySaltoMitad : Prop :=
  ∀ L R : Campos, Periodo (precioMitad L R) 2 ∧
    (Periodo (precioMitad L R) 1 ↔ L 2 (1/2) = R 2 (1/2)) ∧
    (∀ y C, areaTres y y L C R = areaPartida y L R ∧
      bordeTres y y L C R = bordePartido y L R)

end
end ReinasMomentos
