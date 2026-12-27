import ReinasMomentos.Bandas
namespace ReinasMomentos
open ReinasEnergia ReinasTaylor ReinasExistencia ReinasNewton Finset ReinasGanancia ReinasEstabilidad
noncomputable section
set_option maxHeartbeats 1800000

/-- La contribución en 1/2 depende de si el centro de una celda toca la pared.
Si se juntan las dos derivadas, la corrección deja de distinguir las clases. -/
def precioMitad (L R : Campos) (n : ℕ) : ℝ :=
  (L 2 0 - R 2 1)/24 +
  (L 2 (1/2) - R 2 (1/2)) * (if n%2 = 0 then -1/24 else 1/12)

def mitadCoef (L R : Campos) (s n : ℕ) : ℝ :=
  if s = 0 then areaPartida (1/2) L R else if s = 2 then precioMitad L R n else 0

def LeyMitadCruz : Prop :=
  ∀ {f A L R}, PartidaS f (1/2) A L R →
    (∀ n : ℕ, 0 < n →
      |centroS f n - (areaPartida (1/2) L R + precioMitad L R n / (n:ℝ)^2)| ≤
        8*A/(n:ℝ)^4) ∧ Corte (centroS f) (mitadCoef L R) 3

def LeyParCruz : Prop :=
  ∀ {P : Perfil} {Y : Caminos}, Fisico P → Normal P →
    (∀ n ≥ 128, Trayecto P n (Y n)) → ∀ {I J M}, CruzFisica P I J M →
    ∀ {A L R}, PartidaS I (1/2) A L R → TrozosS J →
    ∃ t, Area 0 1 J t ∧
      Corte (masaInicialDos Y) (dosTerminos (mitadCoef L R) (coefS t 0)) 3 ∧
      (∀ n, dosTerminos (mitadCoef L R) (coefS t 0) 2 n = precioMitad L R n + t) ∧
      (∀ n, dosTerminos (mitadCoef L R) (coefS t 0) 3 n = 0)

end
end ReinasMomentos
