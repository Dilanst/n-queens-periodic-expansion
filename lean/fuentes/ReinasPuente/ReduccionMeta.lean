import ReinasConjunto.CierreC2Meta
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- El punto de Poisson que hace falta en la identificación de tableros
está en la raíz. En este enunciado no se presupone una familia analítica. -/
def LeyPuntoEnRaiz : Prop :=
  ∀ᶠ n : ℕ in atTop, ∃ q, EsPunto n (raiz n) 0 q

def sumaFis (j n : ℕ) := ReinasCoste.B j (Tfis Λlazos n)

/-- En orden dos bastan dos identidades escalares para el fondo, junto
con la homogeneidad de todos los grados usados por el recorte. -/
def FondoDos : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ i < 2, torresB (i+1) n = coefStirling (i+1) / (n:ℝ)^(i+1)

def LeyPasoAlObjetivo : Prop :=
  LeyCotaLazos Λlazos → LeyTasasFisicas → LeySalidaFis Λlazos →
  LeyInterfazLazos → LeyTorresHomogeneasLazos → FondoDos → LeyExtrasLazos →
  LeyTablasRaiz → LeyRaizEnLazos → LeyOrigenFilaFisica → LeyRestosFisicos →
  LeyFilasEstacionarias → ObjetivoFinal
end
end ReinasPuente
