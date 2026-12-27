import ReinasMarca.Enlace
import ReinasMarca.Ciclos

namespace ReinasMarca
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
open ReinasCorrespondencia ReinasExtraccion ReinasRecorte ReinasInserta ReinasOperador

/-- Puente local para una máscara de cualquiera de las dos transferencias.
    La recurrencia, la paridad y el valor de T₀ en grado cero no se suministran como datos. -/
theorem datosPorMarca {s J n : ℕ} {K b ρ B r : ℝ} {U : Atomos}
    {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}
    (M : Motor s K) (hs : 0 < s) (hb : b*(n:ℝ) ≤ (s:ℝ))
    (hn : ordenInsercion J n ≤ s) (H : FondoAxial U L R C s)
    (ho : OrigenPlano U L R C s x) (hv : ∀ e ∈ U, e.Nonempty)
    (hd : Disco U L x s ρ B) (hc : 32*r*baseDisco ρ B ≤ 1)
    (W : RedesFisicas M U L R C x r (ordenInsercion J n)
      (gradoAux (ordenInsercion J n) J))
    (h0 : P 0 = logPlano s)
    (hp : ∀ a < ordenInsercion J n, ((2*r)^(a+1)) •
        coefGermen (relativo P (accion U x)) a = logCampo M J a) :
    DatosRed U L x P r b K J n :=
  datosConstruidos M hs hb hn H ho hv hd hc (porRedes M H hv hd.analitica W h0 hp)

end
end ReinasMarca
