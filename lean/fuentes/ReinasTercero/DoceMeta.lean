import ReinasTercero.Comun3

/-! # Las doce parejas en dos partes que no se tocan

La parte principal son los dos cruces directos, sin hilos ni inversa: ahí está χ₃. El resto sólo ve la paridad.
Aquí van los dos enunciados y la unión, que da `ReduccionDoce` tal como está en `TerceroMeta`. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia ReinasEstabilidad
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

/-- Dos casillas e y e' en una línea de la familia F, con sus masas, y los dos cruces directos: la línea X de e
con la Y de e', y la X' de e con la Y' de e'. El factor −1/2 es el de la identidad y los dos sitios iguales. -/
def principalDoce (i : Fin 12) (n : ℕ) : ℝ :=
  let d := datosDoce i;
  (-1/2) * (1/(n:ℝ))^3 * ∑ e : Fin n × Fin n, ∑ e' : Fin n × Fin n,
    if idx d.1 e.1 e.2 = idx d.1 e'.1 e'.2 then
      tablaRaiz n e.1 e.2 * tablaRaiz n e'.1 e'.2 *
        cruceM tablaRaiz n (lineaC n d.2.1.1 e) (lineaC n d.2.1.2 e') *
        cruceM tablaRaiz n (lineaC n d.2.2.1 e) (lineaC n d.2.2.2 e') else 0

/-- La parte principal ve la paridad y además χ₃, con el aporte de cada pareja. -/
def LeyPrincipalDoce : Prop :=
  ∀ P, Fisico P → Normal P → ∀ i, Pares 3 fun n => principalDoce i n - aporte P i * chi n/(n:ℝ)^2

/-- Lo demás de cada pareja sólo ve la paridad. -/
def LeyRestoDoce : Prop := ∀ i, Pares 3 fun n => valorN 1 (doce i) n - principalDoce i n

def ReduccionPrincipalDoce : Prop := LeyParalelos → LeyMasasRegular → LeySimetria → LeyPrincipalDoce
def ReduccionRestoDoce : Prop := LeyParalelos → LeyMasasRegular → LeyHilos → LeyRestoDoce

/-- Las dos partes dan la reducción entera. -/
theorem reduccionDoceDe (h1 : ReduccionPrincipalDoce) (h2 : ReduccionRestoDoce) : ReduccionDoce := by
  intro a b c d P hP hN i
  refine ((h1 a b d P hP hN i).mas (h2 a b c i)).desde (N := 0) fun n _ => ?_
  ring

end
end ReinasTercero
#print axioms ReinasTercero.reduccionDoceDe
