import ReinasTercero.FormaEnlaces
import ReinasTercero.FormaCuatro

/-! # `LeyForma`

Las raíces de un diagrama de coste uno con sitios: una, dos libres, dos en una línea, o los cuatro vértices de
un rombo o de un cuadrado. -/
namespace ReinasTercero
open ReinasCoste ReinasCoste.Diagrama

/-- Todo diagrama válido y conexo de coste uno con sitios tiene una de las formas de `Forma`. -/
theorem leyForma : LeyForma := by
  intro D hv hc h1 hq
  rcases fo_numero hv hc h1 hq with hp | hp | hp
  · exact fo_formaUna hv hc h1 hq hp
  · obtain ⟨s,t,hn,hcub⟩ := fo_mitades hq hp
    exact fo_formaDos hv hc h1 hp hn hcub fun F hF hk => fo_dosEnlaces hv hc h1 hp hn hcub F hF hk
  · exact fo_formaCuatro hv hc h1 hp

end ReinasTercero
#print axioms ReinasTercero.leyForma
