import ReinasTercero.ArmazonMeta
import ReinasTercero.Paralelos
import ReinasTercero.Margen
import ReinasTercero.MargenSuma
import ReinasTercero.PerfilRegular
import ReinasTercero.Simetria
import ReinasTercero.Forma
import ReinasTercero.InversaRegular
import ReinasTercero.MasasRegular
import ReinasTercero.Hilos
import ReinasTercero.Armazon
import ReinasTercero.Lazos
import ReinasTercero.Filas3
import ReinasTercero.Diagramas3
import ReinasTercero.Diagramas3P
import ReinasTercero.DoceValor
import ReinasTercero.EnsamblaTercero

/-! # El tercer coeficiente, sin hipótesis -/
namespace ReinasTercero
noncomputable section

/-! ## Las leyes que faltaban, una detrás de otra -/

theorem leyInversaRegular : LeyInversaRegular := reduccionInversa leyMargen leySumaLineas leyPerfilRegular

theorem leyMasasRegular : LeyMasasRegular := reduccionMasasRegular leyMargen leyPerfilRegular leyInversaRegular

theorem leyHilosFuerte : LeyHilosFuerte := reduccionHilosFuerte leyPerfilRegular leyMasasRegular

theorem leyHilos : LeyHilos := hilosDeFuerte leyHilosFuerte

theorem leyArmazon : LeyArmazon := reduccionArmazon leyParalelos leyMasasRegular leyHilosFuerte

theorem leyLazos : LeyLazos := reduccionLazosArmazon leyArmazon leyMasasRegular

theorem leyEstacionariasPares : LeyEstacionariasPares :=
  reduccionEstacionariasPares leyParalelos leyMargen leyInversaRegular leyMasasRegular leyLazos

theorem leyDiagramasPares : LeyDiagramasPares := reduccionDiagramasArmazon leyArmazon leyMasasRegular leyForma

theorem leyDoce : LeyDoce :=
  reduccionDoceDe reduccionPrincipalDoce (fun _ m _ => reduccionRestoArmazon leyArmazon m) leyParalelos
    leyMasasRegular leyHilos leySimetria

/-! ## Las siete reducciones y el objetivo -/

/-- `thm:third`: el perfil físico existe, la serie es única, b₃ > 0 y
c₃(z) = K₃ + B₂ (−1)^z + b₃ χ₃(z). Sale de `tercero`, con las seis leyes de base y las siete reducciones. -/
theorem tercerCoeficiente : TercerCoeficiente :=
  tercero leyParalelos leyMargen leySumaLineas leyPerfilRegular leyForma leySimetria reduccionInversa
    reduccionMasasRegular (fun _ _ => leyHilos) (fun _ _ _ => leyLazos) reduccionEstacionariasPares
    (fun _ _ _ _ => leyDiagramasPares) fun _ _ _ _ => leyDoce

end
end ReinasTercero
#print axioms ReinasTercero.tercerCoeficiente
