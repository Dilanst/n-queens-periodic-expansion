import ReinasContinuacion.FisicoPerfil
import ReinasContinuacion.FisicoCajas
import ReinasContinuacion.FisicoLineas
import ReinasContinuacion.FisicoCierre
import ReinasContinuacion.FisicoExiste
import ReinasContinuacion.FisicoMatrices
import ReinasContinuacion.FisicoContraccion
import ReinasContinuacion.FisicoReferencia
import ReinasContinuacion.FisicoResiduo
import ReinasContinuacion.FisicoBrecha
import ReinasContinuacion.FisicoReconstruccion

/-!
# Cierre de B3, de la existencia de los puntos y de las vacancias

Encadena, sin hipótesis, los teoremas de las siete partes con P1 (`perfilUno`):

* R8, R9 y R10 (`…Cond`) con R3, R6 y R7;
* G2, G5, G6 y G10 (`…Cond`) con R3, R5, R6, R7 y R7′ y G1, G3, G4, G8 y G9;
* E1, la reconstrucción cuantitativa, con E1′ y todas las piezas;
* B3 con E3, P4 con E4 y P2 con P2.3;
* con B3 y P4, las dos derivas físicas (`cajasDesdeVacancias` y `lineasDesdeVacancias`) y H3 en forma
  física (`firmadasFisicas`); y H2 en forma física reducida a la cota de lazos, B5, B6 y B7
  (`baseDesdeCampos`).

`LeyReconstruccionFisica`, `LeyVacanciasEstables` y `LeyExistePuntos` están enunciadas en `FisicoMeta`; las
34 leyes de la cadena, en `B3Meta`.
-/

namespace ReinasFila.Fisico

/-! ## Residuo de las semillas (R8 a R10) -/

/-- R8. Residuo en filas y columnas vivas. -/
theorem residuoEjes : LeyResiduoEjes :=
  residuoEjesCond semillaProducto riemannDiscrepancia tramoIntegral

/-- R9. Residuo en oblicuas vivas. -/
theorem residuoOblicuas : LeyResiduoOblicuas :=
  residuoOblicuasCond semillaProducto riemannDiscrepancia tramoIntegral

/-- R10. Residuo uniforme, medido con el desvío total. -/
theorem residuoReferencia : LeyResiduoReferencia :=
  residuoReferenciaCond semillaProducto riemannDiscrepancia tramoIntegral

/-! ## Brechas (G2, G5, G6 y G10) -/

/-- G2. Sumas del núcleo de comparación. -/
theorem sumasNucleo : LeySumasNucleo :=
  sumasNucleoCond riemannDiscrepancia tramoIntegral

/-- G5. Valor de cada patrón frente al centro común. -/
theorem leyValorPatron : LeyValorPatron :=
  leyValorPatronCond semillaProducto referenciaIntegral riemannDiscrepancia cajaIntegral degenerados

/-- G6. Brecha rectangular. -/
theorem brechaRectangular : LeyBrechaRectangular :=
  brechaRectangularCond semillaProducto referenciaIntegral riemannDiscrepancia tramoIntegral cajaIntegral
    doeblin dieciseis degenerados

/-- G10. Brecha completa de la máscara con márgenes aproximados. -/
theorem brechaMascara : LeyBrechaMascara :=
  brechaMascaraCond gapAxialAprox gapCompletoAprox

/-! ## Reconstrucción cuantitativa (E1) y leyes de `FisicoMeta` -/

/-- E1. Reconstrucción cuantitativa: punto de Bethe a distancia logarítmica lineal de las semillas. -/
theorem reconstruccionCuantitativa : LeyReconstruccionCuantitativa :=
  cuantitativaDesdePiezas perfilUno cotasPerfil leyVacEscala semillaProducto residuoReferencia
    brechaRectangular segundaPatrones brechaMascara coercivaBrecha inversaLocal leyRaizBethe enlaceMascara
    contraccionMascara

/-- B3. Reconstrucción física. -/
theorem reconstruccionFisica : LeyReconstruccionFisica :=
  reconstruccionDesdeCuantitativa perfilUno reconstruccionCuantitativa brechaRectangular

/-- P4. Vacancias estables. -/
theorem vacanciasEstables : LeyVacanciasEstables :=
  vacanciasDesdeCuantitativa perfilUno reconstruccionCuantitativa

/-- P2. Existencia de los puntos de Bethe y de Poisson. -/
theorem existePuntos : LeyExistePuntos :=
  puntosDesdeReconstruccion reconstruccionFisica

/-! ## Consecuencias: H3 en forma física y H2 sin B3 -/

/-- A5c en forma física. -/
theorem derivaCajasFisica : LeyDerivaCajasFisica :=
  cajasDesdeVacancias reconstruccionFisica vacanciasEstables

/-- A5e en forma física. -/
theorem derivaLineasFisica : LeyDerivaLineasFisica :=
  lineasDesdeVacancias reconstruccionFisica vacanciasEstables

/-- H3 en forma física: mallas firmadas del proceso físico para todo radio pequeño, toda partición fina, todo Λ
y todo J (la conclusión de `LeyFirmadasFisicas`). -/
theorem mallasFirmadasFisicas :
    ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (Λ : Lazos) (J : ℕ), MallasFirmadas (procesoFisico Λ m J) b ρ :=
  firmadasFisicas derivaCajasFisica derivaLineasFisica

/-- H2 en forma física sin B3: sólo quedan la cota de lazos (B4p), B5, B6 y B7. -/
theorem objetivoBaseDesdeCampos (Λ : Lazos) (lam cara fuera σ : ℝ) (hlam : 0 < lam) (hcara : 0 < cara)
    (hfuera : 0 < fuera) (hC : LeyCotaLazos Λ) (hP : LeyPasoFis Λ lam cara fuera σ)
    (hL : LeyLlegadaFis Λ lam cara fuera σ) (hS : LeySalidaFis Λ) : ObjetivoBaseFisica Λ :=
  baseDesdeCampos Λ lam cara fuera σ hlam hcara hfuera reconstruccionFisica hC hP hL hS

end ReinasFila.Fisico
