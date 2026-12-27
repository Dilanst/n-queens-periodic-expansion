import ReinasContinuacion.FisicoMeta
import ReinasConjunto.ControlesMeta
import ReinasCoste.FilasMeta
import ReinasCoste.FilasDesdeMeta
import ReinasEstabilidad.TorresMeta

/-!
# Cierre de c₂: interfaz con lazos, enunciados que faltan y reducción final

Enunciados sin pruebas. Las leyes son proposiciones. El módulo se compila a la
vez con la parte del predictor, su continuación (`ReinasContinuacion` hasta `FisicoMeta`), lazos
(`ReinasCoste`) y los controles conjuntos (`ReinasConjunto.ControlesMeta`).

* Parte I. Interfaz concreta `Λlazos`: tableros de lazos, F := 𝓑, tablero residual de una máscara con sus
  masas y su campo d = I − G⁺, y fondo de torres T_s. Ley `LeyInterfazLazos`.
* Parte H. H1 en forma física: tasas comunes de B5 y B6.
* Parte C. C2b (torres), C2c (filas descartadas), C3 (tablas de la raíz), identificación del tablero de la
  raíz, C4 (origen físico) y C5 (restos de los campos).
* Parte D. D1: filas estacionarias.
* Parte K. Controles.
* Parte F. Reducción final a `ObjetivoFinal`.

Vía: `cierreFirmado` con D1. Las tablas físicas de lazos se piden desde un tamaño N (`ReinasCoste.TablasDesde`): con la forma `∀ n, 0 < n → TablaFis c K n (P n)` la hipótesis falla en n = 1 (`ControlTablaUno`).
La reducción final sólo
tiene como hipótesis las leyes que siguen abiertas.
-/

namespace ReinasConjunto
open Filter Topology Finset
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEnergia ReinasEstabilidad ReinasExistencia ReinasPaso ReinasGanancia
noncomputable section
open scoped Classical

/-! ## Parte I. Interfaz concreta con lazos -/

/-- Línea de lazos de una etiqueta de la parte del predictor: filas c < n, columnas n ≤ c < 2n, diferencias
2n + (n + i − j) ↦ i − j y sumas 4n + (i + j + 1) ↦ i + j. Las etiquetas de relleno 2n y 4n no son vivas. -/
def lineaDe (n c : ℕ) : ReinasCoste.Fam × ℤ :=
  if c < n then (.R, (c:ℤ))
  else if c < 2*n then (.C, (c:ℤ) - n)
  else if c < 4*n then (.D, (c:ℤ) - 3*n)
  else (.A, (c:ℤ) - 4*n - 1)

/-- Líneas libres de la máscara L en cada familia, con los índices `idx` de lazos. -/
def lineasDe (n : ℕ) (L : Finset ℕ) (F : ReinasCoste.Fam) : Finset ℤ :=
  (L.filter (fun c => (lineaDe n c).1 = F)).image (fun c => (lineaDe n c).2)

/-- Filas libres de la máscara: la escala s del tablero residual. -/
def filasLibres (n : ℕ) (L : Finset ℕ) : ℕ := (L.filter (fun c => c < n)).card

/-- W = G + Π de la máscara L con los pesos q de sus átomos: `corregida` de la parte del predictor, con
G = Σ_a q_a u_a u_aᵀ (casillas y vacantes) y Π = ξξᵀ/(2s), ξ = `polar`. -/
def matrizW (n : ℕ) (L : Finset ℕ) (q : Peso) : Matrix (Fin L.card) (Fin L.card) ℝ :=
  Matrix.of fun a b => corregida (inc n L) (fun e => q (enumera (atomos n L) e)) (polar n L) a b

/-- Π = ξξᵀ/(2s). -/
def matrizPi (n : ℕ) (L : Finset ℕ) : Matrix (Fin L.card) (Fin L.card) ℝ :=
  Matrix.of fun a b => polar n L a * polar n L b / ∑ k, polar n L k ^ 2

/-- Campo de la máscara, d = I − G⁺ con G⁺ = W⁻¹ − Π (`ins_campos`). -/
def matrizCampo (n : ℕ) (L : Finset ℕ) (q : Peso) : Matrix (Fin L.card) (Fin L.card) ℝ :=
  1 - (matrizW n L q)⁻¹ + matrizPi n L

/-- El campo como núcleo en las líneas de lazos, nulo fuera de las líneas libres. -/
def campoMascara (n : ℕ) (L : Finset ℕ) (q : Peso) (l l' : ReinasCoste.Fam × ℤ) : ℝ :=
  ∑ a : Fin L.card, ∑ b : Fin L.card,
    if lineaDe n (enumera L a) = l ∧ lineaDe n (enumera L b) = l' then matrizCampo n L q a b else 0

/-- Tablero residual de la máscara L con pesos q en sus átomos: lado n, líneas libres de L, masas de las
casillas vivas (nulas en las demás), campo d = I − G⁺ y escala s = filas libres. -/
def residualLazos (n : ℕ) (L : Finset ℕ) (q : Peso) : ReinasCoste.Tablero where
  n := n
  lineas := lineasDe n L
  x := fun i j => if cuatro i j ⊆ L then q (cuatro i j) else 0
  d := campoMascara n L q
  s := (filasLibres n L : ℝ)

/-- Campo del fondo de torres T_s (`ins_campos`): 3/(4s) dentro de una familia axial, −1/(4s) entre las dos
familias axiales y cero en lo demás. -/
def campoTorres (s : ℕ) (l l' : ReinasCoste.Fam × ℤ) : ℝ :=
  if (l.1 = .R ∨ l.1 = .C) ∧ (l'.1 = .R ∨ l'.1 = .C) then
    (if l.1 = l'.1 then 3 / (4 * (s:ℝ)) else -1 / (4 * (s:ℝ)))
  else 0

/-- Fondo de torres uniforme T_s: lado s, todas las líneas de lado s, sin casillas, campo `campoTorres` y
escala s. -/
def torresLazos (s : ℕ) : ReinasCoste.Tablero where
  n := s
  lineas := ReinasCoste.lineasFis s
  x := fun _ _ => 0
  d := campoTorres s
  s := s

/-- La interfaz concreta: tableros de lazos, tamaño, masas, F := 𝓑 de lazos, residual y fondo de torres. -/
def Λlazos : Lazos where
  α := ReinasCoste.Tablero
  lado := fun T => T.n
  x := fun T => T.x
  F := ReinasCoste.B
  residual := residualLazos
  torres := torresLazos

/-- I1. Hechos de la interfaz para Λlazos: tamaños, masas de las casillas vivas y fondo sin casillas. -/
def LeyInterfazLazos : Prop := InterfazLazos Λlazos

/-! ## Parte H. H1 en forma física -/

/-- H1. Tasas positivas comunes a B5 (`LeyPasoFis`) y B6 (`LeyLlegadaFis`), fijadas antes de J
(`tra_orden`: λ, α_face y α_ext, con la pérdida σ). Con ellas, `escogeJ` da J con `Suficiente 2 J`. -/
def LeyTasasFisicas : Prop :=
  ∃ lam cara fuera σ : ℝ, 0 < lam ∧ 0 < cara ∧ 0 < fuera ∧
    LeyPasoFis Λlazos lam cara fuera σ ∧ LeyLlegadaFis Λlazos lam cara fuera σ

/-! ## Parte C. Datos del origen -/

/-- 𝓑_j de lazos en el fondo de torres, con los índices del predictor: j primero, n después. -/
def torresB (j n : ℕ) : ℝ := ReinasCoste.B j (torresLazos n)

/-- C2b, homogeneidad: para cada j ≥ 1, 𝓑_j(T_n) = t_j/n^j a partir de un umbral. -/
def LeyTorresHomogeneasLazos : Prop := ∃ t : ℕ → ℝ, TorresHomogeneas torresB t

/-- C2b, Stirling: las sumas del fondo reproducen la serie de Stirling (lem:background). -/
def LeyRestoTorresLazos : Prop := RestoTorres torresB

/-- C2c (lazos): con tablas físicas desde un tamaño N, n^i 𝓑_i está acotado para 3 ≤ i ≤ J. -/
def LeyExtrasLazos : Prop :=
  ∀ (c K : ℝ) (P : ∀ n, Fin n → Fin n → ℝ),
    ReinasCoste.TablasDesde c K P → ∀ J : ℕ, ExtrasRaiz J (bLazos P)

/-- Tabla física de la raíz: n veces la masa de Poisson de cada casilla (P_e = p_n(e)/n). -/
def tablaRaiz (n : ℕ) (i j : Fin n) : ℝ := (n:ℝ) * masaPoisson n (raiz n) (cuatro i j)

/-- C3. Las tablas de la raíz son físicas a partir de un umbral y muestrean un perfil lipschitziano con error
o(1/n) (`eq:mesh-input`, Lema `lem:profile-disc`). -/
def LeyTablasRaiz : Prop :=
  ∃ (c K : ℝ) (p : ℝ → ℝ → ℝ),
    ReinasCoste.TablasDesde c K tablaRaiz ∧ ReinasCoste.MuestreaPerfil p tablaRaiz

/-- Identificación: si existe el punto de Poisson de la raíz, el tablero de la raíz de Λlazos es el tablero
físico de lazos de su tabla (d = I − G⁺ = E + I − (I + H)⁻¹ con márgenes uno). -/
def LeyRaizEnLazos : Prop :=
  ∀ n : ℕ, 0 < n → (∃ q, EsPunto n (raiz n) 0 q) →
    Tfis Λlazos n = ReinasCoste.tableroFis n (tablaRaiz n)

/-- C4. `OrigenFisicoFila` con los datos físicos: tablero de la raíz, fondo de torres, det, M₂, E y L. -/
def LeyOrigenFilaFisica : Prop :=
  OrigenFisicoFila (fun T : ReinasCoste.Tablero => T.n) (fun T => T.x) (Tfis Λlazos) torresLazos
    detFis M₂fis Efis Lfis

/-- C5. Restos de Taylor de los tres campos en la malla h = 1/n. -/
def LeyRestosFisicos : Prop := RestosDos Efis Lfis bfis

/-! ## Parte D. Filas de c₂ -/

/-- D1. Filas estacionarias: la de j = 1 tiene límite con error o(1/n) y la de j = 2 converge
(prop:comparison). -/
def LeyFilasEstacionarias : Prop :=
  ∃ d₀ d₁ : ℝ, Plano (estacionarios Efis Lfis bfis 1) d₀ ∧
    Tendsto (estacionarios Efis Lfis bfis 2) atTop (𝓝 d₁)

/-! ## Parte K. Controles -/

/-- Control: `TablaFis c K 1 P` es imposible (la única casilla tiene margen uno y su diagonal pide a lo sumo
1 − c). Por eso la hipótesis `∀ n, 0 < n → TablaFis c K n (P n)` de `LeyFamiliaFis`, `LeyCapasAcotadas`,
`LeyMayoranteCampo`, `LeyMayoranteDiadica`, `LeyL4Diagrama`, `LeyL4DiagramaLimite`, `LeyL4`, `LeyL4Limite`,
`LeyFilasC2`, `LeyTauLazos` y `LeyC2Conjunta` no se cumple nunca. -/
def ControlTablaUno : Prop :=
  ∀ (c K : ℝ) (P : Fin 1 → Fin 1 → ℝ), ¬ ReinasCoste.TablaFis c K 1 P

/-- Control: las líneas de la raíz son las líneas físicas de lazos y su escala es n. -/
def ControlLineasRaiz : Prop :=
  ∀ n : ℕ, 0 < n →
    (∀ F, lineasDe n (raiz n) F = ReinasCoste.lineasFis n F) ∧ filasLibres n (raiz n) = n

/-! ## Parte F. Reducción final -/

/-- Reducción final. Sus hipótesis son exactamente las leyes que siguen abiertas: las P enunciadas en
`FisicoMeta` con Λ := Λlazos (B5 y B6 dentro de H1) y las nuevas de este módulo. Ya no figuran el perfil
(`perfilUno`, `leyPerfilUnico`), las derivas desde las vacancias (`cajasDesdeVacancias`,
`lineasDesdeVacancias`) ni las filas de lazos (`ReinasCoste.filasC2Desde`), que están demostradas, ni la
existencia de los puntos, que sólo entra en la prueba de B3. -/
def LeyObjetivoFinalDesde : Prop :=
  LeyExisteEscala → LeyReconstruccionFisica → LeyCotaLazos Λlazos → LeyVacanciasEstables →
  LeyTasasFisicas → LeySalidaFis Λlazos → LeyInterfazLazos → LeyTorresHomogeneasLazos →
  LeyRestoTorresLazos → LeyExtrasLazos → LeyTablasRaiz → LeyRaizEnLazos → LeyOrigenFilaFisica →
  LeyRestosFisicos → LeyFilasEstacionarias →
  ObjetivoFinal

end
end ReinasConjunto
