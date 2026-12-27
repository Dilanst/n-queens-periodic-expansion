import ReinasTercero.EnsamblaTercero

/-!
# Las constantes de c₃ como límites: enunciado objetivo y leyes

Sólo definiciones y enunciados. `thm:third` dice que K₃ = d₂ + τ̄₄ + B₀, con B₀ y B₂ las partes
media y de paridad del coeficiente de 1/n² de la primera fila u₁(n). Aquí d₂ y τ̄₄ son límites de dos sucesiones
del proyecto y B₀, B₂ se leen en el desarrollo de u₁; las integrales del apéndice del artículo no se escriben.

Lo que falta para eso es que toda fila tenga límite con error o(1/n), sin paridad y sin término en 1/n. Los
lazos ya lo cumplen; para las filas estacionarias se piden cinco leyes. Una tabla o un vector de líneas está
*muestreado* si es regular y vale, salvo O(1/n²), una función lipschitziana en el centro de cada casilla o línea.
-/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste ReinasConjunto ReinasFila.Fisico ReinasTaylor ReinasGanancia
open ReinasEstabilidad ReinasMalla ReinasExistencia ReinasPuente
open ReinasEnergia (estacionarios)
noncomputable section
open scoped Classical

/-! ## 1. El enunciado objetivo -/

/-- La parte de los lazos de la fila j: n^j 𝓑_j en la raíz. -/
def filaLazos (j n : ℕ) : ℝ := (n:ℝ)^j * ReinasCoste.B j (Tfis Λlazos n)

/-- La fila u_j(n) de `eq:costtransfer`: la parte estacionaria más los lazos. -/
def filaU (j n : ℕ) : ℝ := estacionarios Efis Lfis bfis j n + filaLazos j n

/-- Las constantes de `thm:third` como límites. d₀, d₁, d₂ son los límites de las tres primeras filas
estacionarias; τ₂, τ₃, τ₄, los de los lazos de coste uno, dos y tres; B₀ y B₂, la parte media y la de paridad del
coeficiente de 1/n² de u₁. Las seis primeras sucesiones se acercan a su límite con error o(1/n). -/
def FormulaTercero : Prop :=
  ∀ P, Fisico P → Normal P → ∃ d₀ d₁ d₂ τ₂ τ₃ τ₄ B₀ B₂ : ℝ,
    (Plano (estacionarios Efis Lfis bfis 1) d₀ ∧ Plano (estacionarios Efis Lfis bfis 2) d₁ ∧
      Plano (estacionarios Efis Lfis bfis 3) d₂) ∧
    (Plano (filaLazos 1) τ₂ ∧ Plano (filaLazos 2) τ₃ ∧ Plano (filaLazos 3) τ₄) ∧
    (∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n →
      |(n:ℝ)^2 * (filaU 1 n - (d₀+τ₂)) - (B₀ + B₂ * (-1)^n + b3 P * chi n)| ≤ C/n) ∧
    ∀ c, RevisionMallas.EsSerie c → ∀ z : ℤ, c 1 z = d₀ + τ₂ ∧ c 2 z = d₁ + τ₃ ∧
      c 3 z = (d₂ + τ₄ + B₀) + B₂ * (-1)^z + b3 P * chi z

/-- Las mismas B₀ y B₂ como límites de combinaciones de valores de u₁, y su unicidad. -/
def FormulaLimites : Prop :=
  ∀ P, Fisico P → Normal P → ∀ c₁ B₀ B₂ : ℝ,
    (∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n →
      |(n:ℝ)^2 * (filaU 1 n - c₁) - (B₀ + B₂ * (-1)^n + b3 P * chi n)| ≤ C/n) →
    Tendsto (filaU 1) atTop (𝓝 c₁) ∧
    Tendsto (fun n : ℕ => (n:ℝ)^2/6 * ∑ i ∈ range 6, (filaU 1 (n+i) - c₁)) atTop (𝓝 B₀) ∧
    Tendsto (fun n : ℕ => (-1)^n * ((n:ℝ)^2/2) * (filaU 1 n - filaU 1 (n+3))) atTop (𝓝 B₂)

/-! ## 2. Las dos piezas que faltan -/

/-- Toda fila estacionaria tiene límite con error o(1/n): no ve la paridad ni tiene término en 1/n. -/
def LeyFilasPlanas : Prop := ∀ j : ℕ, 1 ≤ j → ∃ t, Plano (estacionarios Efis Lfis bfis j) t

/-- En el coste tres el fondo de torres da el coeficiente de Stirling, −1/360. -/
def LeyFondoTres : Prop := salto 3 = 0

/-! ## 3. Tablas y vectores de líneas muestreados -/

/-- El centro de una línea, en unidades de 1/n: el de las casillas (i, j) de la línea, con i + 1/2 y j + 1/2. -/
def centroL (l : Fam × ℤ) : ℝ :=
  match l.1 with
  | .R => l.2 + 1/2
  | .C => l.2 + 1/2
  | .D => l.2
  | .A => l.2 + 1

/-- Donde están los centros divididos por n. -/
def tramoL : Fam → Set ℝ
  | .R => Set.Icc 0 1
  | .C => Set.Icc 0 1
  | .D => Set.Icc (-1) 1
  | .A => Set.Icc 0 2

/-- Tabla muestreada: regular y, salvo O(1/n²), una función lipschitziana en el centro de cada casilla. -/
def MuestraTabla (T : ∀ n, Fin n → Fin n → ℝ) : Prop :=
  TablaRegular T ∧ ∃ p : ℝ → ℝ → ℝ,
    (∃ L : ℝ, ∀ x y x' y' : ℝ, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → x' ∈ Set.Icc (0:ℝ) 1 →
      y' ∈ Set.Icc (0:ℝ) 1 → |p x y - p x' y'| ≤ L * (|x-x'| + |y-y'|)) ∧
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ i j : Fin n,
      |T n i j - p ((((i:ℕ):ℝ)+1/2)/n) ((((j:ℕ):ℝ)+1/2)/n)| ≤ C/(n:ℝ)^2

/-- Vector de líneas muestreado: regular y, en cada familia, salvo O(1/n²), una función lipschitziana en el centro
de cada línea. No distingue la paridad de las oblicuas. -/
def MuestraLinea (u : ∀ n, LinFis n → ℝ) : Prop :=
  LineaRegular u ∧ ∃ υ : Fam → ℝ → ℝ,
    (∀ F, ∃ L : ℝ, ∀ s ∈ tramoL F, ∀ t ∈ tramoL F, |υ F s - υ F t| ≤ L * |s-t|) ∧
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ l : LinFis n,
      |u n l - υ l.val.1 (centroL l.val/n)| ≤ C/(n:ℝ)^2

/-- Eslabón con datos muestreados. -/
def EslabonMuestra (e : Eslabon) : Prop := MuestraLinea e.m ∧ ∀ T, e.tabla = some T → MuestraTabla T

/-! ## 4. Las leyes -/

/-- La tabla de Poisson de la raíz está muestreada. -/
def LeyRaizMuestra : Prop := MuestraTabla tablaRaiz

/-- El margen normalizado de una tabla muestreada es un vector muestreado. -/
def LeyMargenMuestra : Prop :=
  ∀ T : ∀ n, Fin n → Fin n → ℝ, MuestraTabla T → MuestraLinea fun n l => ma_Mar n (T n) l.val

/-- La inversa de la raíz aplicada a un vector muestreado da otro. -/
def LeyRespuestaMuestra : Prop :=
  ∀ m : ∀ n, LinFis n → ℝ, MuestraLinea m → MuestraLinea fun n => (inversaT tablaRaiz n).mulVec (m n)

/-- La media en las casillas de una tabla muestreada tiene límite con error o(1/n). -/
def LeyCasillasMuestra : Prop :=
  ∀ T : ∀ n, Fin n → Fin n → ℝ, MuestraTabla T → ∃ t, Plano (fun n => (∑ i, ∑ j, T n i j)/(n:ℝ)^2) t

/-- Las trazas de palabras no vacías de eslabones muestreados, sin inversas, tienen límite con error o(1/n). -/
def LeyPalabrasMuestra : Prop :=
  ∀ L : List Eslabon, L ≠ [] → (∀ e ∈ L, EslabonMuestra e) →
    ∃ t, Plano (fun n => Matrix.trace (L.map fun e => e.matriz n).prod) t

/-- Lo mismo con la inversa de la raíz delante de cada eslabón. -/
def LeyLazosMuestra : Prop :=
  ∀ L : List Eslabon, L ≠ [] → (∀ e ∈ L, EslabonMuestra e) →
    ∃ t, Plano (fun n => Matrix.trace (L.map fun e => inversaT tablaRaiz n * e.matriz n).prod) t

/-! ## 5. Reparto -/

def ReduccionLazosMuestra : Prop := LeyRaizMuestra → LeyPalabrasMuestra → LeyLazosMuestra
def ReduccionFilasPlanas : Prop :=
  LeyRaizMuestra → LeyMargenMuestra → LeyRespuestaMuestra → LeyCasillasMuestra → LeyLazosMuestra → LeyFilasPlanas
def ReduccionFormula : Prop := LeyFilasPlanas → LeyFondoTres → FormulaTercero ∧ FormulaLimites

end
end ReinasTercero
