import ReinasContinuacion.ParcelaMeta

/-!
# Definiciones físicas y leyes finitas

Enunciados sin pruebas. Las leyes son proposiciones.

* Parte F2. Perfil de masa uno y partición física `Dfis`.
* Parte F1. Puntos estacionarios de una máscara, potencial y proceso físico.
* Parte F3. Datos del origen, campos de comparación y constantes.
* Parte A. Leyes finitas del bloque A (A1, A2, A3, A4, A5f).
* Parte B. Leyes finitas del bloque B (B1, B2, B8) y campos físicos de `PasoFijo`.
* Parte U. Unicidad de los puntos estacionarios y fórmula del potencial (corrige MAPA §6.3).
* Parte P. Enunciados de existencia y estimaciones profundas, aislados (tipo P).
* Parte O. Objetivos posteriores: derivas físicas, ensamblajes y objetivo final.

Convenciones. Las definiciones que necesitan análisis eligen con `Classical.choose` un testigo de un
enunciado de existencia; ese enunciado es una ley propia de la parte P. Las referencias de `Dfis` se
construyen con guardas: si la guarda fallara, la mezcla o la partición serían nulas, de modo que las
leyes de la parte A obligan a comprobarla.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-! ## Parte F2. Perfil de masa uno y partición física -/

/-- Perfil de masa uno: densidad b₀ r_R(r) r_C(c) u_D(r−c) u_A(r+c) en el cuadrado unidad.
`resta` es u_D en [−1,1] y `suma` es u_A en [0,2], extendidas a toda la recta. -/
structure PerfilUno where
  b₀ : ℝ
  fila : ℝ → ℝ
  columna : ℝ → ℝ
  resta : ℝ → ℝ
  suma : ℝ → ℝ

def densidadUno (f : PerfilUno) (r c : ℝ) : ℝ :=
  f.b₀ * f.fila r * f.columna c * f.resta (r - c) * f.suma (r + c)

/-- Ecuaciones del perfil de masa uno: forma producto, márgenes unidad y vacancias de sus propias
oblicuas, con cotas y regularidad. Caracteriza el perfil de [ef, Thm. 2.2] y [pv, Thms. 1.2–1.3]. -/
structure EsPerfilUno (f : PerfilUno) : Prop where
  lipschitz : ∃ K : NNReal, LipschitzWith K f.fila ∧ LipschitzWith K f.columna ∧
    LipschitzWith K f.resta ∧ LipschitzWith K f.suma
  positivo : 0 < f.b₀ ∧ ∃ c : ℝ, 0 < c ∧
    ∀ y, c ≤ f.fila y ∧ c ≤ f.columna y ∧ c ≤ f.resta y ∧ c ≤ f.suma y
  vacUno : ∀ y, f.resta y ≤ 1 ∧ f.suma y ≤ 1
  filas : ∀ r ∈ Set.Icc (0:ℝ) 1, ∫ c in (0:ℝ)..1, densidadUno f r c = 1
  columnas : ∀ c ∈ Set.Icc (0:ℝ) 1, ∫ r in (0:ℝ)..1, densidadUno f r c = 1
  vacResta : ∀ d ∈ Set.Icc (-1:ℝ) 1,
    f.resta d = 1 - ∫ r in (max 0 d)..(min 1 (1 + d)), densidadUno f r (r - d)
  vacSuma : ∀ a ∈ Set.Icc (0:ℝ) 2,
    f.suma a = 1 - ∫ r in (max 0 (a - 1))..(min 1 a), densidadUno f r (a - r)

/-- Relleno continuo. Sólo se usa si no hubiera perfil. -/
def perfilTrivial : PerfilUno := ⟨1, fun _ => 1, fun _ => 1, fun _ => 1, fun _ => 1⟩

/-- El perfil físico, elegido. Su existencia es `LeyPerfilUno` (tipo P). -/
def perfilFisico : PerfilUno :=
  if h : ∃ f, EsPerfilUno f then h.choose else perfilTrivial

/-- Recorte a [0,1]. Garantiza coeficientes no negativos sin usar ninguna ley P. -/
def recorteUnidad (y : ℝ) : ℝ := max 0 (min 1 y)

def vacDif (y : ℝ) : ℝ := recorteUnidad (perfilFisico.resta y)
def vacSum (y : ℝ) : ℝ := recorteUnidad (perfilFisico.suma y)

/-- Extremo k/(m+1) de la partición en m+1 intervalos iguales. -/
def extremo (m k : ℕ) : ℝ := (k:ℝ) / ((m:ℝ) + 1)

/-- Índice del intervalo [k/(m+1), (k+1)/(m+1)) que contiene a x ∈ [0,1). -/
def tramoDe (m : ℕ) (x : ℝ) : Fin (m+1) :=
  ⟨min m ⌊((m:ℝ) + 1) * x⌋₊, Nat.lt_succ_of_le (min_le_left _ _)⟩

/-- Centro (i+1/2)/n de la fila o columna i, el mismo de `centrosInicial`. -/
def centroCasilla (n i : ℕ) : ℝ := ((i:ℝ) + 1/2) / n

/-- Fila de un átomo de cuatro líneas, leída en sus líneas. -/
def filaDe (n : ℕ) (S : Finset ℕ) : ℕ :=
  if h : (S.filter (fun l => l < n)).Nonempty then (S.filter (fun l => l < n)).min' h else 0

/-- Columna de un átomo de cuatro líneas, leída en sus líneas. -/
def colDe (n : ℕ) (S : Finset ℕ) : ℕ :=
  if h : (S.filter (fun l => n ≤ l ∧ l < 2*n)).Nonempty then
    (S.filter (fun l => n ≤ l ∧ l < 2*n)).min' h - n else 0

/-- Coordenada continua de una oblicua: r − c en las de diferencia, r + c en las de suma. -/
def coordOblicua (n j : ℕ) : ℝ :=
  if j < 4*n then ((j:ℝ) - 3*n) / n else ((j:ℝ) - 4*n) / n

/-- Índice 1..2n−1 de una oblicua dentro de su familia. -/
def idOblicua (n j : ℕ) : ℕ := if j < 4*n then j - 2*n else j - 4*n

/-- Las casillas de una oblicua tienen sus centros de fila en [inicio, fin). -/
def inicioOblicua (n j : ℕ) : ℝ := ((idOblicua n j - n : ℕ) : ℝ) / n
def finOblicua (n j : ℕ) : ℝ := ((min n (idOblicua n j) : ℕ) : ℝ) / n

/-- Vacancia de referencia u de la propia oblicua j. -/
def vacLinea (n j : ℕ) : ℝ :=
  if j < 4*n then vacDif (coordOblicua n j) else vacSum (coordOblicua n j)

/-- Vacancia de la oblicua transversal en la casilla de j con centro de fila r. -/
def vacTransversal (n j : ℕ) (r : ℝ) : ℝ :=
  if j < 4*n then vacSum (2*r - coordOblicua n j) else vacDif (2*r - coordOblicua n j)

/-- Vacancia de Bethe prevista para una oblicua libre a fracción x: u/U(x), U = u + x(1−u). -/
def vacRef (n j : ℕ) (x : ℝ) : ℝ :=
  vacLinea n j / (vacLinea n j + x * (1 - vacLinea n j))

/-- Coeficiente de x^k en x^a ∏_{i ∈ s} (u i + x(1 − u i)). -/
def coefMonomios {ι : Type} (a : ℕ) (s : Finset ι) (u : ι → ℝ) (k : ℕ) : ℝ :=
  if a ≤ k then ∑ S ∈ s.powersetCard (k - a), (∏ i ∈ S, (1 - u i)) * ∏ i ∈ s \ S, u i else 0

/-- Mezcla con guarda: si los pesos fallaran la positividad o el total, se toma la mezcla nula. -/
def mezclaDe {ι : Type} [Fintype ι] {d : ℕ} {A : ℝ} (hA : 0 ≤ A) (w : ι → Fin (d+1) → ℝ) :
    Mezcla ι d A where
  w := if (∀ i k, 0 ≤ w i k) ∧ (∑ i, ∑ k, w i k) ≤ A then w else fun _ _ => 0
  positiva := by
    split_ifs with h
    · exact h.1
    · exact fun _ _ => le_rfl
  total := by
    split_ifs with h
    · exact h.2
    · simpa using hA

/-- Partición con guarda en las longitudes y las integrales. El número de intervalos no cambia. -/
def particionDe (p : ℕ) (I : Finset ℕ → Fin p) (l u : Fin p → ℝ) : ReinasTrayecto.Particion where
  p := p
  I := I
  l := if (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ l i) ∧ (∑ i, l i) ≤ 1 then l else fun _ => 0
  u := if (∀ i, 0 ≤ u i) ∧ (∀ i, u i ≤ l i) ∧ (∑ i, l i) ≤ 1 then u else fun _ => 0
  inf := by
    split_ifs with h
    · exact h.1
    · exact fun _ => le_rfl
  sup := by
    split_ifs with h
    · exact h.2.1
    · exact fun _ => le_rfl
  total := by
    split_ifs with h
    · exact h.2.2
    · simp

/-- Longitud de cada intervalo: 1/(m+1). Es el L de `MallaInicial`. -/
def longitudFis (m : ℕ) (_k : Fin (m+1)) : ℝ := 1 / ((m:ℝ) + 1)

def esquinaFis (m n : ℕ) (i : Fin n) : Fin (m+1) := tramoDe m (centroCasilla n i.val)

/-- Eje de una línea axial: (false, intervalo) para filas y (true, intervalo) para columnas. -/
def ejeFis (m n j : ℕ) : Bool × Fin (m+1) :=
  if j < n then (false, tramoDe m (centroCasilla n j)) else (true, tramoDe m (centroCasilla n (j - n)))

/-- Intervalo de una casilla a lo largo de una línea axial: su columna en una fila y su fila en una
columna. -/
def indiceTramo (m n j : ℕ) (S : Finset ℕ) : Fin (m+1) :=
  if j < n then tramoDe m (centroCasilla n (colDe n S)) else tramoDe m (centroCasilla n (filaDe n S))

/-- Referencia marginal centrada: w₀ = 0 y w₁ = longitud (A4 por construcción). -/
def pesoMargen (m : ℕ) (_i : Bool × Fin (m+1)) (d : Fin (1+1)) : ℝ :=
  if d.val = 1 then 1 / ((m:ℝ) + 1) else 0

def margenFis (m : ℕ) : Mezcla (Bool × Fin (m+1)) 1 2 := mezclaDe (by norm_num) (pesoMargen m)

/-- Esquinas inferior y superior del rectángulo u en coordenadas (r₀, r₁, c₀, c₁). -/
def cajaInf (m : ℕ) (u : Caja (m+1)) : Fin 4 → ℝ :=
  ![extremo m (u.1 false).val, extremo m (u.1 true).val,
    extremo m (u.2 false).val, extremo m (u.2 true).val]

def cajaSup (m : ℕ) (u : Caja (m+1)) : Fin 4 → ℝ :=
  ![extremo m ((u.1 false).val + 1), extremo m ((u.1 true).val + 1),
    extremo m ((u.2 false).val + 1), extremo m ((u.2 true).val + 1)]

/-- Los 2|T| factores de vacancia de un patrón: (vértice, familia), con false = diferencia. -/
def factoresVertice (T : Patron) : Finset (Esquina × Bool) := T ×ˢ (univ : Finset Bool)

/-- Vacancia del factor v en el punto y = (r₀, r₁, c₀, c₁); el vértice (a,b) es (r_a, c_b). -/
def vacVertice (y : Fin 4 → ℝ) (v : Esquina × Bool) : ℝ :=
  if v.2 then vacSum (y (if v.1.1 then 1 else 0) + y (if v.1.2 then 3 else 2))
  else vacDif (y (if v.1.1 then 1 else 0) - y (if v.1.2 then 3 else 2))

/-- Peso de grado k del rectángulo u: ∫ sobre la caja del coeficiente de x^k en x⁴ ∏_{T} U_D U_A. -/
def pesoCaja (m : ℕ) (T : Patron) (u : Caja (m+1)) (k : Fin (12+1)) : ℝ :=
  ∫ y in Set.Icc (cajaInf m u) (cajaSup m u), coefMonomios 4 (factoresVertice T) (vacVertice y) k.val

def cajaFis (m : ℕ) (T : Patron) : Mezcla (Caja (m+1)) 12 1 := mezclaDe (by norm_num) (pesoCaja m T)

/-- Peso axial: ∫ sobre el intervalo k del coeficiente de x^d en x U_D U_A, a lo largo de la fila
(o columna) j con su centro. Nulo en las oblicuas, donde no se usa. -/
def pesoAxial (m n j : ℕ) (k : Fin (m+1)) (d : Fin (3+1)) : ℝ :=
  if j < n then
    ∫ c in extremo m k.val..extremo m (k.val + 1), coefMonomios 1 (univ : Finset Bool)
      (fun e => if e then vacSum (centroCasilla n j + c) else vacDif (centroCasilla n j - c)) d.val
  else if j < 2*n then
    ∫ r in extremo m k.val..extremo m (k.val + 1), coefMonomios 1 (univ : Finset Bool)
      (fun e => if e then vacSum (r + centroCasilla n (j - n)) else vacDif (r - centroCasilla n (j - n)))
      d.val
  else 0

def axialFis (m n j : ℕ) : Mezcla (Fin (m+1)) 3 1 := mezclaDe (by norm_num) (pesoAxial m n j)

/-- Tramo k de una oblicua: intersección de [k/(m+1), (k+1)/(m+1)) con su dominio de filas. -/
def segIni (m n j k : ℕ) : ℝ := max (extremo m k) (inicioOblicua n j)
def segFin (m n j k : ℕ) : ℝ := max (segIni m n j k) (min (extremo m (k + 1)) (finOblicua n j))

def longOblicua (m n j : ℕ) (k : Fin (m+1)) : ℝ := segFin m n j k.val - segIni m n j k.val

/-- Integral de la vacancia transversal en el tramo k, como pide la documentación de `Particion`. -/
def vacOblicua (m n j : ℕ) (k : Fin (m+1)) : ℝ :=
  ∫ r in segIni m n j k.val..segFin m n j k.val, vacTransversal n j r

def oblicuaFis (m n j : ℕ) : ReinasTrayecto.Particion :=
  particionDe (m+1) (fun S => tramoDe m (centroCasilla n (filaDe n S)))
    (longOblicua m n j) (vacOblicua m n j)

/-- F2. Partición física con m+1 intervalos iguales y referencias del perfil de masa uno. -/
def Dfis (m n : ℕ) : DatosTC n where
  p := m + 1
  eje := ejeFis m n
  esquina := esquinaFis m n
  indice := indiceTramo m n
  N := margenFis m
  R := cajaFis m
  F := axialFis m n
  oblicua := oblicuaFis m n

/-! ## Parte F1. Puntos estacionarios, potencial y proceso físico -/

/-- Punto estacionario a escala θ en la máscara L, con pesos unidad. Masas por átomo.
θ = 0 da el punto de Poisson equilibrado en forma producto; θ = 1 el punto de Bethe, con q < 1/4
en las casillas; θ = n t la familia de comparación de la raíz. -/
structure EsPunto (n : ℕ) (L : Finset ℕ) (θ : ℝ) (q : Ind n L → ℝ) : Prop where
  pos : ∀ a, 0 < q a
  eq : equilibrioEn (inc n L) univ q univ
  rango : ∀ a, (inc n L a).card = 4 → 4 * θ * q a < 1
  estacion : ∃ w : Fin L.card → ℝ, ∀ a,
    (if (inc n L a).card = 4 then q a * (1 - θ * q a) ^ 3 else q a) =
      Real.exp (ReinasMascara.lectura (inc n L) w a)

/-- El punto elegido. Existencia: `LeyExistePuntos`, `LeyExisteEscala` (P); unicidad:
`LeyPuntoUnico` (F). -/
def puntoEscala (n : ℕ) (L : Finset ℕ) (θ : ℝ) : Ind n L → ℝ :=
  if h : ∃ q, EsPunto n L θ q then h.choose else fun _ => 0

/-- Paso de masas por átomo a pesos sobre conjuntos de líneas, nulos fuera de los átomos.
Es el inverso de `etiquetaReal` sobre los átomos. -/
def pesoAtomos (n : ℕ) (L : Finset ℕ) (q : Ind n L → ℝ) : ReinasTrayecto.Peso :=
  fun S => if h : S ∈ atomos n L then q ((atomos n L).equivFin ⟨S, h⟩) else 0

/-- Pesos de Bethe de la máscara: sólo dependen de la máscara (A3 por `deMascara`). -/
def masaBethe (n : ℕ) (L : Finset ℕ) : ReinasTrayecto.Peso := pesoAtomos n L (puntoEscala n L 1)

/-- Masas de Poisson de la máscara. -/
def masaPoisson (n : ℕ) (L : Finset ℕ) : ReinasTrayecto.Peso := pesoAtomos n L (puntoEscala n L 0)

/-- Determinante de W = G + Π en el punto de Poisson, con la dirección nula repuesta. -/
def detPoisson (n : ℕ) (L : Finset ℕ) : ℝ :=
  Matrix.det (Matrix.of fun i j => corregida (inc n L) (puntoEscala n L 0) (polar n L) i j)

/-- Interfaz con el funcional de lazos. `residual n L q` es el tablero de la máscara L con masas de
Poisson q (el campo d = I − G⁺ lo calcula el lado de lazos); `torres s` es el fondo T_s. En la
compilación conjunta: α := ReinasCoste.Tablero, F := ReinasCoste.B. -/
structure Lazos where
  α : Type
  lado : α → ℕ
  x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ
  F : ℕ → α → ℝ
  residual : (n : ℕ) → Finset ℕ → ReinasTrayecto.Peso → α
  torres : ℕ → α

/-- Hechos de la interfaz que debe acreditar el lado de lazos: tamaños, masas de las casillas
vivas y fondo de torres sin casillas. -/
def InterfazLazos (Λ : Lazos) : Prop :=
  (∀ (n : ℕ) (L : Finset ℕ) (q : ReinasTrayecto.Peso), ∃ h : Λ.lado (Λ.residual n L q) = n,
    ∀ i j : Fin n, masaFila (lado := Λ.lado) Λ.x (Λ.residual n L q) h i j =
      if cuatro i j ⊆ L then q (cuatro i j) else 0) ∧
  ∀ s : ℕ, ∃ h : Λ.lado (Λ.torres s) = s,
    ∀ i j : Fin s, masaFila (lado := Λ.lado) Λ.x (Λ.torres s) h i j = 0

/-- Potencial P_J de una máscara con m filas libres, con la forma que impone `Formula`:
acción + torres − ½ log(det W/2) − (3/2)Σp² + Σ_{1≤j≤J} (𝓑_j(x) − 𝓑_j(T_m)). -/
def potencialMascara (Λ : Lazos) (J n : ℕ) (L : Finset ℕ) (m : ℕ) : ℝ :=
  ReinasTrayecto.valor n L + baseTorres m - Real.log (detPoisson n L / 2) / 2 -
    (3/2) * casillasDos (inc n L) (puntoEscala n L 0) +
    ∑ i : Fin J, (Λ.F (i.val + 1) (Λ.residual n L (masaPoisson n L)) - Λ.F (i.val + 1) (Λ.torres m))

/-- Máscara de la raíz: todas las líneas salvo los rellenos 2n y 4n. -/
def raiz (n : ℕ) : Finset ℕ := vivas (1 : OrdenFila n) 0 id

/-- F1. Proceso físico con partición de m+1 intervalos y potencial de orden J. -/
def procesoFisico (Λ : Lazos) (m J n : ℕ) : Proceso n where
  desvio := totalTC (Dfis m n)
  potencial := fun π t z => potencialMascara Λ J n (vivas π t z) (n - t)
  origen := potencialMascara Λ J n (raiz n) n
  masas := fun π t z => masaBethe n (vivas π t z)

/-! ## Parte F3. Datos del origen -/

/-- Familia de comparación de la raíz: punto estacionario a escala t (t = 0: Poisson; t = 1/n:
Bethe). Corresponde a p(t) de `eq:comparison-functions`, con masas sin escalar. -/
def familiaRaiz (n : ℕ) (t : ℝ) : Ind n (raiz n) → ℝ := puntoEscala n (raiz n) ((n:ℝ) * t)

/-- Término de tres líneas (3/t)(1 − tp) log(1 − tp), con su límite −3p en t = 0. -/
def tresLineas (n : ℕ) (t q : ℝ) : ℝ :=
  if t = 0 then -3 * q else 3 / ((n:ℝ) * t) * (1 - (n:ℝ) * t * q) * Real.log (1 - (n:ℝ) * t * q)

/-- n h_n(t) + n log n. En t = 1/n es H_n(π); en t = 0 es la acción de Poisson. -/
def entropiaEscala (n : ℕ) (t : ℝ) : ℝ :=
  ∑ a, (if (inc n (raiz n) a).card = 4 then
      -(familiaRaiz n t a) * Real.log (familiaRaiz n t a) + tresLineas n t (familiaRaiz n t a)
    else -(familiaRaiz n t a) * Real.log (familiaRaiz n t a))

/-- l_n(t). En t = 1/n, n² l_n es la corrección local L_n. -/
def localEscala (n : ℕ) (t : ℝ) : ℝ :=
  -(1 / (2 * (n:ℝ) ^ 2)) * ∑ a, (if (inc n (raiz n) a).card = 4 then
      Real.log (1 - 4 * ((n:ℝ) * t) * familiaRaiz n t a) -
        4 * Real.log (1 - (n:ℝ) * t * familiaRaiz n t a)
    else 0)

/-- g(t) = p(1 − tp)/(1 − 4tp) en las casillas y la vacancia en las oblicuas. -/
def respuestaEscala (n : ℕ) (t : ℝ) (a : Ind n (raiz n)) : ℝ :=
  if (inc n (raiz n) a).card = 4 then
    familiaRaiz n t a * (1 - (n:ℝ) * t * familiaRaiz n t a) /
      (1 - 4 * ((n:ℝ) * t) * familiaRaiz n t a)
  else familiaRaiz n t a

/-- det(S(t) + E_n): en t = 1/n es el pseudodeterminante de S_n. -/
def detEscala (n : ℕ) (t : ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j => corregida (inc n (raiz n)) (respuestaEscala n t) (polar n (raiz n)) i j)

/-- Σ_ℓ log D_ℓℓ(t), con D(t) la diagonal de S(t). -/
def diagEscala (n : ℕ) (t : ℝ) : ℝ :=
  ∑ i, Real.log (cruce (inc n (raiz n)) univ (respuestaEscala n t) i i)

def campoJ (n : ℕ) (t : ℝ) : ℝ := entropiaEscala n t / n - diagEscala n t / (2 * n)
def campoL (n : ℕ) (t : ℝ) : ℝ := localEscala n t
def campoB (n : ℕ) (t : ℝ) : ℝ := (Real.log (detEscala n t) - diagEscala n t) / 2

/-- Campo con su valor en t = 1/n y sus coeficientes de Taylor en t = 0. -/
def campoDe (g : ℕ → ℝ → ℝ) : ReinasEnergia.CampoRaiz where
  valor := fun n => g n (1 / (n:ℝ))
  coef := fun j n => iteratedDeriv j (g n) 0 / (j.factorial : ℝ)

def Efis : ReinasEnergia.CampoRaiz := campoDe campoJ
def Lfis : ReinasEnergia.CampoRaiz := campoDe campoL
def bfis : ReinasEnergia.CampoRaiz := campoDe campoB

/-- P n: acción de Poisson de la raíz, n log n + n h_n(0). -/
def Pfis (n : ℕ) : ℝ := ReinasTrayecto.valor n (raiz n)

/-- det n: det(G_n + E_n) en el punto de Poisson de la raíz. -/
def detFis (n : ℕ) : ℝ := detPoisson n (raiz n)

/-- M₂ n = Σ_e P_e². -/
def M₂fis (n : ℕ) : ℝ := casillasDos (inc n (raiz n)) (puntoEscala n (raiz n) 0)

/-- Predictor canónico ℓ_n de `eq:finite`, escrito con la familia de la raíz. -/
def predictorCanonico (n : ℕ) : ℝ :=
  entropiaEscala n (1 / (n:ℝ)) + (n:ℝ) ^ 2 * localEscala n (1 / (n:ℝ)) -
    Real.log (detEscala n (1 / (n:ℝ))) / 2 + Real.log (4 * Real.pi * n) / 2

/-- Predictor físico en la forma de la biblioteca. -/
def predictorFis : ℕ → ℝ := ReinasEnergia.logPredictor Pfis detFis Efis Lfis bfis

/-- Tablero de la raíz, T n, y fondo de torres, T₀ n := Λ.torres n. -/
def Tfis (Λ : Lazos) (n : ℕ) : Λ.α := Λ.residual n (raiz n) (masaPoisson n (raiz n))

/-- u_j(n) = d_{j−1}(n) + T̄_{j+1}(n), los términos de `junta`. -/
def juntaFis (Λ : Lazos) (j n : ℕ) : ℝ :=
  ReinasOperador.junta (ReinasEnergia.estacionarios Efis Lfis bfis) (fun i k => Λ.F i (Tfis Λ k)) j n

/-- 𝔠 y c₂ como límites (D2 identifica sus valores d₀ + τ̄₂ y d₁ + τ̄₃). -/
def constanteUno (Λ : Lazos) : ℝ := limUnder Filter.atTop (juntaFis Λ 1)

def constanteDos (Λ : Lazos) : ℝ :=
  limUnder Filter.atTop (fun n : ℕ => (n:ℝ) * (juntaFis Λ 1 n - constanteUno Λ) + juntaFis Λ 2 n)

/-! ## Parte A. Leyes finitas del bloque A -/

/-- Auxiliar de A1. Las guardas de `Dfis` se cumplen: las referencias son las integrales previstas. -/
def LeyGuardasFisicas : Prop :=
  ∀ m n : ℕ, (margenFis m).w = pesoMargen m ∧ (∀ T, (cajaFis m T).w = pesoCaja m T) ∧
    (∀ j, (axialFis m n j).w = pesoAxial m n j) ∧
    ∀ j, (oblicuaFis m n j).l = longOblicua m n j ∧ (oblicuaFis m n j).u = vacOblicua m n j

/-- A1. Malla inicial física, con las longitudes 1/(m+1). -/
def LeyMallaFisica : Prop :=
  ∀ m n : ℕ, 0 < n → MallaInicial (Dfis m n) 1 id (longitudFis m)

/-- A2. Número fijo de intervalos, también en cada oblicua (campo `tamano`). -/
def LeyTamanoFisico : Prop :=
  ∀ m n : ℕ, (Dfis m n).p ≤ m + 1 ∧ ∀ j, ((Dfis m n).oblicua j).p ≤ (Dfis m n).p

/-- A3. Los pesos sólo dependen de la máscara. -/
def LeyPrevisibleFisico : Prop :=
  ∀ (Λ : Lazos) (m J n : ℕ), Previsible (procesoFisico Λ m J n)

/-- A4. Referencia marginal centrada. -/
def LeyCentradoFisico : Prop :=
  ∀ (m n : ℕ) (i : Bool × Fin (m+1)), (Dfis m n).N.w i 0 = 0

/-- A5f. La referencia del patrón vacío sólo tiene grado cuatro (corrige MAPA §6.2). -/
def LeyCuartaFisica : Prop :=
  ∀ m n : ℕ, CuartaVacia (Dfis m n)

/-! ## Parte B. Leyes finitas del bloque B y campos físicos de `PasoFijo` -/

/-- B1. La medida es la discrepancia de la partición física. -/
def LeyMedidaFisica : Prop :=
  ∀ (Λ : Lazos) (m J n : ℕ), (procesoFisico Λ m J n).desvio = totalTC (Dfis m n)

/-- B2. Con la partición fija, la discrepancia inicial baja de ρ para n grande. -/
def LeyInicioFisico : Prop :=
  ∀ (m : ℕ) (ρ : ℝ), 0 < ρ → ∃ N : ℕ, ∀ n ≥ N, 0 < n → totalTC (Dfis m n) 1 0 id < ρ

/-- Campo `interior` de `PasoFijo` (B3 y B4), eventualmente en n. -/
def InteriorFisico (Λ : Lazos) (J m : ℕ) (b ρ M ι γ U : ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n →
    ∀ z, ParcialLegal π t z → (procesoFisico Λ m J n).desvio π t z < 2*ρ →
      ReconstruyeTC (Dfis m n) π t z ((procesoFisico Λ m J n).masas π t z) M ι γ ∧
        Formula J n (n-t) (vivas π t z) U
          (pot (para (procesoFisico Λ m J n) b ρ) π (t,z) - accion π t z)

/-- Campo `paso` de `PasoFijo` (B5), eventualmente en n. -/
def PasoFisico (Λ : Lazos) (J m : ℕ) (b ρ fuera Lc : ℝ) (η : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n →
    ∀ z, ParcialLegal π t z → sinSalida π ((para (procesoFisico Λ m J n) b ρ).F π) t z →
      (procesoFisico Λ m J n).desvio π t z < ρ →
      RecorteHasta n J fuera Lc (η n)
        (∑ k ∈ columnas π t h z, Real.exp
          (pot (para (procesoFisico Λ m J n) b ρ) π (t+1, coloca π t h z k) -
            pot (para (procesoFisico Λ m J n) b ρ) π (t,z)))

/-- Campo `llegada` de `PasoFijo` (B6), eventualmente en n. -/
def LlegadaFisica (Λ : Lazos) (J m : ℕ) (b ρ α M : ℝ) (δ : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
    (procesoFisico Λ m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
    Baja π (parada b n) z ((procesoFisico Λ m J n).masas π (parada b n) z) (M*α) →
    Real.exp (pot (para (procesoFisico Λ m J n) b ρ) π (parada b n, z) - δ n) ≤
        terminan (filasRuta π (parada b n)) z ∧
      terminan (filasRuta π (parada b n)) z ≤
        Real.exp (pot (para (procesoFisico Λ m J n) b ρ) π (parada b n, z) + δ n)

/-- Campo `salida` de `PasoFijo` (B7), eventualmente en n. -/
def SalidaFisica (Λ : Lazos) (J m : ℕ) (b ρ : ℝ) (B : ℕ → ℝ) : Prop :=
  ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n →
    ∀ z, ParcialLegal π t z → ρ ≤ (procesoFisico Λ m J n).desvio π t z →
      (procesoFisico Λ m J n).desvio π t z < 2*ρ →
      terminan (filasRuta π t) z ≤ Real.exp (pot (para (procesoFisico Λ m J n) b ρ) π (t,z) + B n)

/-- B8. Ensamblaje de `BaseTC` con las constantes ya fijadas: positividad, `ErrorO 4 η`,
b + ρ/b < α y un único umbral en n (B1 por definición, B2 por `LeyInicioFisico`). -/
def LeyBaseFisica : Prop :=
  ∀ {Λ : Lazos} {J m : ℕ} {b ρ lam cara fuera σ : ℝ} {η : ℕ → ℝ} {C d₀ E Lc M ι γ α U : ℝ},
    0 < b → b < 1 → 0 < ρ → ErrorO 4 η → 0 ≤ C → 0 < d₀ → 0 ≤ E → 0 ≤ Lc →
    0 < M → 0 < ι → 0 < γ → γ ≤ 1 → b + ρ/b < α →
    InteriorFisico Λ J m b ρ M ι γ U → PasoFisico Λ J m b ρ fuera Lc η →
    LlegadaFisica Λ J m b ρ α M (fun n => C * ReinasGanancia.costeLlegada 2 J n lam cara σ d₀) →
    SalidaFisica Λ J m b ρ (fun n => E * (1 + (n:ℝ) ^ (2/3:ℝ))) →
    BaseTC (procesoFisico Λ m J) J b ρ lam cara fuera σ

/-! ## Parte U. Unicidad de los puntos y fórmula del potencial -/

/-- Unicidad a toda escala: q ↦ log(q(1−θq)³) es estrictamente creciente donde 4θq < 1, y el
emparejamiento con las ecuaciones de equilibrio se anula. Tipo F. -/
def LeyPuntoUnico : Prop :=
  ∀ {n : ℕ} {L : Finset ℕ} {θ : ℝ} {q q' : Ind n L → ℝ},
    EsPunto n L θ q → EsPunto n L θ q' → q = q'

/-- Si existe un punto, el elegido lo es. -/
def LeyPuntoElegido : Prop :=
  ∀ {n : ℕ} {L : Finset ℕ} {θ : ℝ}, (∃ q, EsPunto n L θ q) → EsPunto n L θ (puntoEscala n L θ)

/-- Los pesos de Bethe elegidos cumplen `pos`, `eq` y `bethe` de `Perfil`. -/
def LeyBethePerfil : Prop :=
  ∀ {n : ℕ} {L : Finset ℕ}, (∃ q, EsPunto n L 1 q) →
    (∀ S ∈ atomos n L, 0 < masaBethe n L S) ∧
    (∀ j ∈ L, ∑ S ∈ (atomos n L).filter (fun S => j ∈ S), masaBethe n L S = 1) ∧
    ∃ w : ℕ → ℝ, ∀ S ∈ atomos n L,
      (if S.card = 4 then masaBethe n L S * (1 - masaBethe n L S) ^ 3 else masaBethe n L S) =
        Real.exp (∑ j ∈ S, w j)

/-- Acción en el punto de Poisson: 𝒫 = −Σ q log q − 3 Σ_{casillas} q. -/
def LeyAccionPoisson : Prop :=
  ∀ {n : ℕ} {L : Finset ℕ}, (∃ q, EsPunto n L 0 q) →
    ReinasTrayecto.valor n L = ∑ a, (-(puntoEscala n L 0 a) * Real.log (puntoEscala n L 0 a) -
      (if (inc n L a).card = 4 then 3 * puntoEscala n L 0 a else 0))

/-- B4, parte finita (corrige MAPA §6.3): por la unicidad, `Formula` sólo pide la cota de lazos. -/
def LeyFormulaFisica : Prop :=
  ∀ (Λ : Lazos) (J n : ℕ) (L : Finset ℕ) (m : ℕ) (U : ℝ),
    (∀ i : Fin J, |Λ.F (i.val + 1) (Λ.residual n L (masaPoisson n L)) -
      Λ.F (i.val + 1) (Λ.torres m)| ≤ U) →
    Formula J n m L U (potencialMascara Λ J n L m - ReinasTrayecto.valor n L)

/-- Coherencia de F1 en la raíz (C2 (i)): el origen es `inicial` con los datos de F3. -/
def LeyOrigenFisico : Prop :=
  ∀ (Λ : Lazos) (m J n : ℕ), 0 < n → InterfazLazos Λ → CosteUniversalFila Λ.lado Λ.x Λ.F →
    (procesoFisico Λ m J n).origen =
      ReinasOperador.inicial Pfis detFis (fun j k => Λ.F j (Tfis Λ k))
        (fun j k => Λ.F j (Λ.torres k)) J n

/-- El predictor físico de la biblioteca es el predictor canónico ℓ_n (MAPA F3). -/
def LeyPredictorCanonico : Prop :=
  ∀ n : ℕ, 0 < n → (∃ q, EsPunto n (raiz n) 0 q) → predictorFis n = predictorCanonico n

/-! ## Parte P. Existencia y estimaciones profundas (tipo P) -/

/-- Existencia del perfil de masa uno ([ef, Thm. 2.2], [pv, Thms. 1.2–1.3 y Prop. 5.2]). -/
def LeyPerfilUno : Prop := ∃ f : PerfilUno, EsPerfilUno f

/-- Unicidad de sus vacancias ([pv]): las referencias no dependen de la elección. -/
def LeyPerfilUnico : Prop :=
  ∀ f g : PerfilUno, EsPerfilUno f → EsPerfilUno g →
    (∀ y ∈ Set.Icc (-1:ℝ) 1, f.resta y = g.resta y) ∧ ∀ y ∈ Set.Icc (0:ℝ) 2, f.suma y = g.suma y

/-- Existencia de los puntos de Bethe y de Poisson en el doble radio ([tc, Lema 4.6 y Prop. 4.9],
`eq:bethe-poisson-local`). Orden: corte, radio, partición, n. -/
def LeyExistePuntos : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
        totalTC (Dfis m n) π t z < 2*ρ →
        (∃ q, EsPunto n (vivas π t z) 1 q) ∧ ∃ q, EsPunto n (vivas π t z) 0 q

/-- Existencia de la familia de comparación de la raíz en un disco fijo de t ([pc, §3], continuación
de `ins_equilibrio`). Incluye t = 0 (Poisson) y t = 1/n (Bethe). -/
def LeyExisteEscala : Prop :=
  ∃ r₀ : ℝ, 0 < r₀ ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ t : ℝ, |t| < r₀ →
    ∃ q, EsPunto n (raiz n) ((n:ℝ) * t) q

/-- B3. Difusión, vacancia y control espectral de los pesos de Bethe elegidos en el doble radio.
Las constantes dependen sólo del perfil ([tc, Cor. 4.12]). -/
def LeyReconstruccionFisica : Prop :=
  ∃ M ι γ : ℝ, 0 < M ∧ 0 < ι ∧ 0 < γ ∧ γ ≤ 1 ∧
    ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
        ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
          totalTC (Dfis m n) π t z < 2*ρ →
          ReconstruyeTC (Dfis m n) π t z (masaBethe n (vivas π t z)) M ι γ

/-- B4, parte P (lazos, Lema de coste): las sumas de coste 1..J están acotadas en el doble radio. -/
def LeyCotaLazos (Λ : Lazos) : Prop :=
  ∀ (J : ℕ) (b : ℝ), 0 < b → b < 1 → ∃ U ρ₀ : ℝ, 0 ≤ U ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
        totalTC (Dfis m n) π t z < 2*ρ → ∀ i : Fin J,
          |Λ.F (i.val + 1) (Λ.residual n (vivas π t z) (masaPoisson n (vivas π t z))) -
            Λ.F (i.val + 1) (Λ.torres (n - t))| ≤ U

/-- Error medio de las vacancias de Bethe de las oblicuas vivas frente a u/U(x). -/
def errorVacancias (n : ℕ) (L : Finset ℕ) (x : ℝ) : ℝ :=
  (∑ j ∈ L.filter (fun j => 2*n ≤ j), |masaBethe n L {j} - vacRef n j x|) / n

/-- Estabilidad cuantitativa de la reconstrucción, en media sobre las líneas: A depende sólo del
corte; ε se elige después del radio y la partición se afina después de ε. -/
def LeyVacanciasEstables : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ A ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∀ ε, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
        totalTC (Dfis m n) π t z < ρ →
        errorVacancias n (vivas π t z) (fraccion n t) ≤ A * totalTC (Dfis m n) π t z + ε

/-! ## Parte O. Objetivos posteriores -/

/-- A5c en forma física. El potencial no interviene: vale para todo Λ y todo J. -/
def LeyDerivaCajasFisica : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ A ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∀ ε, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (Λ : Lazos) (J : ℕ),
      DerivaCajas (Dfis m n) (procesoFisico Λ m J n) b ρ A ε

/-- A5e en forma física. -/
def LeyDerivaLineasFisica : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ A ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∀ ε, 0 < ε → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ (Λ : Lazos) (J : ℕ),
      DerivaLineas (Dfis m n) (procesoFisico Λ m J n) b ρ A ε

/-- Reducción de A5c a B3 y a la estabilidad de las vacancias (cálculo finito largo). -/
def LeyCajasDesdeVacancias : Prop :=
  LeyReconstruccionFisica → LeyVacanciasEstables → LeyDerivaCajasFisica

/-- Reducción de A5e a B3 y a la estabilidad de las vacancias (cálculo finito largo). -/
def LeyLineasDesdeVacancias : Prop :=
  LeyReconstruccionFisica → LeyVacanciasEstables → LeyDerivaLineasFisica

/-- Ensamblaje del bloque A: H3 en forma física, para todo radio pequeño y partición fina. -/
def LeyFirmadasFisicas : Prop :=
  LeyDerivaCajasFisica → LeyDerivaLineasFisica →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ (Λ : Lazos) (J : ℕ), MallasFirmadas (procesoFisico Λ m J) b ρ

/-- Ensamblaje de B3 y B4 en el campo `interior`. -/
def LeyInteriorFisico : Prop :=
  ∀ Λ : Lazos, LeyReconstruccionFisica → LeyCotaLazos Λ →
    ∃ M ι γ : ℝ, 0 < M ∧ 0 < ι ∧ 0 < γ ∧ γ ≤ 1 ∧ ∀ (J : ℕ) (b : ℝ), 0 < b → b < 1 →
      ∃ U ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
        ∃ m₀ : ℕ, ∀ m ≥ m₀, InteriorFisico Λ J m b ρ M ι γ U

/-- Objetivo del bloque B (H2 en forma física). Las tasas se fijan antes de J, como en
`LeyCortasPrevias`; después el corte, el radio y la partición. -/
def ObjetivoBaseFisica (Λ : Lazos) : Prop :=
  ∃ lam cara fuera σ : ℝ, 0 < lam ∧ 0 < cara ∧ 0 < fuera ∧
    ∀ J : ℕ, ReinasGanancia.Suficiente 2 J lam cara fuera σ →
      ∃ b : ℝ, 0 < b ∧ b < 1 ∧ ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
        ∃ m₀ : ℕ, ∀ m ≥ m₀, BaseTC (procesoFisico Λ m J) J b ρ lam cara fuera σ

/-- B5 (P; lazos A1b, A2a y A2b): recorte uniforme del defecto de fila con la tasa `fuera`. -/
def LeyPasoFis (Λ : Lazos) (lam cara fuera σ : ℝ) : Prop :=
  ∀ J : ℕ, ReinasGanancia.Suficiente 2 J lam cara fuera σ → ∀ b : ℝ, 0 < b → b < 1 →
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → ∃ m₀ : ℕ, ∀ m ≥ m₀,
      ∃ (Lc : ℝ) (η : ℕ → ℝ), 0 ≤ Lc ∧ ErrorO 4 η ∧ PasoFisico Λ J m b ρ fuera Lc η

/-- B6 (P; lazos A4 y apéndice de llegada). α se fija con la constante de difusión M; el corte y
el radio vienen después, con b + ρ/b < α (Lema de longitud). -/
def LeyLlegadaFis (Λ : Lazos) (lam cara fuera σ : ℝ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ J : ℕ, ReinasGanancia.Suficiente 2 J lam cara fuera σ → ∀ b : ℝ, 0 < b → b < 1 →
      ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ → b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀,
        ∃ C d₀ : ℝ, 0 ≤ C ∧ 0 < d₀ ∧
          LlegadaFisica Λ J m b ρ α M (fun n => C * ReinasGanancia.costeLlegada 2 J n lam cara σ d₀)

/-- B7 (P; [tc, Prop. 6.4] y Lema compare): coste de una salida macroscópica. -/
def LeySalidaFis (Λ : Lazos) : Prop :=
  ∀ (J : ℕ) (b : ℝ), 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ E : ℝ, 0 ≤ E ∧
      SalidaFisica Λ J m b ρ (fun n => E * (1 + (n:ℝ) ^ (2/3:ℝ)))

/-- Ensamblaje del bloque B (F): con M de B3 se fija α, después b = α/8, el radio y la partición. -/
def LeyBaseDesdeCampos : Prop :=
  ∀ (Λ : Lazos) (lam cara fuera σ : ℝ), 0 < lam → 0 < cara → 0 < fuera →
    LeyReconstruccionFisica → LeyCotaLazos Λ → LeyPasoFis Λ lam cara fuera σ →
    LeyLlegadaFis Λ lam cara fuera σ → LeySalidaFis Λ → ObjetivoBaseFisica Λ

/-- Objetivo final sin hipótesis: existencia de c₂ para el predictor físico. Los datos P det E L b
están fijados por definición; sólo 𝔠 y c₂ se cuantifican, y son únicos si existen. -/
def ObjetivoFinal : Prop :=
  ∃ 𝔠 c₂ : ℝ, ConcluyeDos predictorFis 𝔠 c₂

end
end ReinasFila.Fisico
