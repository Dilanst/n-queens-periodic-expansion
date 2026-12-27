import ReinasCoste.RedMeta
import ReinasCoste.CotaMeta
import ReinasExistencia.EnunciadosInicio
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Int.Interval

/-!
# Enunciados: las aristas del campo en casillas (resto de L3b) y L4

Sólo definiciones y enunciados, sin pruebas.

El tablero físico de lado n tiene masas x = P/n, las líneas físicas de cada familia, la escala s = n y el
campo d_n = E_n + I − (I + H_n)^{−1}, primera línea de B.6, igual a I − G_n^+ cuando G_n ω = 0. Las aristas
del campo dejan de ser pesos acotados: con B.6 truncada, abierta en potencias de H_n y con cada cruce escrito
como una casilla con dos igualdades de línea, n^j por el valor de un diagrama es una suma finita de redes de
casillas. Una red de casillas está en el formato de la entrada `tabla` de `EntradaNewton`,
`normalizada S d (red s w (leeCasillas e P))`, con peso constante y a lo sumo n^d índices.

L4 se reduce a cuatro leyes: la de las casillas (arriba), la de cada red de casillas (lem:centered-mesh), las
cotas discretas de las capas de la serie y, sólo para el error o(1/n), la mayorante (B.10). Las reducciones se
enuncian como implicaciones. `LeyFilasC2` da exactamente las dos entradas que `LeyC2Partes` pide a esta
línea: n𝓑₁ con error o(1/n) y n²𝓑₂ convergente.

No se importa `SoporteL2` ni `MeasureTheory`: los límites se enuncian por su existencia, sin integrales.
-/

namespace ReinasCoste

open Finset Filter Topology ReinasExistencia ReinasOperador

/-! ## 0. La forma o(1/n) de la parte del predictor: `ReinasExistencia.Plano` -/

/-! ## 1. El tablero físico y su campo -/

/-- Las líneas físicas de cada familia con `idx`: filas y columnas 0, …, n − 1, diferencias −(n − 1), …, n −
1 y sumas 0, …, 2n − 2. -/
def lineasFis (n : ℕ) : Fam → Finset ℤ
  | .R => Finset.Ico 0 (n : ℤ)
  | .C => Finset.Ico 0 (n : ℤ)
  | .D => Finset.Ioo (-(n : ℤ)) n
  | .A => Finset.Ico 0 (2 * (n : ℤ) - 1)

/-- Todas las líneas físicas. -/
def todasFis (n : ℕ) : Finset (Fam × ℤ) :=
  (univ : Finset Fam).biUnion fun F => (lineasFis n F).image (Prod.mk F)

/-- El tipo finito de las líneas físicas, índice de las matrices del campo. -/
abbrev LinFis (n : ℕ) := {l : Fam × ℤ // l ∈ todasFis n}

/-- La línea de familia F de una casilla. -/
def lineaC (n : ℕ) (F : Fam) (e : Fin n × Fin n) : Fam × ℤ := (F, idx F (e.1 : ℤ) (e.2 : ℤ))

/-- El cruce de dos líneas: la masa de la casilla donde se cortan si son de familias distintas, cero en otro
caso. Se escribe como suma sobre las casillas con las dos igualdades de línea, de modo que cada cruce es una
casilla nueva con dos identidades (prueba de prop:mesh). -/
noncomputable def cruceFis (n : ℕ) (x : Fin n → Fin n → ℝ) (l l' : Fam × ℤ) : ℝ :=
  if l.1 = l'.1 then 0 else
    ∑ e : Fin n × Fin n, x e.1 e.2 * delta l (lineaC n l.1 e) * delta l' (lineaC n l'.1 e)

/-- El vector ω: 1 en las filas, −1 en las columnas, 0 en las oblicuas. -/
def signoAx : Fam → ℝ
  | .R => 1
  | .C => -1
  | .D => 0
  | .A => 0

/-- El proyector E_n = ω ωᵀ / (2n). -/
noncomputable def proyFis (n : ℕ) (l l' : Fam × ℤ) : ℝ := signoAx l.1 * signoAx l'.1 / (2 * n)

/-- H_n = M_n + E_n. -/
noncomputable def HFis (n : ℕ) (x : Fin n → Fin n → ℝ) (l l' : Fam × ℤ) : ℝ :=
  cruceFis n x l l' + proyFis n l l'

/-- La matriz de H_n en las líneas físicas. -/
noncomputable def matH (n : ℕ) (x : Fin n → Fin n → ℝ) : Matrix (LinFis n) (LinFis n) ℝ :=
  Matrix.of fun a b => HFis n x a.1 b.1

/-- La matriz de E_n en las líneas físicas. -/
noncomputable def matE (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  Matrix.of fun a b => proyFis n a.1 b.1

/-- R_n = I − θ (I + H_n). -/
noncomputable def matR (n : ℕ) (x : Fin n → Fin n → ℝ) (θ : ℝ) : Matrix (LinFis n) (LinFis n) ℝ :=
  1 - θ • (1 + matH n x)

/-- Una matriz en las líneas físicas como núcleo en Fam × ℤ, nulo fuera de ellas. -/
noncomputable def nucleoDe {n : ℕ} (M : Matrix (LinFis n) (LinFis n) ℝ) (l l' : Fam × ℤ) : ℝ :=
  if h : l ∈ todasFis n ∧ l' ∈ todasFis n then M ⟨l, h.1⟩ ⟨l', h.2⟩ else 0

/-- El campo físico, primera línea de B.6: d_n = E_n + I − (I + H_n)^{−1}. -/
noncomputable def campoFis (n : ℕ) (x : Fin n → Fin n → ℝ) : Fam × ℤ → Fam × ℤ → ℝ :=
  nucleoDe (matE n + 1 - (1 + matH n x)⁻¹)

/-- El campo de B.6 con los S primeros términos de la serie y sin resto: E_n + H_n − θ Σ_{s<S} H_n R_n^s
H_n. -/
noncomputable def campoTrunc (n : ℕ) (x : Fin n → Fin n → ℝ) (θ : ℝ) (S : ℕ) :
    Fam × ℤ → Fam × ℤ → ℝ :=
  nucleoDe (matE n + matH n x - θ • ∑ s ∈ range S, matH n x * matR n x θ ^ s * matH n x)

/-- El tablero físico de lado n: masas P/n, líneas físicas, campo d_n y escala n. -/
noncomputable def tableroFis (n : ℕ) (P : Fin n → Fin n → ℝ) : Tablero :=
  tableroDe n (lineasFis n) P (campoFis n fun i j => P i j / n) n

/-- El mismo tablero con el campo truncado. -/
noncomputable def tableroTrunc (n : ℕ) (P : Fin n → Fin n → ℝ) (θ : ℝ) (S : ℕ) : Tablero :=
  tableroDe n (lineasFis n) P (campoTrunc n (fun i j => P i j / n) θ S) n

/-! ## 2. Hipótesis sobre las tablas -/

/-- Tabla física con constantes c y K: c ≤ P ≤ K, márgenes axiales uno y sumas oblicuas de las masas P/n a
lo sumo 1 − c (B.1 con vacancias separadas de cero). -/
def TablaFis (c K : ℝ) (n : ℕ) (P : Fin n → Fin n → ℝ) : Prop :=
  0 < c ∧ (∀ i j, c ≤ P i j ∧ P i j ≤ K) ∧
    (∀ i : Fin n, ∑ j, P i j / n = 1) ∧ (∀ j : Fin n, ∑ i, P i j / n = 1) ∧
    ∀ (F : Fam) (b : ℤ), (F = .D ∨ F = .A) →
      ∑ e ∈ (univ : Finset (Fin n × Fin n)).filter (fun e => idx F (e.1 : ℤ) (e.2 : ℤ) = b),
        P e.1 e.2 / n ≤ 1 - c

/-- (B.1): el perfil p es lipschitziano en el cuadrado cerrado y las tablas lo muestrean en los centros de
las casillas con error o(1/n) uniforme. -/
def MuestreaPerfil (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ) : Prop :=
  (∃ L : ℝ, ∀ x y x' y' : ℝ, x ∈ Set.Icc (0 : ℝ) 1 → y ∈ Set.Icc (0 : ℝ) 1 →
      x' ∈ Set.Icc (0 : ℝ) 1 → y' ∈ Set.Icc (0 : ℝ) 1 →
      |p x y - p x' y'| ≤ L * (|x - x'| + |y - y'|)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ i j : Fin n,
      (n : ℝ) * |P n i j - p ((((i : ℕ) : ℝ) + 1 / 2) / n) ((((j : ℕ) : ℝ) + 1 / 2) / n)| ≤ ε

/-- La brecha (B.4): c₀ I ≤ I + H_n ≤ C₀ I como formas cuadráticas en las líneas físicas. -/
def BrechaFis (c₀ C₀ : ℝ) (n : ℕ) (x : Fin n → Fin n → ℝ) : Prop :=
  0 < c₀ ∧ c₀ ≤ C₀ ∧ ∀ z : LinFis n → ℝ,
    c₀ * ∑ a, z a ^ 2 ≤ ∑ a, ∑ b, z a * (1 + matH n x) a b * z b ∧
      ∑ a, ∑ b, z a * (1 + matH n x) a b * z b ≤ C₀ * ∑ a, z a ^ 2

/-! ## 3. Redes de casillas -/

/-- Una igualdad de líneas entre las variables de una red de casillas: dos casillas en la misma línea de la
familia F, una casilla y una etiqueta axial libre en la misma línea, o dos etiquetas iguales. -/
inductive IgualdadRC (c a : ℕ)
  | cc (F : Fam) (α β : Fin c)
  | ce (F : Fam) (α : Fin c) (t : Fin a)
  | ee (t u : Fin a)

/-- La igualdad en una configuración de casillas y etiquetas. -/
def IgualdadRC.cumple {c a n : ℕ} :
    IgualdadRC c a → (Fin c → Fin n × Fin n) × (Fin a → Fin n) → Prop
  | .cc F α β, z => idx F ((z.1 α).1 : ℤ) ((z.1 α).2 : ℤ) = idx F ((z.1 β).1 : ℤ) ((z.1 β).2 : ℤ)
  | .ce F α t, z => idx F ((z.1 α).1 : ℤ) ((z.1 α).2 : ℤ) = ((z.2 t : ℕ) : ℤ)
  | .ee t u, z => z.2 t = z.2 u

/-- La igualdad como forma lineal en las coordenadas reales: dos por casilla y una por etiqueta. -/
def IgualdadRC.forma {c a : ℕ} : IgualdadRC c a → (Fin c × Fin 2) ⊕ Fin a → ℝ
  | .cc F α β, .inl v => (if v.1 = α then cf F v.2 else 0) - (if v.1 = β then cf F v.2 else 0)
  | .cc _ _ _, .inr _ => 0
  | .ce F α _, .inl v => if v.1 = α then cf F v.2 else 0
  | .ce _ _ t, .inr u => if u = t then -1 else 0
  | .ee _ _, .inl _ => 0
  | .ee t u, .inr w => (if w = t then 1 else 0) - (if w = u then 1 else 0)

/-- Red de casillas: c casillas y a etiquetas axiales libres, unidas por igualdades de línea; se leen las
casillas `lee k`, con peso constante, y se normaliza por n^d. Las oblicuas no son variables: cada una se ha
eliminado por una casilla que la contiene. -/
structure RedCasillas where
  c : ℕ
  a : ℕ
  ecs : List (IgualdadRC c a)
  r : ℕ
  lee : Fin r → Fin c
  peso : ℝ
  d : ℕ

namespace RedCasillas

variable (ρ : RedCasillas)

open Classical in
/-- Los índices: casillas del tablero y etiquetas 0, …, n − 1 que cumplen todas las igualdades. -/
noncomputable def indices (n : ℕ) : Finset ((Fin ρ.c → Fin n × Fin n) × (Fin ρ.a → Fin n)) :=
  univ.filter fun z => ∀ E ∈ ρ.ecs, E.cumple z

/-- El valor de la red, en el formato de `tabla`: `normalizada S d (red s w (leeCasillas e P))`. -/
noncomputable def valorRC (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : ℝ :=
  normalizada (ι := fun n => (Fin ρ.c → Fin n × Fin n) × (Fin ρ.a → Fin n)) ρ.indices ρ.d
    (red (univ : Finset (Fin ρ.r)) (fun _ _ => ρ.peso)
      (fun n z k => P n (z.1 (ρ.lee k)).1 (z.1 (ρ.lee k)).2)) n

/-- El rango de las igualdades. -/
noncomputable def rango : ℕ :=
  Module.finrank ℝ (Submodule.span ℝ (Set.range fun i : Fin ρ.ecs.length => (ρ.ecs.get i).forma))

/-- Bien formada: el exponente es la dimensión del espacio real de soluciones y las etiquetas son axiales.
Entonces el espacio contiene a (1, …, 1) y todas las coordenadas están centradas (lem:centered-mesh). -/
def Bien : Prop :=
  ρ.d + ρ.rango = 2 * ρ.c + ρ.a ∧
    ∀ E ∈ ρ.ecs, ∀ (F : Fam) (α : Fin ρ.c) (t : Fin ρ.a), E = .ce F α t → F = .R ∨ F = .C

end RedCasillas

/-! ## 4. (a) Las aristas del campo en casillas -/

/-- B.6 con resto exacto. Para todo θ y todo S, si I + H_n es invertible,
d_n = E_n + H_n − θ Σ_{s<S} H_n R_n^s H_n − H_n R_n^S (I + H_n)^{−1} H_n. Es álgebra de matrices. -/
def LeyB6Resto : Prop :=
  ∀ (n : ℕ) (x : Fin n → Fin n → ℝ) (θ : ℝ) (S : ℕ), IsUnit (1 + matH n x).det →
    matE n + 1 - (1 + matH n x)⁻¹ =
      matE n + matH n x - θ • ∑ s ∈ range S, matH n x * matR n x θ ^ s * matH n x -
        matH n x * matR n x θ ^ S * (1 + matH n x)⁻¹ * matH n x

/-- (B.4) en el tablero físico: las hipótesis de la tabla dan la brecha con C₀ = 5 y un c₀ que sólo depende
de c, para todo n. -/
def LeyBrechaFis : Prop :=
  ∀ c K : ℝ, ∃ c₀ : ℝ, 0 < c₀ ∧ ∀ (n : ℕ) (P : Fin n → Fin n → ℝ), 0 < n → TablaFis c K n P →
    BrechaFis c₀ 5 n fun i j => P i j / n

/-- Cotas discretas de B.6 bajo la brecha, con 0 < θ, θ C₀ ≤ 1, ρ = 1 − θ c₀ y A cota de las filas y de n
veces las entradas de H_n. Entonces I + H_n es invertible, |n (H R^s H)_{ab}| ≤ A² ρ^s, el resto vale a lo
sumo A² ρ^S / c₀ y el campo truncado converge al campo en cada par de líneas. Es álgebra lineal de dimensión
finita. -/
def LeyB6Cotas : Prop :=
  ∀ (n : ℕ) (x : Fin n → Fin n → ℝ) (c₀ C₀ θ A : ℝ), 0 < n → BrechaFis c₀ C₀ n x →
    0 < θ → θ * C₀ ≤ 1 → (∀ a, ∑ b, |matH n x a b| ≤ A) → (∀ a b, |matH n x a b| ≤ A / n) →
    IsUnit (1 + matH n x).det ∧
      (∀ (s : ℕ) (a b : LinFis n),
        |(n : ℝ) * (matH n x * matR n x θ ^ s * matH n x) a b| ≤ A ^ 2 * (1 - θ * c₀) ^ s) ∧
      (∀ (S : ℕ) (a b : LinFis n),
        |(n : ℝ) * (matH n x * matR n x θ ^ S * (1 + matH n x)⁻¹ * matH n x) a b| ≤
          A ^ 2 * (1 - θ * c₀) ^ S / c₀) ∧
      ∀ l l' : Fam × ℤ, Tendsto (fun S => campoTrunc n x θ S l l') atTop (𝓝 (campoFis n x l l'))

/-- La familia de tableros físicos cumple `FamiliaAcotada`: `LeyRed` y `LeyRedB` se le aplican. -/
def LeyFamiliaFis : Prop :=
  ∀ (c K : ℝ) (P : ∀ n, Fin n → Fin n → ℝ), (∀ n, 0 < n → TablaFis c K n (P n)) →
    ∃ K' : ℝ, FamiliaAcotada K' (fun n => lineasFis n) (fun n => campoFis n fun i j => P n i j / n)
      (fun n => (n : ℝ))

/-- (a) Con el campo truncado, n^j por el valor de cada diagrama válido y conexo es una suma finita de redes
de casillas bien formadas, la misma para todas las tablas y todos los n > 0; los coeficientes (signos,
factores de simetría, pesos de nudos, la mitad de la marca, ±1/2 del proyector y θ^k (1 − θ)^{s−k} con su
binomial) quedan en los pesos constantes. -/
def LeyCampoEnCasillas : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo → ∀ (θ : ℝ) (S : ℕ),
    ∃ (N : ℕ) (ρ : Fin N → RedCasillas), (∀ t, (ρ t).Bien) ∧
      ∀ (P : ∀ n, Fin n → Fin n → ℝ) (n : ℕ), 0 < n →
        (n : ℝ) ^ D.coste.toNat * valor (tableroTrunc n (P n) θ S) D = ∑ t, (ρ t).valorRC P n

/-- Una red de casillas bien formada tiene a lo sumo n^d índices: cumple la cota de tamaño de
`EntradaNewton.tabla` y de `RedAcotada` con L = 1. -/
def LeyTamCasillas : Prop :=
  ∀ ρ : RedCasillas, ρ.Bien → ∀ n : ℕ, ((ρ.indices n).card : ℝ) ≤ (n : ℝ) ^ ρ.d

/-! ## 5. (b) L4 -/

/-- lem:centered-mesh con las tablas de (B.1): cada red de casillas bien formada tiene límite con error
o(1/n). -/
def LeyMallaCasillas : Prop :=
  ∀ ρ : RedCasillas, ρ.Bien → ∀ (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ),
    MuestreaPerfil p P → ∃ t : ℝ, ReinasExistencia.Plano (ρ.valorRC P) t

/-- La misma red tiene límite ordinario (suma de Riemann de una función lipschitziana). -/
def LeyLimiteCasillas : Prop :=
  ∀ ρ : RedCasillas, ρ.Bien → ∀ (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ),
    MuestreaPerfil p P → ∃ t : ℝ, Tendsto (ρ.valorRC P) atTop (𝓝 t)

/-- Cotas discretas de las capas de la serie: la capa S, n^j (valor con S + 1 términos − valor con S
términos), está acotada por M_S con Σ M_S < ∞, uniformemente en n, y el valor truncado converge al valor
físico cuando S → ∞. Sólo usa la brecha y el recuento de lem:cost, sin el operador continuo. -/
def LeyCapasAcotadas : Prop :=
  ∀ (c K : ℝ) (P : ∀ n, Fin n → Fin n → ℝ), (∀ n, 0 < n → TablaFis c K n (P n)) →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ (M : ℕ → ℝ) (N₀ : ℕ), Summable M ∧
        (∀ S n : ℕ, N₀ ≤ n → 0 < n → |(n : ℝ) ^ D.coste.toNat *
          (valor (tableroTrunc n (P n) θ (S + 1)) D - valor (tableroTrunc n (P n) θ S) D)| ≤ M S) ∧
        ∀ n : ℕ, N₀ ≤ n → 0 < n →
          Tendsto (fun S => valor (tableroTrunc n (P n) θ S) D) atTop
            (𝓝 (valor (tableroFis n (P n)) D))

/-- La mayorante (B.10) en forma de capas: cada capa tiende a un límite δ_S con n |capa − δ_S| ≤ M_S para
todo n grande, y Σ M_S < ∞. Es la comparación con el operador continuo, (B.5)–(B.7). -/
def LeyMayoranteCampo : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), (∀ n, 0 < n → TablaFis c K n (P n)) →
    MuestreaPerfil p P →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ (δ M : ℕ → ℝ) (N₀ : ℕ), Summable M ∧ ∀ S n : ℕ, N₀ ≤ n → 0 < n →
        (n : ℝ) * |(n : ℝ) ^ D.coste.toNat *
          (valor (tableroTrunc n (P n) θ (S + 1)) D - valor (tableroTrunc n (P n) θ S) D) - δ S| ≤ M S

/-- Variante discreta de la mayorante, sin el operador continuo: comparar cada capa en los tamaños n y 2n.
Con `LeyMallaCasillas` implica `LeyMayoranteCampo` (suma diádica: n |capa(n) − δ_S| ≤ 2 M_S). -/
def LeyMayoranteDiadica : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), (∀ n, 0 < n → TablaFis c K n (P n)) →
    MuestreaPerfil p P →
    ∃ θ₀ : ℝ, 0 < θ₀ ∧ ∀ θ : ℝ, 0 < θ → θ ≤ θ₀ → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ (M : ℕ → ℝ) (N₀ : ℕ), Summable M ∧ ∀ S n : ℕ, N₀ ≤ n → 0 < n →
        (n : ℝ) * |(n : ℝ) ^ D.coste.toNat *
            (valor (tableroTrunc n (P n) θ (S + 1)) D - valor (tableroTrunc n (P n) θ S) D) -
          ((2 * n : ℕ) : ℝ) ^ D.coste.toNat *
            (valor (tableroTrunc (2 * n) (P (2 * n)) θ (S + 1)) D -
              valor (tableroTrunc (2 * n) (P (2 * n)) θ S) D)| ≤ M S

/-- L4 para un diagrama: n^j por su valor en el tablero físico tiene límite con error o(1/n). -/
def LeyL4Diagrama : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), (∀ n, 0 < n → TablaFis c K n (P n)) →
    MuestreaPerfil p P → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ τ : ℝ, ReinasExistencia.Plano (fun n : ℕ => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D) τ

/-- L4 para un diagrama con límite ordinario. -/
def LeyL4DiagramaLimite : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), (∀ n, 0 < n → TablaFis c K n (P n)) →
    MuestreaPerfil p P → ∀ D : Diagrama, D.Valido → D.Conexo →
      ∃ τ : ℝ, Tendsto (fun n : ℕ => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D) atTop (𝓝 τ)

/-- L4: para j ≥ 1, n^j 𝓑_j es, para n > 0, la suma de N productos normalizados c_t ∏_{D ∈ L_t} n^{j_D}
valor(D) de diagramas válidos y conexos con Σ j_D = j (eq:marked-products); cada producto tiene límite τ_t
con error o(1/n), y n^j 𝓑_j tiene límite Σ τ_t con error o(1/n) (cor:mesh-cost). -/
def LeyL4 : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), (∀ n, 0 < n → TablaFis c K n (P n)) →
    MuestreaPerfil p P → ∀ j : ℕ, 1 ≤ j →
    ∃ (N : ℕ) (coef : Fin N → ℝ) (L : Fin N → List Diagrama) (τ : Fin N → ℝ),
      (∀ t, ∀ D ∈ L t, D.Valido ∧ D.Conexo) ∧
      (∀ t, ((L t).map fun D => D.coste.toNat).sum = j) ∧
      (∀ n : ℕ, 0 < n → (n : ℝ) ^ j * B j (tableroFis n (P n)) =
        ∑ t, coef t * ((L t).map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) ∧
      (∀ t, ReinasExistencia.Plano (fun n : ℕ => coef t *
        ((L t).map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) (τ t)) ∧
      ReinasExistencia.Plano (fun n : ℕ => (n : ℝ) ^ j * B j (tableroFis n (P n))) (∑ t, τ t)

/-- L4 con límite ordinario. -/
def LeyL4Limite : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), (∀ n, 0 < n → TablaFis c K n (P n)) →
    MuestreaPerfil p P → ∀ j : ℕ, 1 ≤ j →
    ∃ (N : ℕ) (coef : Fin N → ℝ) (L : Fin N → List Diagrama) (τ : Fin N → ℝ),
      (∀ t, ∀ D ∈ L t, D.Valido ∧ D.Conexo) ∧
      (∀ t, ((L t).map fun D => D.coste.toNat).sum = j) ∧
      (∀ n : ℕ, 0 < n → (n : ℝ) ^ j * B j (tableroFis n (P n)) =
        ∑ t, coef t * ((L t).map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) ∧
      (∀ t, Tendsto (fun n : ℕ => coef t *
        ((L t).map fun D => (n : ℝ) ^ D.coste.toNat * valor (tableroFis n (P n)) D).prod) atTop
          (𝓝 (τ t))) ∧
      Tendsto (fun n : ℕ => (n : ℝ) ^ j * B j (tableroFis n (P n))) atTop (𝓝 (∑ t, τ t))

/-- Las dos entradas que `LeyC2Partes` pide a esta línea, con la forma exacta de sus hipótesis. -/
def LeyFilasC2 : Prop :=
  ∀ (c K : ℝ) (p : ℝ → ℝ → ℝ) (P : ∀ n, Fin n → Fin n → ℝ), (∀ n, 0 < n → TablaFis c K n (P n)) →
    MuestreaPerfil p P →
    (∃ τ₂ : ℝ, ReinasExistencia.Plano (fun n : ℕ => (n : ℝ) ^ 1 * B 1 (tableroFis n (P n))) τ₂) ∧
      ∃ τ₃ : ℝ, Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * B 2 (tableroFis n (P n))) atTop (𝓝 τ₃)

/-! ## 6. Reducciones -/

/-- Las capas acotadas desde la brecha, B.6 y sus cotas, y el recuento de lem:cost. -/
def ReduccionCapas : Prop :=
  LeyConteo → LeyBrechaFis → LeyB6Resto → LeyB6Cotas → LeyCapasAcotadas

/-- La mayorante continua desde la diádica. -/
def ReduccionMayorante : Prop :=
  LeyCampoEnCasillas → LeyMallaCasillas → LeyMayoranteDiadica → LeyMayoranteCampo

/-- L4 con error o(1/n) para un diagrama, por Tannery sobre las capas de la serie. -/
def ReduccionL4Diagrama : Prop :=
  LeyCampoEnCasillas → LeyMallaCasillas → LeyCapasAcotadas → LeyMayoranteCampo → LeyL4Diagrama

/-- L4 con límite ordinario para un diagrama, sin la mayorante (B.10). -/
def ReduccionL4DiagramaLimite : Prop :=
  LeyCampoEnCasillas → LeyLimiteCasillas → LeyCapasAcotadas → LeyL4DiagramaLimite

/-- De los diagramas a 𝓑_j (sumas finitas de lem:cost y productos de componentes marcadas). -/
def ReduccionL4 : Prop := LeyL4Diagrama → LeyL4

/-- Lo mismo con límite ordinario. -/
def ReduccionL4Limite : Prop := LeyL4DiagramaLimite → LeyL4Limite

/-- Las dos filas que pide `LeyC2Partes`. -/
def ReduccionFilasC2 : Prop := LeyL4 → LeyL4Limite → LeyFilasC2

/-! ## 7. Controles -/

/-- Cruces en el tablero de lado 2: la fila 0 y la columna 1 en la casilla (0, 1); la diferencia 0 y la suma
1 no se cortan en una casilla (paridades distintas); la diferencia 0 y la suma 2 se cortan en (1, 1). -/
def ControlCruces : Prop :=
  ∀ x : Fin 2 → Fin 2 → ℝ, cruceFis 2 x (.R, 0) (.C, 1) = x 0 1 ∧ cruceFis 2 x (.D, 0) (.A, 1) = 0 ∧
    cruceFis 2 x (.D, 0) (.A, 2) = x 1 1

/-- Hay 6n − 2 líneas físicas, tantas como etiquetas físicas tiene la parte del predictor (`LeyCardFisico`). -/
def ControlLineas : Prop := ∀ n : ℕ, 0 < n → (todasFis n).card = 6 * n - 2

/-- Una oblicua libre sin cruce da (2n − 1)/n, que no tiene límite con error o(1/n): toda oblicua debe
quedar ligada a una casilla. -/
def ControlOblicuaLibre : Prop := ¬ ∃ t : ℝ, ReinasExistencia.Plano (fun n : ℕ => (2 * (n : ℝ) - 1) / n) t

/-- Valor alterado que debe quedar refutado: la diferencia 0 y la suma 1 no se cortan. -/
def ControlRefutado : Prop := cruceFis 2 (fun _ _ => 1) (.D, 0) (.A, 1) ≠ 1

end ReinasCoste
