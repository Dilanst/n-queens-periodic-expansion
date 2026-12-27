import ReinasPF.Enunciados
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.DeriveFintype
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.Real.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Los diagramas de las sumas de contracción

Definiciones del artículo 6, apéndice «Local insertions on a rook background»: el párrafo
«The sums B_j», la tabla de pares (eq:pairing), el coste (eq:cost), las sumas U_j y V_j y la suma de
contracción (eq:marked-products). También los grupos, las direcciones con vecina y las salidas de la prueba de
lem:cost («Rank and size»), para enunciar sus dos cotas de grafos.

- Un sitio tiene un puerto en cada familia de un conjunto de tres o cuatro familias y pesa la masa de su
  casilla. Un nudo está en una sola línea, tiene l ≥ 3 puertos numerados y pesa (−1)^{l−1}(l−1)!/l!. Una marca
  tiene un puerto en una línea axial y pesa 1/(2s). Hay a lo sumo una marca.
- Todos los puertos van emparejados. Un par es una identidad o un enlace del campo. La identidad sólo une
  puertos de la misma familia y vale −I entre sitios (o marca), I entre sitio y nudo y cero entre nudos; el
  campo vale d, −d y d.
- Se suma sobre las posiciones de los sitios y sobre las líneas de nudos y marca, coincidencias incluidas, y
  se divide por q! m!.
- El rango es el de las identidades entre las 2q coordenadas de los sitios una vez eliminadas las líneas.

Las funciones de un diagrama fuera de sus puertos, sitios y nudos están normalizadas, de modo que dos
diagramas con los mismos datos son iguales.
-/

namespace ReinasCoste

open Finset

/-! ## Familias, puertos y diagramas -/

/-- Las cuatro familias de líneas: filas, columnas, diagonales de diferencia y de suma. -/
inductive Fam
  | R | C | D | A
  deriving DecidableEq, Fintype, Repr

/-- Código de una familia. -/
def Fam.codigo : Fam → ℕ
  | .R => 0 | .C => 1 | .D => 2 | .A => 3

/-- Coeficientes de la forma lineal de cada familia sobre (fila, columna). -/
def cf : Fam → Fin 2 → ℝ
  | .R => ![1, 0]
  | .C => ![0, 1]
  | .D => ![1, -1]
  | .A => ![1, 1]

/-- Índice de la línea de familia `F` que pasa por la casilla (i, j). -/
def idx (F : Fam) (i j : ℤ) : ℤ :=
  match F with
  | .R => i
  | .C => j
  | .D => i - j
  | .A => i + j

/-- Puertos: de un sitio, en una familia; de un nudo, numerados; el de la marca. -/
inductive Puerto
  | sitio (i : ℕ) (F : Fam)
  | nudo (κ t : ℕ)
  | marca
  deriving DecidableEq

/-- Vértices: sitios, nudos y la marca. -/
inductive Vertice
  | sitio (i : ℕ)
  | nudo (κ : ℕ)
  | marca
  deriving DecidableEq

/-- El vértice de un puerto. -/
def Puerto.vertice : Puerto → Vertice
  | .sitio i _ => .sitio i
  | .nudo κ _ => .nudo κ
  | .marca => .marca

/-- Los puertos de nudo son los de tipo K; los de sitio y de marca, los de tipo S. -/
def Puerto.esNudo : Puerto → Bool
  | .nudo _ _ => true
  | _ => false

/-- Un orden de los puertos, para tomar cada par una sola vez. -/
def Puerto.orden : Puerto → ℕ
  | .sitio i F => 3 * (4 * i + F.codigo)
  | .nudo κ t => 3 * Nat.pair κ t + 1
  | .marca => 2

/-- La columna de la tabla de pares. -/
inductive Tipo
  | identidad | campo
  deriving DecidableEq

/-- Un diagrama con sus sitios ordenados `0 … q − 1` y sus nudos `0 … m − 1`. -/
@[ext] structure Diagrama where
  /-- Número de sitios. -/
  q : ℕ
  /-- Familias de los puertos de cada sitio; vacío desde `q`. -/
  dirs : ℕ → Finset Fam
  /-- Número de nudos. -/
  m : ℕ
  /-- Familia de la línea de cada nudo; `R` desde `m`. -/
  fam : ℕ → Fam
  /-- Número de puertos de cada nudo; cero desde `m`. -/
  puertos : ℕ → ℕ
  /-- La familia de la línea de la marca, si la hay. -/
  marca : Option Fam
  /-- El compañero de cada puerto; fuera de los puertos, el propio puerto. -/
  par : Puerto → Puerto
  /-- La columna de cada par; fuera de los puertos, identidad. -/
  tipo : Puerto → Tipo

namespace Diagrama

variable (D : Diagrama)

/-- Puertos de los sitios. -/
def puertosSitio : Finset Puerto := (range D.q).biUnion fun i => (D.dirs i).image (Puerto.sitio i)

/-- Puertos de los nudos. -/
def puertosNudo : Finset Puerto :=
  (range D.m).biUnion fun κ => (range (D.puertos κ)).image (Puerto.nudo κ)

/-- El puerto de la marca. -/
def puertosMarca : Finset Puerto := if D.marca.isSome then {Puerto.marca} else ∅

/-- Todos los puertos. -/
def Puertos : Finset Puerto := D.puertosSitio ∪ D.puertosNudo ∪ D.puertosMarca

/-- La familia de la línea de un puerto. -/
def famP : Puerto → Fam
  | .sitio _ F => F
  | .nudo κ _ => D.fam κ
  | .marca => D.marca.getD .R

/-- Diagrama válido: puertos de sitio en tres o cuatro familias, nudos de al menos tres puertos, marca axial,
emparejamiento sin puntos fijos, identidades sólo en una misma familia y nunca entre nudos, y normalización. -/
def Valido : Prop :=
  (∀ i < D.q, (D.dirs i).card = 3 ∨ (D.dirs i).card = 4) ∧
  (∀ i, D.q ≤ i → D.dirs i = ∅) ∧
  (∀ κ < D.m, 3 ≤ D.puertos κ) ∧
  (∀ κ, D.m ≤ κ → D.puertos κ = 0 ∧ D.fam κ = .R) ∧
  (∀ F, D.marca = some F → F = .R ∨ F = .C) ∧
  (∀ p ∈ D.Puertos, D.par p ∈ D.Puertos ∧ D.par (D.par p) = p ∧ D.par p ≠ p ∧
      D.tipo (D.par p) = D.tipo p) ∧
  (∀ p, p ∉ D.Puertos → D.par p = p ∧ D.tipo p = .identidad) ∧
  (∀ p ∈ D.Puertos, D.tipo p = .identidad →
      D.famP (D.par p) = D.famP p ∧ ¬ (p.esNudo = true ∧ (D.par p).esNudo = true))

/-- Diagrama conexo: tiene puertos, y todo conjunto de vértices cerrado por los pares que toca un puerto
contiene a todos. -/
def Conexo : Prop :=
  D.Puertos.Nonempty ∧
  ∀ T : Set Vertice, (∀ p ∈ D.Puertos, p.vertice ∈ T → (D.par p).vertice ∈ T) →
    (∃ p ∈ D.Puertos, p.vertice ∈ T) → ∀ p ∈ D.Puertos, p.vertice ∈ T

/-- Los sitios `i` e `i'` están unidos por identidades en la familia `F`: directamente o por un nudo común. -/
def Unido (F : Fam) (i i' : ℕ) : Prop :=
  i < D.q ∧ i' < D.q ∧ F ∈ D.dirs i ∧ F ∈ D.dirs i' ∧
  D.tipo (.sitio i F) = .identidad ∧ D.tipo (.sitio i' F) = .identidad ∧
  (D.par (.sitio i F) = .sitio i' F ∨
    ∃ κ t t', D.par (.sitio i F) = .nudo κ t ∧ D.par (.sitio i' F) = .nudo κ t')

/-- Las coordenadas de los sitios: fila (0) y columna (1). -/
abbrev Coord := Fin D.q × Fin 2

end Diagrama

open Diagrama

/-- La ecuación «los sitios `i` e `i'` están en la misma línea de familia `F`», como forma lineal. -/
def ecu (D : Diagrama) (F : Fam) (i i' : Fin D.q) : D.Coord → ℝ :=
  fun a => (if a.1 = i then cf F a.2 else 0) - (if a.1 = i' then cf F a.2 else 0)

/-- La diferencia de la coordenada `c` de dos sitios. -/
def dif (D : Diagrama) (c : Fin 2) (i i' : Fin D.q) : D.Coord → ℝ :=
  fun a => (if a = (i, c) then 1 else 0) - (if a = (i', c) then 1 else 0)

namespace Diagrama

variable (D : Diagrama)

/-- Las identidades, eliminadas las líneas de nudos y marca. -/
def Ecu : Set (D.Coord → ℝ) := {v | ∃ (F : Fam) (i i' : Fin D.q), D.Unido F i i' ∧ v = ecu D F i i'}

/-- El rango de las identidades. -/
noncomputable def rango : ℕ := Module.finrank ℝ (Submodule.span ℝ D.Ecu)

/-- Las identidades obligan a dos sitios a coincidir en sus dos coordenadas. -/
def Mismo (i i' : Fin D.q) : Prop :=
  dif D 0 i i' ∈ Submodule.span ℝ D.Ecu ∧ dif D 1 i i' ∈ Submodule.span ℝ D.Ecu

open Classical in
/-- El grupo de un sitio. -/
noncomputable def clase (i : Fin D.q) : Finset (Fin D.q) := univ.filter (D.Mismo i)

/-- Los grupos. -/
noncomputable def grupos : Finset (Finset (Fin D.q)) := univ.image D.clase

/-- Número de grupos. -/
noncomputable def p : ℕ := D.grupos.card

open Classical in
/-- Direcciones en que un grupo está unido por identidades a otros grupos. -/
noncomputable def b (g : Finset (Fin D.q)) : ℕ :=
  (univ.filter fun F : Fam => ∃ i ∈ g, ∃ i' ∉ g, D.Unido F i i').card

open Classical in
/-- Nudos libres de identidades con sitios. -/
noncomputable def f : ℕ :=
  ((range D.m).filter fun κ => ¬ ∃ i F t, i < D.q ∧ F ∈ D.dirs i ∧
      D.tipo (.sitio i F) = .identidad ∧ D.par (.sitio i F) = .nudo κ t).card

/-- Enlaces del campo, cada par una vez. -/
def k : ℕ := (D.Puertos.filter fun p => D.tipo p = .campo ∧ p.orden < (D.par p).orden).card

/-- Marca en una identidad. -/
def xb : ℕ := if D.marca.isSome ∧ D.tipo .marca = .identidad then 1 else 0

/-- Marca en un enlace del campo. -/
def xd : ℕ := if D.marca.isSome ∧ D.tipo .marca = .campo then 1 else 0

/-- El coste (eq:cost): j = 𝔯 − q − f + k + x_b. -/
noncomputable def coste : ℤ := (D.rango : ℤ) - D.q - D.f + D.k + D.xb

end Diagrama

/-! ## Las dos cotas de grafos de lem:cost -/

open ReinasPF in
/-- La cota de rango de la prueba de lem:cost: 𝔯 ≥ 2(q − p) + Σ μ(b_i), por veinte. -/
def CotaRango : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo →
    20 * (D.rango : ℤ) ≥ 40 * ((D.q : ℤ) - D.p) + ∑ g ∈ D.grupos, mu20 (D.b g)

open ReinasPF in
/-- El cobro de extremos de la prueba de lem:cost: 2k ≥ Σ D_i + 3f − x_b + x_d, salvo en un grupo cerrado sin
marca ni enlace del campo. -/
def CobroExtremos : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo → ¬ (D.p = 1 ∧ D.k = 0 ∧ D.marca = none) →
    2 * (D.k : ℤ) ≥ ∑ g ∈ D.grupos, salidas g.card (D.b g) + 3 * D.f - D.xb + D.xd

/-! ## El doble cerrado y el segundo ejemplo -/

/-- Dos sitios con los puertos en las familias `S`, emparejados por identidades familia a familia. -/
def dobleCerrado (S : Finset Fam) : Diagrama where
  q := 2
  dirs := fun i => if i < 2 then S else ∅
  m := 0
  fam := fun _ => .R
  puertos := fun _ => 0
  marca := none
  par := fun p => match p with
    | .sitio 0 F => if F ∈ S then .sitio 1 F else .sitio 0 F
    | .sitio 1 F => if F ∈ S then .sitio 0 F else .sitio 1 F
    | p => p
  tipo := fun _ => .identidad

/-- Dos sitios en R, C y D, identidades en los ejes y el campo entre los dos puertos de D. -/
def ejemplo2 : Diagrama where
  q := 2
  dirs := fun i => if i < 2 then {.R, .C, .D} else ∅
  m := 0
  fam := fun _ => .R
  puertos := fun _ => 0
  marca := none
  par := (dobleCerrado {.R, .C, .D}).par
  tipo := fun p => match p with
    | .sitio 0 .D => .campo
    | .sitio 1 .D => .campo
    | _ => .identidad

/-! ## Valor de un diagrama en un tablero -/

/-- Un tablero n × n: líneas libres de cada familia, masas de las casillas, campo entre líneas y escala s. -/
structure Tablero where
  n : ℕ
  lineas : Fam → Finset ℤ
  x : Fin n → Fin n → ℝ
  d : Fam × ℤ → Fam × ℤ → ℝ
  s : ℝ

/-- La línea de familia `F` de una casilla. -/
def Tablero.linea (T : Tablero) (F : Fam) (e : Fin T.n × Fin T.n) : Fam × ℤ :=
  (F, idx F (e.1 : ℤ) (e.2 : ℤ))

/-- Peso de un nudo de l puertos: (−1)^{l−1}(l−1)!/l!. -/
noncomputable def pesoNudo (l : ℕ) : ℝ := (-1) ^ (l - 1) * ((l - 1).factorial : ℝ) / (l.factorial : ℝ)

/-- La delta de dos líneas. -/
def delta (l l' : Fam × ℤ) : ℝ := if l = l' then 1 else 0

namespace Diagrama

variable (D : Diagrama)

/-- Las líneas sobre las que se suma la marca. -/
def lineasMarca (T : Tablero) : Finset ℤ :=
  match D.marca with
  | some F => T.lineas F
  | none => {0}

/-- El peso de la marca. -/
noncomputable def pesoMarca (T : Tablero) : ℝ := if D.marca.isSome then 1 / (2 * T.s) else 1

/-- La línea de un puerto, dadas las posiciones de los sitios y las líneas de nudos y marca. -/
def lineaP (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ) :
    Puerto → Fam × ℤ
  | .sitio i F => if h : i < D.q then T.linea F (pos ⟨i, h⟩) else (F, 0)
  | .nudo κ _ => if h : κ < D.m then (D.fam κ, lam ⟨κ, h⟩) else (D.fam κ, 0)
  | .marca => (D.marca.getD .R, mu)

/-- La entrada de un par (eq:pairing), tomado desde el puerto `pp`. En los pares SK el campo se evalúa con la
línea del sitio o de la marca primero. -/
noncomputable def entrada (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (pp : Puerto) : ℝ :=
  let l := D.lineaP T pos lam mu pp
  let l' := D.lineaP T pos lam mu (D.par pp)
  match D.tipo pp, pp.esNudo, (D.par pp).esNudo with
  | .identidad, false, false => -delta l l'
  | .identidad, true, true => 0
  | .identidad, _, _ => delta l l'
  | .campo, false, true => -T.d l l'
  | .campo, true, false => -T.d l' l
  | .campo, _, _ => T.d l l'

/-- Un puerto de cada par. -/
def primeros : Finset Puerto := D.Puertos.filter fun p => p.orden < (D.par p).orden

end Diagrama

/-- El valor de un diagrama: suma sobre posiciones y líneas, dividida por q! m!. -/
noncomputable def valor (T : Tablero) (D : Diagrama) : ℝ :=
  (1 / ((D.q.factorial : ℝ) * D.m.factorial)) *
    ∑ pos : Fin D.q → Fin T.n × Fin T.n,
      ∑ lam ∈ Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ)),
        ∑ mu ∈ D.lineasMarca T,
          (∏ i, T.x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca T *
            ∏ pp ∈ D.primeros, D.entrada T pos lam mu pp

/-! ## Las sumas de contracción -/

/-- U_j: suma sobre los diagramas conexos sin marca de coste j. -/
noncomputable def U (j : ℕ) (T : Tablero) : ℝ :=
  ∑' D : {D : Diagrama // D.Valido ∧ D.Conexo ∧ D.marca = none ∧ D.coste = j}, valor T D.1

/-- V_j: suma sobre los diagramas conexos con una marca de coste j. -/
noncomputable def V (j : ℕ) (T : Tablero) : ℝ :=
  ∑' D : {D : Diagrama // D.Valido ∧ D.Conexo ∧ D.marca ≠ none ∧ D.coste = j}, valor T D.1

/-- Las composiciones de j en v partes positivas. -/
def composiciones : ℕ → ℕ → List (List ℕ)
  | 0, j => if j = 0 then [[]] else []
  | v + 1, j => (List.range j).flatMap fun i => (composiciones v (j - (i + 1))).map ((i + 1) :: ·)

/-- La suma de contracción de coste j (eq:marked-products). -/
noncomputable def B (j : ℕ) (T : Tablero) : ℝ :=
  U j T + ∑ v ∈ Icc 1 j, ((-1) ^ (v - 1) / (v : ℝ)) *
    ((composiciones v j).map fun c => (c.map fun i => V i T).prod).sum

end ReinasCoste
