import ReinasConjunto.CierreC2Meta
import ReinasEnergia.CasillasMeta
import ReinasL2
import Mathlib.Analysis.Calculus.ContDiff.Basic

/-!
# El bloque de malla: la clase de pesos y sus leyes

Sólo definiciones y enunciados. Una función de etiquetas enteras es *mansa de nivel S* si en cada caja es, salvo
error O(h^S), una suma finita de piezas `h^i · 1_región · G(h, x h)`. La región es una lista de condiciones
enteras afines en las etiquetas y en n: desigualdades y divisibilidades. El peso G es una función de clase
C^(S-i) en todo el espacio, también en la variable h = 1/n. No hay trazas ni caras: una cara es una región
más, y un valor propio en ella es el peso de esa región.
-/
namespace ReinasMalla
open Finset ReinasCoste ReinasConjunto ReinasFila.Fisico ReinasTaylor ReinasGanancia ReinasOperador ReinasL2
noncomputable section
open scoped Classical

/-! ## 1. La clase -/

/-- Forma entera afín c·x + a n + b. -/
def afin {V : Type} [Fintype V] (c : V → ℤ) (a b : ℤ) (n : ℕ) (x : V → ℤ) : ℤ := ∑ v, c v * x v + a * n + b

/-- Condición sobre las etiquetas x y el tamaño n: una forma no negativa, o divisible por m + 1. -/
inductive Atomo (V : Type)
  | positivo (c : V → ℤ) (a b : ℤ)
  | divide (m : ℕ) (c : V → ℤ) (a b : ℤ)

/-- Una pieza: región, potencia de h y peso global en (h, x h). -/
structure Pieza (V : Type) where
  region : List (Atomo V)
  grado : ℕ
  peso : ℝ × (V → ℝ) → ℝ

section Clase
variable {V : Type} [Fintype V]

def Atomo.vale (n : ℕ) (x : V → ℤ) : Atomo V → Prop
  | .positivo c a b => 0 ≤ afin c a b n x
  | .divide m c a b => ((m:ℤ) + 1) ∣ afin c a b n x

/-- El punto (h, x h). -/
def punto (n : ℕ) (x : V → ℤ) : ℝ × (V → ℝ) := (1/(n:ℝ), fun v => (x v : ℝ)/n)

def Pieza.valor (π : Pieza V) (n : ℕ) (x : V → ℤ) : ℝ :=
  if ∀ a ∈ π.region, a.vale n x then (1/(n:ℝ))^π.grado * π.peso (punto n x) else 0

/-- Cada potencia de h ahorra una derivada. Desde el grado S sólo se pide continuidad. -/
def Pieza.Lisa (S : ℕ) (π : Pieza V) : Prop := ContDiff ℝ ((S - π.grado : ℕ) : ℕ∞) π.peso

def EnCaja (K n : ℕ) (x : V → ℤ) : Prop := ∀ v, |x v| ≤ (K:ℤ) * n

/-- Mansa de nivel S: en cada caja |x| ≤ K n es una suma finita de piezas, salvo error O(n^(-S)). -/
def MansaS (S : ℕ) (f : ℕ → (V → ℤ) → ℝ) : Prop :=
  ∀ K : ℕ, ∃ (L : List (Pieza V)) (C : ℝ) (N : ℕ), (∀ π ∈ L, π.Lisa S) ∧ 0 ≤ C ∧
    ∀ n ≥ N, 0 < n → ∀ x, EnCaja K n x → |f n x - (L.map fun π => π.valor n x).sum| ≤ C/(n:ℝ)^S

/-- Mansa de todos los niveles. -/
def MansaN (f : ℕ → (V → ℤ) → ℝ) : Prop := ∀ S, MansaS S f

/-- Mansa salvo una potencia fija de n. Con ella no hay que contar dimensiones. -/
def Mansa (f : ℕ → (V → ℤ) → ℝ) : Prop := ∃ E : ℕ, MansaN (fun n x => f n x / (n:ℝ)^E)

/-- Añade el valor v en la etiqueta nueva. -/
def pon (v : ℤ) (x : V → ℤ) : Option V → ℤ
  | none => v
  | some w => x w

/-- Suma normalizada en la etiqueta nueva, en la caja de radio K n. -/
def sumaCaja (K : ℕ) (f : ℕ → (Option V → ℤ) → ℝ) (n : ℕ) (x : V → ℤ) : ℝ :=
  (1/(n:ℝ)) * ∑ v ∈ Icc (-((K:ℤ)*n)) ((K:ℤ)*n), f n (pon v x)

end Clase

/-- LEY CENTRAL. Sumar una etiqueta en una caja, con el factor 1/n, no saca de la clase ni gasta nivel. -/
def LeySuma : Prop :=
  ∀ {V : Type} [Fintype V] {S : ℕ} {f : ℕ → (Option V → ℤ) → ℝ}, MansaS S f → ∀ K : ℕ, MansaS S (sumaCaja K f)

/-! ## 2. Los objetos físicos como funciones de etiquetas -/

/-- Una tabla de casillas, prolongada por cero a ℤ². La etiqueta `false` es la fila y `true` la columna. -/
def tablaZ (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (x : Bool → ℤ) : ℝ :=
  if h : (0 ≤ x false ∧ x false < n) ∧ 0 ≤ x true ∧ x true < n then
    T n ⟨(x false).toNat, by omega⟩ ⟨(x true).toNat, by omega⟩ else 0

/-- Un núcleo entre líneas, para dos familias fijas. -/
def nucleoZ (A : ∀ _ : ℕ, Fam × ℤ → Fam × ℤ → ℝ) (F F' : Fam) (n : ℕ) (x : Bool → ℤ) : ℝ :=
  A n (F, x false) (F', x true)

/-- La inversa de I + H_n en las líneas físicas, con las masas T/n. -/
def inversaFis (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : Fam × ℤ → Fam × ℤ → ℝ :=
  nucleoDe (1 + matH n fun i j => T n i j / n)⁻¹

/-- La parte de la inversa sin la identidad, por n. -/
def restoFis (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : Fam × ℤ → Fam × ℤ → ℝ :=
  nucleoDe ((n:ℝ) • ((1 + matH n fun i j => T n i j / n)⁻¹ - 1))

/-- El factor del perfil de una línea física, en su nodo, y cero en las demás etiquetas. -/
def factorZ (P : Perfil) (F : Fam) (n : ℕ) (x : Unit → ℤ) : ℝ :=
  if x () ∈ lineasFis n F then
    match F with
    | .R => P.fila (((x () : ℝ) + 1/2)/n)
    | .C => P.columna (((x () : ℝ) + 1/2)/n)
    | .D => P.resta ((x () : ℝ)/n)
    | .A => P.suma (((x () : ℝ) + 1)/n)
  else 0

/-! ## 3. Entradas analíticas -/

/-- Extremos enteros de cada hoja. -/
def iniZ (j : Fin 6) : ℤ := if j = 2 ∨ j = 3 then -1 else 0
def finZ (j : Fin 6) : ℤ := if j.val < 4 then 1 else 2

/-- De la regularidad contra cada vector a la regularidad en norma, con una prolongación a toda la recta. -/
def LeyDebilFuerte : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {a b : ℝ} {p : ℕ} {f : ℝ → E},
    a < b → (∀ u : E, Reg a b p fun x => innerₗ E (f x) u) →
    ∃ g : ℝ → E, ContDiff ℝ (p : ℕ∞) g ∧ ∀ x ∈ Set.Icc a b, f x = g x

/-- El operador físico gana un orden, con los cortes doce veces más finos. -/
def LeyGana : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ (p : ℕ) (f : Linea → ℝ) (v : Espacio), Representa f v →
    (∀ i, Campo (12^p) p (iniZ i) (finZ i) fun s => f (i,s)) →
    ∀ i, Campo (12^(p+1)) (p+1) (iniZ i) (finZ i) fun s => imagen P v (i,s)

/-- El núcleo de la potencia k + 1 del operador, con sus valores puntuales. -/
def iterada {P : Perfil} (hp : Fisico P) : ℕ → Linea → Linea → ℝ
  | 0 => Hfis P
  | k+1 => fun x y => innerₗ Espacio (columnas P x) (((operador hp)^k) (columnas P y))

/-- Las potencias de la matriz muestreada siguen a las del operador con error O(h) en cada entrada. -/
def LeyIteradas : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) (k : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (hn : 0 < n) (i j : Etiqueta n hn),
    |(1/(n:ℝ))^k * ((muestraInv (lineaFis (hn:=hn)) (Hfis P))^(k+1)) i j
      - iterada hp k (lineaFis i) (lineaFis j)| ≤ C/n

/-- La potencia S + 1 aplicada a una columna es, en cada tramo de la malla 1/12^S, una curva C^S global. -/
def LeyPotencias : Prop :=
  ∀ {P : Perfil} (hp : Fisico P) (S : ℕ) (i : Fin 6) (k : ℤ),
    iniZ i * 12^S ≤ k → k + 1 ≤ finZ i * 12^S →
    ∃ g : ℝ → Espacio, ContDiff ℝ (S : ℕ∞) g ∧ ∀ s : ℝ, (k:ℝ) ≤ 12^S * s → 12^S * s ≤ k + 1 →
      ((operador hp)^(S+1)) (columnas P (i,s)) = g s

/-! ## 4. Leyes de entrada y de salida -/

/-- Los cuatro factores del perfil, muestreados en sus líneas, son mansos. -/
def LeyPerfilManso : Prop := ∀ {P : Perfil}, Fisico P → ∀ F, MansaN (factorZ P F)

/-- La inversa con masas mansas y cercanas al perfil es la identidad más h por un núcleo manso. -/
def LeyInversaMansa : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ T : ∀ n, Fin n → Fin n → ℝ, MansaN (tablaZ T) →
    (∃ (a : ℝ) (N : ℕ), 0 ≤ a ∧ ∀ n ≥ N, 0 < n → ∀ i j, |T n i j - ReinasEnergia.peso P i j| ≤ a/(n:ℝ)^2) →
    ∀ F F', MansaN (nucleoZ (restoFis T) F F')

/-- La tabla de Poisson de la raíz es mansa. -/
def LeyMasas : Prop := MansaN (tablaZ tablaRaiz)

/-- El valor de un diagrama en los tableros físicos es manso si lo son las masas y el campo. -/
def LeyDiagramas : Prop :=
  ∀ T : ∀ n, Fin n → Fin n → ℝ, Mansa (tablaZ T) →
    (∀ F F', Mansa (nucleoZ (fun n => campoFis n fun i j => T n i j / n) F F')) →
    ∀ D : Diagrama, Mansa fun n (_ : Empty → ℤ) => valor (tableroFis n (T n)) D

/-- Los coeficientes estacionarios son mansos si lo son las masas y la inversa de la raíz. -/
def LeyEstacionarias : Prop :=
  Mansa (tablaZ tablaRaiz) → (∀ F F', Mansa (nucleoZ (inversaFis tablaRaiz) F F')) →
    ∀ j : ℕ, 1 ≤ j → Mansa fun n (_ : Empty → ℤ) => ReinasEnergia.estacionarios Efis Lfis bfis j n

/-- Una sucesión mansa y acotada tiene corte a cada precisión. -/
def LeyCorte : Prop :=
  ∀ u : ℕ → ℝ, (Mansa fun n (_ : Empty → ℤ) => u n) →
    (∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → |u n| ≤ C) →
    ∀ p, ∃ a, ReinasExistencia.Corte u a p

/-! ## 5. Reducciones -/

def ReduccionPotencias : Prop := LeyDebilFuerte → LeyGana → LeyPotencias
def ReduccionPerfil : Prop := LeyDebilFuerte → LeyPerfilManso
def ReduccionInversa : Prop := LeySuma → LeyPotencias → LeyIteradas → LeyInversaMansa
def ReduccionMasas : Prop := LeySuma → LeyPerfilManso → LeyInversaMansa → LeyMasas
def ReduccionEstacionarias : Prop := LeySuma → LeyEstacionarias

end
end ReinasMalla
