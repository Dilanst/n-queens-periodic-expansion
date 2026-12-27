import ReinasMalla.UnionMalla

/-!
# El tercer coeficiente: enunciado objetivo y leyes

Sólo definiciones y enunciados. El camino es el de los desplazamientos paralelos: una suma en un retículo se
compara con la del tablero n + 2 después de mover las etiquetas en un vector entero que deja quietas las
caras que
están cerca. Al repetirlo, todo lo que no sea una esquina con contenido tres queda en O(n^(-3)). No se calculan
límites ni se desarrolla la inversa en serie de potencias.
-/
namespace ReinasTercero
open Finset ReinasCoste ReinasConjunto ReinasFila.Fisico ReinasTaylor ReinasGanancia ReinasOperador ReinasL2
open ReinasEstabilidad ReinasMalla
open ReinasEnergia (estacionarios)
noncomputable section
open scoped Classical

/-! ## 1. El enunciado objetivo -/

/-- El perfil en un punto del cuadrado. -/
def pP (P : Perfil) (r c : ℝ) : ℝ := (P.fila r * P.columna c) * (P.resta (r-c) * P.suma (r+c))

/-- J_R de `eq:JR-JD`. -/
def JR (P : Perfil) : ℝ := ∫ c in (0:ℝ)..(1/3), pP P (2/3) c * pP P (2/3) (c+2/3) * pP P 0 c * pP P 1 (c+1/3)

/-- J_D de `eq:JR-JD`. -/
def JD (P : Perfil) : ℝ := ∫ r in (0:ℝ)..(2/3), pP P r (1/3) * pP P (r+1/3) (2/3) * pP P r 1 * pP P (r+1/3) 0

/-- b₃ = (8 J_R + 4 J_D)/3. -/
def b3 (P : Perfil) : ℝ := (8 * JR P + 4 * JD P)/3

/-- χ₃(z) = 1 si 3 ∣ z y 0 si no, menos un tercio. -/
def chi (z : ℤ) : ℝ := (if (3:ℤ) ∣ z then 1 else 0) - 1/3

/-- `thm:third` para la única serie del desarrollo. El perfil físico existe, y para él
b₃ > 0 y c₃(z) = K₃ + B₂ (-1)^z + b₃ χ₃(z) en todo entero z. No se dan fórmulas de K₃ ni de B₂. -/
def TercerCoeficiente : Prop :=
  (∃ P, Fisico P ∧ Normal P) ∧ (∃! c, RevisionMallas.EsSerie c) ∧
  ∀ P, Fisico P → Normal P → 0 < b3 P ∧ ∃ K₃ B₂ : ℝ, ∀ c, RevisionMallas.EsSerie c →
    ∀ z : ℤ, c 3 z = K₃ + B₂ * (-1)^z + b3 P * chi z

/-! ## 2. Sucesiones que en los primeros órdenes sólo ven la paridad -/

/-- Diferencia de paso dos. -/
def dif2 (u : ℕ → ℝ) (n : ℕ) : ℝ := u (n+2) - u n

/-- Alguna diferencia iterada de paso dos es O(n^(-m)). -/
def Pares (m : ℕ) (u : ℕ → ℝ) : Prop := ∃ K : ℕ, ReinasExistencia.ErrorO m (dif2^[K] u)

/-! ## 3. Las doce parejas de contenido tres -/

/-- Dos sitios de tres puertos en una línea común de la familia F, unidos por una identidad, y dos enlaces del
campo: la línea X del primero con la Y del segundo, y la X' con la Y'. -/
def cruzado (F X Y X' Y' : Fam) : Diagrama where
  q := 2
  dirs := fun i => if i = 0 then {F,X,X'} else if i = 1 then {F,Y,Y'} else ∅
  m := 0
  fam := fun _ => .R
  puertos := fun _ => 0
  marca := none
  par := fun p => match p with
    | .sitio 0 G => if G = F then .sitio 1 F else if G = X then .sitio 1 Y else
      if G = X' then .sitio 1 Y' else p
    | .sitio 1 G => if G = F then .sitio 0 F else if G = Y then .sitio 0 X else
      if G = Y' then .sitio 0 X' else p
    | p => p
  tipo := fun p => match p with
    | .sitio 0 G => if G = X ∨ G = X' then .campo else .identidad
    | .sitio 1 G => if G = Y ∨ G = Y' then .campo else .identidad
    | _ => .identidad

/-- Familias de las doce parejas: la línea común y los dos cruces, primero del primer sitio al segundo. -/
def datosDoce : Fin 12 → Fam × (Fam × Fam) × (Fam × Fam) := ![
  (.R,(.C,.D),(.D,.A)), (.R,(.C,.A),(.A,.D)), (.R,(.D,.C),(.A,.D)), (.R,(.D,.A),(.A,.C)),
  (.C,(.R,.D),(.D,.A)), (.C,(.R,.A),(.A,.D)), (.C,(.D,.R),(.A,.D)), (.C,(.D,.A),(.A,.R)),
  (.D,(.R,.A),(.A,.R)), (.D,(.C,.A),(.A,.C)), (.A,(.R,.D),(.D,.R)), (.A,(.C,.D),(.D,.C))]

def doce (i : Fin 12) : Diagrama :=
  let d := datosDoce i; cruzado d.1 d.2.1.1 d.2.1.2 d.2.2.1 d.2.2.2

/-- Lo que aporta cada pareja a b₃: J_R/3 las ocho axiales y J_D/3 las cuatro oblicuas. -/
def aporte (P : Perfil) (i : Fin 12) : ℝ := if i.val < 8 then JR P/3 else JD P/3

/-- n^j por el valor de un diagrama en el tablero físico de la raíz. -/
def valorN (j : ℕ) (D : Diagrama) (n : ℕ) : ℝ := (n:ℝ)^j * valor (tableroFis n (tablaRaiz n)) D

/-! ## 4. Las tres leyes de llegada -/

/-- Las tres primeras filas estacionarias sólo ven la paridad en los órdenes que entran en c₃. -/
def LeyEstacionariasPares : Prop := ∀ j : ℕ, 1 ≤ j → j ≤ 3 → Pares (4-j) (estacionarios Efis Lfis bfis j)

/-- Un diagrama de coste uno, con marca o sin ella, que no sea una de las doce parejas sólo ve la paridad. -/
def LeyDiagramasPares : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo → D.coste = 1 → (∀ i, D ≠ doce i) → Pares 3 (valorN 1 D)

/-- Cada una de las doce parejas ve además χ₃, con su aporte. -/
def LeyDoce : Prop :=
  ∀ P, Fisico P → Normal P → ∀ i, Pares 3 fun n => valorN 1 (doce i) n - aporte P i * chi n/(n:ℝ)^2

/-! ## 5. Sumas en un retículo y pesos regulares -/

section Reticulo
variable {V : Type} [Fintype V] {E : Type} [NormedAddCommGroup E]

/-- La forma entera c·x + a n + b. -/
structure Cara (V : Type) where
  c : V → ℤ
  a : ℤ
  b : ℤ

def Cara.en (F : Cara V) (n : ℕ) (x : V → ℤ) : ℤ := afin F.c F.a F.b n x

/-- Lo que cambia la forma al pasar de (n, x) a (n + 2, x + s). Es cero cuando s es paralelo a la cara. -/
def Cara.sube (F : Cara V) (s : V → ℤ) : ℤ := ∑ v, F.c v * s v + 2*F.a

/-- Dos caras cuyas direcciones no son proporcionales. -/
def Libres (F G : Cara V) : Prop := ∃ v w, F.c v * G.c w ≠ F.c w * G.c v

/-- Etiquetas V con sus caras (F ≥ 0), sus condiciones de paridad (2 ∣ π·x + e), los muros donde los pesos sólo
son lipschitzianos y las mallas donde sólo se controlan dos diferencias. -/
structure Red (V : Type) where
  caras : List (Cara V)
  pares : List ((V → ℤ) × ℤ)
  muros : List (Cara V)
  mallas : List (Cara V)

/-- La región: todas las caras y todas las paridades. -/
def Red.dentro (R : Red V) (n : ℕ) (x : V → ℤ) : Prop :=
  (∀ F ∈ R.caras, 0 ≤ F.en n x) ∧ ∀ π ∈ R.pares, (2:ℤ) ∣ ∑ v, π.1 v * x v + π.2

/-- Un desplazamiento lícito conserva las paridades. -/
def Red.licito (R : Red V) (s : V → ℤ) : Prop := ∀ π ∈ R.pares, (2:ℤ) ∣ ∑ v, π.1 v * s v

/-- Un paso: del tablero n en x al tablero n + 2 en x + s. -/
def avance (s : V → ℤ) (g : ℕ → (V → ℤ) → E) (n : ℕ) (x : V → ℤ) : E := g (n+2) (fun v => x v + s v) - g n x

/-- Peso regular en la región. Todo se pide sólo con los puntos dentro de ella.
r0: acotado. r1: un paso lícito cuesta O(1/n), también al cruzar muros. r2: dos pasos lícitos cuestan O(1/n²),
salvo cerca de un muro al que no sean los dos paralelos. r3: k pasos con las etiquetas quietas cuestan O(1/n³),
lejos de muros y mallas; k depende del peso. -/
def Regular (R : Red V) (g : ℕ → (V → ℤ) → E) : Prop :=
  ∃ k : ℕ, ∀ B : ℕ, ∃ (C : ℝ) (M : ℤ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ x : V → ℤ,
    (R.dentro n x → ‖g n x‖ ≤ C) ∧
    (∀ s : V → ℤ, (∀ v, |s v| ≤ B) → R.licito s → R.dentro n x → R.dentro (n+2) (fun v => x v + s v) →
      ‖avance s g n x‖ ≤ C/n) ∧
    (∀ s t : V → ℤ, (∀ v, |s v| ≤ B) → (∀ v, |t v| ≤ B) → R.licito s → R.licito t → R.dentro n x →
      R.dentro (n+2) (fun v => x v + s v) → R.dentro (n+2) (fun v => x v + t v) →
      R.dentro (n+4) (fun v => x v + s v + t v) →
      (∀ W ∈ R.muros, M < |W.en n x| ∨ (W.sube s = 0 ∧ W.sube t = 0)) →
      ‖avance t (avance s g) n x‖ ≤ C/(n:ℝ)^2) ∧
    ((∀ i ≤ k, R.dentro (n+2*i) x) → (∀ W ∈ R.muros ++ R.mallas, M < |W.en n x|) →
      ‖(avance fun _ => 0)^[k] g n x‖ ≤ C/(n:ℝ)^3)

/-- La suma normalizada de un peso real en la región, dentro de la caja de radio K n. -/
def Red.suma (R : Red V) (K : ℕ) (g : ℕ → (V → ℤ) → ℝ) (n : ℕ) : ℝ :=
  (1/(n:ℝ))^Fintype.card V * ∑ x ∈ cajaT V K n, if R.dentro n x then g n x else 0

/-- Junto a la esquina F = u, G = v el peso suma, normalizado, O(1/n). -/
def EsquinaChica (R : Red V) (K : ℕ) (g : ℕ → (V → ℤ) → ℝ) (F G : Cara V) : Prop :=
  ∀ M : ℕ, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ u v : ℕ, u ≤ M → v ≤ M →
    |(1/(n:ℝ))^(Fintype.card V-2) *
      ∑ x ∈ cajaT V K n, if R.dentro n x ∧ F.en n x = u ∧ G.en n x = v then g n x else 0| ≤ C/n

end Reticulo

/-- LEY CENTRAL (desplazamientos paralelos). Si hay desplazamiento lícito paralelo a cada cara, a cada muro y
a cada
pareja de caras no proporcionales, o si el peso es chico junto a esa esquina, la suma sólo ve la paridad. -/
def LeyParalelos : Prop :=
  ∀ {V : Type} [Fintype V] (R : Red V) (K : ℕ) (g : ℕ → (V → ℤ) → ℝ),
    (∀ n x, 0 < n → R.dentro n x → EnCaja K n x) → (∀ W ∈ R.muros ++ R.mallas, W.c ≠ 0) → Regular R g →
    (∀ F ∈ R.caras, ∃ s, R.licito s ∧ F.sube s = 0) →
    (∀ W ∈ R.muros, ∃ s, R.licito s ∧ W.sube s = 0) →
    (∀ F ∈ R.caras, ∀ G ∈ R.caras, Libres F G →
      (∃ s, R.licito s ∧ F.sube s = 0 ∧ G.sube s = 0) ∨ EsquinaChica R K g F G) →
    Pares 3 (R.suma K g)

/-! ## 6. Líneas y casillas -/

def Oblicua (F : Fam) : Prop := F = .D ∨ F = .A

/-- El rango de la etiqueta v como línea de la familia F. -/
def rangoCaras {V : Type} (F : Fam) (v : V) : List (Cara V) :=
  match F with
  | .R => [⟨Pi.single v 1,0,0⟩,⟨Pi.single v (-1),1,-1⟩]
  | .C => [⟨Pi.single v 1,0,0⟩,⟨Pi.single v (-1),1,-1⟩]
  | .D => [⟨Pi.single v 1,1,-1⟩,⟨Pi.single v (-1),1,-1⟩]
  | .A => [⟨Pi.single v 1,0,0⟩,⟨Pi.single v (-1),2,-2⟩]

/-- Muros de una etiqueta oblicua: la línea central y las dos líneas extremas, que casi no tienen casillas. -/
def rangoMuros {V : Type} (F : Fam) (v : V) : List (Cara V) :=
  match F with
  | .D => [⟨Pi.single v 1,0,0⟩,⟨Pi.single v 1,-1,0⟩,⟨Pi.single v 1,1,0⟩]
  | .A => [⟨Pi.single v 1,-1,1⟩,⟨Pi.single v 1,0,0⟩,⟨Pi.single v 1,-2,2⟩]
  | _ => []

/-- Una línea de la familia F. -/
def redLinea (F : Fam) (mallas : List (Cara Unit)) : Red Unit := ⟨rangoCaras F (),[],rangoMuros F (),mallas⟩

/-- Una línea de la familia F, y si es oblicua, de paridad fija. -/
def redLineaPar (F : Fam) (e : ℤ) (mallas : List (Cara Unit)) : Red Unit :=
  ⟨rangoCaras F (),if Oblicua F then [(fun _ => 1,e)] else [],rangoMuros F (),mallas⟩

/-- Una casilla: `false` es la fila y `true` la columna, como en `tablaZ`. -/
def redCasilla (mallas : List (Cara Bool)) : Red Bool :=
  let r : Bool → ℤ := fun b => if b then 0 else 1
  let c : Bool → ℤ := fun b => if b then 1 else 0
  ⟨[⟨r,0,0⟩,⟨-r,1,-1⟩,⟨c,0,0⟩,⟨-c,1,-1⟩],[],
    [⟨r-c,0,0⟩,⟨r-c,-1,0⟩,⟨r-c,1,0⟩,⟨r+c,-1,1⟩,⟨r+c,0,0⟩,⟨r+c,-2,2⟩],mallas⟩

/-- Tabla de casillas regular, con unas mallas cualesquiera. -/
def TablaRegular (T : ∀ n, Fin n → Fin n → ℝ) : Prop :=
  ∃ mallas, (∀ W ∈ mallas, W.c ≠ 0) ∧ Regular (redCasilla mallas) (tablaZ T)

/-- Vector de líneas regular en cada familia. -/
def LineaRegular (u : ∀ n, LinFis n → ℝ) : Prop :=
  ∀ F, ∃ mallas, (∀ W ∈ mallas, W.c ≠ 0) ∧ Regular (redLinea F mallas) (ma_Vec u F)

/-- El margen normalizado de una tabla regular es regular. -/
def LeyMargen : Prop :=
  ∀ T : ∀ n, Fin n → Fin n → ℝ, TablaRegular T → LineaRegular fun n l => ma_Mar n (T n) l.val

/-- La suma normalizada en las líneas de una familia y una paridad, con valores en un espacio normado. -/
def LeySumaLineas : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Fam) (e : ℤ) (mallas : List (Cara Unit))
    (g : ℕ → (Unit → ℤ) → E), (∀ W ∈ mallas, W.c ≠ 0) → Regular (redLineaPar F e mallas) g →
    Regular (⟨[],[],[],[]⟩ : Red Empty) fun n _ =>
      (1/(n:ℝ)) • ∑ v ∈ lineasFis n F, if Oblicua F → (2:ℤ) ∣ v+e then g n (fun _ => v) else 0

/-- Los cuatro factores del perfil y las columnas de las potencias del operador son regulares: lo único que
hay en los cortes artificiales de la biblioteca son mallas, no muros. Las columnas se leen en una hoja fija, la de
la etiqueta e, y en el nodo de una etiqueta cualquiera: así valen también los pasos impares. -/
def LeyPerfilRegular : Prop :=
  ∀ {P : Perfil} (hp : Fisico P),
    (∀ F, ∃ mallas, (∀ W ∈ mallas, W.c ≠ 0) ∧
      Regular (redLinea F mallas) fun n (x : Unit → ℤ) => ma_Fac P n (F,x ())) ∧
    ∀ (S : ℕ), 3 ≤ S → ∀ F e, ∃ mallas, (∀ W ∈ mallas, W.c ≠ 0) ∧
      Regular (redLinea F mallas) fun n (x : Unit → ℤ) =>
        ((operador hp)^(S+1)) (columnas P (hojaL F e,(nodoL n (F,x ())).2))

/-! ## 7. La inversa -/

/-- La inversa de I + H_n con las masas T/n. -/
def inversaT (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  (1 + matH n fun i j => T n i j/n)⁻¹

/-- La inversa, aplicada a un vector de líneas regular, da otro. -/
def LeyInversaRegular : Prop :=
  ∀ {P : Perfil}, Fisico P → ∀ T : ∀ n, Fin n → Fin n → ℝ, TablaRegular T →
    (∃ (a : ℝ) (N : ℕ), 0 ≤ a ∧ ∀ n ≥ N, 0 < n → ∀ i j, |T n i j - ReinasEnergia.peso P i j| ≤ a/(n:ℝ)^2) →
    ∀ m : ∀ n, LinFis n → ℝ, LineaRegular m → LineaRegular fun n => (inversaT T n).mulVec (m n)

/-- La tabla de Poisson de la raíz es regular. -/
def LeyMasasRegular : Prop := TablaRegular tablaRaiz

/-- Un hilo entre una línea de F y otra de G: etiquetas interiores Y, con sus caras interiores, y un peso. En
las
etiquetas `inl false` e `inl true` están las dos líneas de los extremos. -/
structure Hilo (F G : Fam) where
  Y : Type
  [finito : Fintype Y]
  red : Red (Bool ⊕ Y)
  radio : ℕ
  peso : ℕ → (Bool ⊕ Y → ℤ) → ℝ
  fila : Y → ℤ
  columna : Y → ℤ

attribute [instance] Hilo.finito

/-- Lo que se mueve una línea de cada familia cuando las casillas suben (a, b). -/
def sigue : Fam → ℤ → ℤ → ℤ
  | .R, a, _ => a
  | .C, _, b => b
  | .D, a, b => a-b
  | .A, a, b => a+b

namespace Hilo
variable {F G : Fam} (h : Hilo F G)

/-- El desplazamiento global: todas las casillas del hilo suben (a, b). -/
def global (a b : ℤ) : Bool ⊕ h.Y → ℤ
  | .inl false => sigue F a b
  | .inl true => sigue G a b
  | .inr y => a * h.fila y + b * h.columna y

/-- La red con el rango de los dos extremos: ahí es donde el peso tiene que ser regular. -/
def redT : Red (Bool ⊕ h.Y) :=
  { h.red with caras := h.red.caras ++ rangoCaras F (.inl false) ++ rangoCaras G (.inl true) }

/-- El núcleo que define el hilo: la suma normalizada en las etiquetas interiores. -/
def valor (n : ℕ) (l m : ℤ) : ℝ :=
  let z : (h.Y → ℤ) → Bool ⊕ h.Y → ℤ := fun y => Sum.elim (fun b => if b then m else l) y
  (1/(n:ℝ))^Fintype.card h.Y * ∑ y ∈ cajaT h.Y h.radio n, if h.red.dentro n (z y) then h.peso n (z y) else 0

/-- Bien formado: región acotada, muros y mallas con dirección, y peso regular. -/
def Bien : Prop :=
  (∀ n x, 0 < n → h.redT.dentro n x → EnCaja h.radio n x) ∧
  (∀ W ∈ h.red.muros ++ h.red.mallas, W.c ≠ 0) ∧ Regular h.redT h.peso

/-- Desplazamiento par en los extremos dados. -/
def Con (s : Bool ⊕ h.Y → ℤ) (u v : ℤ) : Prop := h.red.licito s ∧ s (.inl false) = 2*u ∧ s (.inl true) = 2*v

/-- Hilo suelto. Hay sitio para llevar una cara interior, o dos, a la posición que se quiera.
S0: si los extremos oblicuos se mueven un número par, el interior puede quedarse quieto.
S1: cada cara tiene un desplazamiento paralelo para cualesquiera extremos pares.
S2: cada pareja de caras lo tiene también, o se mueve en bloque con las casillas.
S3: cada muro se mueve en bloque con las casillas. -/
def Suelto : Prop :=
  (∀ s : Bool ⊕ h.Y → ℤ, (∀ y, s (.inr y) = 0) → (Oblicua F → (2:ℤ) ∣ s (.inl false)) →
    (Oblicua G → (2:ℤ) ∣ s (.inl true)) → h.red.licito s) ∧
  (∀ C ∈ h.red.caras, ∀ u v, ∃ s, h.Con s u v ∧ C.sube s = 0) ∧
  (∀ C ∈ h.red.caras, ∀ C' ∈ h.red.caras, Libres C C' →
    (∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), h.red.licito (h.global a b) ∧
      C.sube (h.global a b) = 0 ∧ C'.sube (h.global a b) = 0) ∨
    ∀ u v, ∃ s, h.Con s u v ∧ C.sube s = 0 ∧ C'.sube s = 0) ∧
  ∀ W ∈ h.red.muros, ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ),
    h.red.licito (h.global a b) ∧ W.sube (h.global a b) = 0

end Hilo

/-- La masa, por n, de la casilla donde se cortan dos líneas de familias distintas; cero si no la hay. -/
def cruceM (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) (l m : Fam × ℤ) : ℝ := cruceFis n (T n) l m

/-- n veces el campo de la raíz es el cruce directo, menos los cruces por una línea intermedia, más una suma
finita de hilos sueltos, con error O(1/n³). -/
def LeyHilos : Prop :=
  ∀ F G : Fam, ∃ L : List (Hilo F G), (∀ h ∈ L, h.Bien ∧ h.Suelto) ∧ ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n ≥ N, 0 < n → ∀ l ∈ lineasFis n F, ∀ m ∈ lineasFis n G,
      |(n:ℝ) * campoFis n (fun i j => tablaRaiz n i j/n) (F,l) (G,m) -
        (cruceM tablaRaiz n (F,l) (G,m)
          - (1/(n:ℝ)) * ∑ p ∈ todasFis n, cruceM tablaRaiz n (F,l) p * cruceM tablaRaiz n p (G,m)
          + (L.map fun h => h.valor n l m).sum)| ≤ C/(n:ℝ)^3

/-- Un eslabón de una traza: un vector de líneas regular por la matriz de cruces de una tabla regular, o por el
proyector axial. -/
structure Eslabon where
  m : ∀ n, LinFis n → ℝ
  tabla : Option (∀ n, Fin n → Fin n → ℝ)

def Eslabon.Bien (e : Eslabon) : Prop := LineaRegular e.m ∧ ∀ T, e.tabla = some T → TablaRegular T

def Eslabon.matriz (e : Eslabon) (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  Matrix.diagonal (e.m n) * match e.tabla with
    | some T => Matrix.of fun a b => cruceFis n (fun i j => T n i j/n) a.val b.val
    | none => matE n

/-- Las trazas de productos de la inversa y eslabones sólo ven la paridad. -/
def LeyLazos : Prop :=
  ∀ L : List Eslabon, L ≠ [] → (∀ e ∈ L, e.Bien) →
    Pares 3 fun n => Matrix.trace (L.map fun e => inversaT tablaRaiz n * e.matriz n).prod

/-! ## 8. La parte finita -/

/-- Las formas que pueden tener las raíces de un diagrama de coste uno: una; dos libres; dos en una línea de la
familia F; cuatro en los vértices de un rombo (`false`) o de un cuadrado de lados paralelos a los ejes (`true`),
con sus dos diagonales. En el rombo los lados son oblicuos y las diagonales, una fila y una columna; en el
cuadrado, al revés. -/
inductive Forma
  | una | dos | linea (F : Fam) | cuatro (t : Bool)
  deriving DecidableEq

/-- Cuántas raíces. -/
def Forma.raices : Forma → ℕ
  | .una => 1 | .dos => 2 | .linea _ => 2 | .cuatro _ => 4

/-- Paso por una línea de cada familia. -/
def rumbo : Fam → ℤ × ℤ
  | .R => (0,1) | .C => (1,0) | .D => (1,1) | .A => (1,-1)

/-- La casilla de cada raíz en función de las variables libres. -/
def Forma.casilla (φ : Forma) (k : ℕ) (x : Fin 4 → ℤ) : ℤ × ℤ :=
  match φ, k with
  | .dos, 1 => (x 2,x 3)
  | .linea F, 1 => (x 0 + x 2 * (rumbo F).1,x 1 + x 2 * (rumbo F).2)
  | .cuatro false, 1 => (x 0 + x 2,x 1 - x 2)
  | .cuatro false, 2 => (x 0 + 2 * x 2,x 1)
  | .cuatro false, 3 => (x 0 + x 2,x 1 + x 2)
  | .cuatro true, 1 => (x 0,x 1 + x 2)
  | .cuatro true, 2 => (x 0 + x 2,x 1)
  | .cuatro true, 3 => (x 0 + x 2,x 1 + x 2)
  | _, _ => (x 0,x 1)

/-- Las posiciones que cumplen todas las identidades entre sitios. -/
def Cumple (D : Diagrama) (pos : Fin D.q → ℤ × ℤ) : Prop :=
  ∀ (F : Fam) (i j : Fin D.q), D.Unido F i j → idx F (pos i).1 (pos i).2 = idx F (pos j).1 (pos j).2

/-- Todo diagrama de coste uno con sitios tiene una de esas formas. Con más de una raíz no hay nudo libre ni
marca;
con una, a lo sumo uno de los dos; con cuatro no hay enlaces; y dos en una línea con dos enlaces son dos
sitios de
tres puertos sin nudos. -/
def LeyForma : Prop :=
  ∀ D : Diagrama, D.Valido → D.Conexo → D.coste = 1 → 0 < D.q →
    ∃ (φ : Forma) (ρ : Fin D.q → ℕ), (∀ i, ρ i < φ.raices) ∧ (∀ k < φ.raices, ∃ i, ρ i = k) ∧
      (∀ pos, Cumple D pos ↔ ∃ x, ∀ i, pos i = φ.casilla (ρ i) x) ∧
      (φ ≠ .una → D.f = 0 ∧ D.marca = none) ∧
      (φ = .una → D.f + (if D.marca.isSome then 1 else 0) ≤ 1) ∧
      ((∃ t, φ = .cuatro t) → D.k = 0) ∧
      ((∃ F, φ = .linea F) → D.k = 2 → D.q = 2 ∧ D.m = 0 ∧ ∀ i < 2, (D.dirs i).card = 3)

/-- El perfil físico tiene las simetrías del cuadrado. -/
def LeySimetria : Prop :=
  ∀ P, Fisico P → Normal P → ∀ r ∈ Set.Icc (0:ℝ) 1, ∀ c ∈ Set.Icc (0:ℝ) 1,
    pP P c r = pP P r c ∧ pP P (1-r) c = pP P r c

/-! ## 9. Reducciones -/

def ReduccionInversa : Prop := LeyMargen → LeySumaLineas → LeyPerfilRegular → LeyInversaRegular
def ReduccionMasasRegular : Prop := LeyMargen → LeyPerfilRegular → LeyInversaRegular → LeyMasasRegular
def ReduccionHilos : Prop := LeyPerfilRegular → LeyMasasRegular → LeyHilos
def ReduccionLazos : Prop := LeyParalelos → LeyPerfilRegular → LeyMasasRegular → LeyLazos
def ReduccionEstacionariasPares : Prop :=
  LeyParalelos → LeyMargen → LeyInversaRegular → LeyMasasRegular → LeyLazos → LeyEstacionariasPares
def ReduccionDiagramasPares : Prop :=
  LeyParalelos → LeyMasasRegular → LeyHilos → LeyForma → LeyDiagramasPares
def ReduccionDoce : Prop := LeyParalelos → LeyMasasRegular → LeyHilos → LeySimetria → LeyDoce

end
end ReinasTercero
