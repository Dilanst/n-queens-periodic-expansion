import ReinasTercero.DoceMeta

/-! # Armazones: sumas con enlaces del campo entre líneas

Un armazón es una suma normalizada en una red, con un peso regular y varios enlaces del campo de la raíz entre
dos líneas. Los diagramas de coste uno y las trazas cerradas de la inversa son sumas finitas de armazones.
Aquí van las definiciones, la ley que dice cuándo un armazón sólo ve la paridad y los enunciados de las partes
que la usan. Sólo definiciones y uniones; ninguna ley se demuestra aquí. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

/-! ## 1. Hilos sin muros ni mallas degenerados -/

/-- Ningún muro ni malla del hilo queda quieto en todos los desplazamientos en bloque: así su forma no se anula
al leer los dos extremos en otras etiquetas. -/
def Hilo.Transversal {F G : Fam} (h : Hilo F G) : Prop :=
  ∀ W ∈ h.red.muros ++ h.red.mallas, ∃ a b : ℤ, co_val W.c (h.global a b) ≠ 0

/-- `LeyHilos` con hilos además transversales. -/
def LeyHilosFuerte : Prop :=
  ∀ F G : Fam, ∃ L : List (Hilo F G), (∀ h ∈ L, h.Bien ∧ h.Suelto ∧ h.Transversal) ∧ ∃ (C : ℝ) (N : ℕ),
    0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ l ∈ lineasFis n F, ∀ m ∈ lineasFis n G,
      |(n:ℝ) * campoFis n (fun i j => tablaRaiz n i j/n) (F,l) (G,m) -
        (cruceM tablaRaiz n (F,l) (G,m)
          - (1/(n:ℝ)) * ∑ p ∈ todasFis n, cruceM tablaRaiz n (F,l) p * cruceM tablaRaiz n p (G,m)
          + (L.map fun h => h.valor n l m).sum)| ≤ C/(n:ℝ)^3

theorem hilosDeFuerte (h : LeyHilosFuerte) : LeyHilos := fun F G => by
  obtain ⟨L,hL,r⟩ := h F G
  exact ⟨L,fun h hh => ⟨(hL h hh).1,(hL h hh).2.1⟩,r⟩

/-! ## 2. Armazones -/

/-- Una línea dada por su familia y una forma entera de las etiquetas. -/
structure Raya (V : Type) where
  fam : Fam
  c : V → ℤ

section Raya
variable {V : Type} [Fintype V]

/-- La línea en el punto x. -/
def Raya.en (r : Raya V) (x : V → ℤ) : Fam × ℤ := (r.fam,co_val r.c x)

/-- El desplazamiento s mueve la raya un número par, si es oblicua. -/
def Raya.par (r : Raya V) (s : V → ℤ) : Prop := Oblicua r.fam → (2:ℤ) ∣ co_val r.c s

/-- El desplazamiento s conserva la paridad que pide el cruce de una diferencia con una suma. -/
def crucePar (p : Raya V × Raya V) (s : V → ℤ) : Prop :=
  p.1.fam ≠ p.2.fam → Oblicua p.1.fam → Oblicua p.2.fam → (2:ℤ) ∣ co_val p.1.c s + co_val p.2.c s

/-- Las cuatro caras de la casilla donde se cortan dos rayas de familias distintas (por dos en el cruce de las
dos oblicuas). -/
def carasCruce (p : Raya V × Raya V) : List (Cara V) :=
  match cruza p.1.fam p.2.fam with
  | some (m,s) => (co_redCruce m s (fun b => if b then p.2.c else p.1.c) []).caras
  | none => []

/-- n veces el campo de la raíz entre dos rayas. -/
def campoN (n : ℕ) (x : V → ℤ) (p : Raya V × Raya V) : ℝ :=
  (n:ℝ) * campoFis n (fun i j => tablaRaiz n i j/n) (p.1.en x) (p.2.en x)

/-- El cruce directo de dos rayas: la masa, por n, de la casilla donde se cortan. -/
def directoN (n : ℕ) (x : V → ℤ) (p : Raya V × Raya V) : ℝ := cruceM tablaRaiz n (p.1.en x) (p.2.en x)

end Raya

/-- Una suma en la red `red` sobre las etiquetas V, con un peso y un enlace del campo por cada índice de I.
`fila` y `columna` dicen cuánto sube cada etiqueta cuando todas las casillas suben una fila o una columna. -/
structure Armazon where
  V : Type
  [finito : Fintype V]
  I : Type
  [enlazado : Fintype I]
  red : Red V
  radio : ℕ
  peso : ℕ → (V → ℤ) → ℝ
  enlace : I → Raya V × Raya V
  fila : V → ℤ
  columna : V → ℤ

attribute [instance] Armazon.finito Armazon.enlazado

namespace Armazon
variable (A : Armazon)

/-- El valor, con todos los enlaces del campo. -/
def total (n : ℕ) : ℝ := A.red.suma A.radio (fun n x => A.peso n x * ∏ i, campoN n x (A.enlace i)) n

/-- Lo mismo con cada enlace cambiado por su cruce directo. -/
def directo (n : ℕ) : ℝ := A.red.suma A.radio (fun n x => A.peso n x * ∏ i, directoN n x (A.enlace i)) n

/-- El desplazamiento en bloque: todas las casillas suben (a, b). -/
def bloque (a b : ℤ) (v : A.V) : ℤ := a * A.fila v + b * A.columna v

/-- Bien formado. La región está acotada y el peso es regular en ella; en la región las rayas son líneas del
tablero; las rayas, las caras y los muros se mueven en bloque con las casillas; ningún muro ni malla tiene
forma nula; y los dos extremos de cada enlace se pueden llevar cualquier número par, cada uno el suyo,
moviendo un número par todas las rayas oblicuas, salvo que los dos sean la misma raya. -/
structure Bien : Prop where
  caja : ∀ n x, 0 < n → A.red.dentro n x → EnCaja A.radio n x
  regular : Regular A.red A.peso
  rango : ∀ n x, 0 < n → A.red.dentro n x → ∀ i,
    co_val (A.enlace i).1.c x ∈ lineasFis n (A.enlace i).1.fam ∧
      co_val (A.enlace i).2.c x ∈ lineasFis n (A.enlace i).2.fam
  rayas : ∀ i a b, co_val (A.enlace i).1.c (A.bloque a b) = sigue (A.enlace i).1.fam a b ∧
    co_val (A.enlace i).2.c (A.bloque a b) = sigue (A.enlace i).2.fam a b
  licito : ∀ a ∈ ({0,2} : Set ℤ), ∀ b ∈ ({0,2} : Set ℤ), A.red.licito (A.bloque a b)
  caras : ∀ C ∈ A.red.caras, ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.sube (A.bloque a b) = 0
  muros : ∀ W ∈ A.red.muros, ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), W.sube (A.bloque a b) = 0
  noNulos : ∀ W ∈ A.red.muros ++ A.red.mallas, W.c ≠ 0
  extremos : ∀ i, (A.enlace i).1 = (A.enlace i).2 ∨ ∀ u v, ∃ s, A.red.licito s ∧
    (∀ j, (A.enlace j).1.par s ∧ (A.enlace j).2.par s) ∧
      co_val (A.enlace i).1.c s = 2*u ∧ co_val (A.enlace i).2.c s = 2*v

/-- Las caras a la vista cuando los enlaces de S se cambian por su cruce directo: las de la red y las de esos
cruces. -/
def aLaVista (S : Finset A.I) (C : Cara A.V) : Prop := C ∈ A.red.caras ∨ ∃ i ∈ S, C ∈ carasCruce (A.enlace i)

/-- Con cruce directo en los enlaces de S, dos caras a la vista cualesquiera se pueden dejar quietas a la vez.
El desplazamiento conserva la paridad de esos cruces y mueve un número par las rayas oblicuas de los demás
enlaces. -/
def Mueve (S : Finset A.I) : Prop := ∀ C C', A.aLaVista S C → A.aLaVista S C' → Libres C C' →
  ∃ s, A.red.licito s ∧ (∀ i ∈ S, crucePar (A.enlace i) s) ∧
    (∀ i ∉ S, (A.enlace i).1.par s ∧ (A.enlace i).2.par s) ∧ C.sube s = 0 ∧ C'.sube s = 0

def Movil : Prop := ∀ S, A.Mueve S

/-- Móvil salvo, quizá, con todos los cruces directos. -/
def CasiMovil : Prop := ∀ S, S ≠ univ → A.Mueve S

/-- Condición cómoda que basta para casi todos los S: la misma con todas las caras de los cruces y todas las
rayas oblicuas pares. -/
def Firme (S : Finset A.I) : Prop := ∀ C C', A.aLaVista S C → A.aLaVista S C' → Libres C C' →
  ∃ s, A.red.licito s ∧ (∀ i, (A.enlace i).1.par s ∧ (A.enlace i).2.par s) ∧ C.sube s = 0 ∧ C'.sube s = 0

theorem Firme.mueve {A : Armazon} {S : Finset A.I} (h : A.Firme S) {S' : Finset A.I} (hS : S' ⊆ S) :
    A.Mueve S' := by
  intro C C' a b l
  have t {C : Cara A.V} (a : A.aLaVista S' C) : A.aLaVista S C := a.imp id fun ⟨i,hi,r⟩ => ⟨i,hS hi,r⟩
  obtain ⟨s,h1,h2,h3,h4⟩ := h C C' (t a) (t b) l
  exact ⟨s,h1,fun i _ _ o o' => dvd_add ((h2 i).1 o) ((h2 i).2 o'),fun i _ => h2 i,h3,h4⟩

theorem Firme.movil {A : Armazon} (h : A.Firme univ) : A.Movil := fun _ => h.mueve (subset_univ _)

end Armazon

/-- LEY DE LOS ARMAZONES. Un armazón móvil sólo ve la paridad; si es casi móvil, también, quitando el término
con todos los cruces directos. -/
def LeyArmazon : Prop :=
  (∀ A : Armazon, A.Bien → A.Movil → Pares 3 A.total) ∧
  ∀ A : Armazon, A.Bien → A.CasiMovil → Pares 3 fun n => A.total n - A.directo n

/-! ## 3. Reparto -/

def ReduccionHilosFuerte : Prop := LeyPerfilRegular → LeyMasasRegular → LeyHilosFuerte
def ReduccionArmazon : Prop := LeyParalelos → LeyMasasRegular → LeyHilosFuerte → LeyArmazon
def ReduccionLazosArmazon : Prop := LeyArmazon → LeyMasasRegular → LeyLazos
def ReduccionDiagramasArmazon : Prop := LeyArmazon → LeyMasasRegular → LeyForma → LeyDiagramasPares
def ReduccionRestoArmazon : Prop := LeyArmazon → LeyMasasRegular → LeyRestoDoce

end
end ReinasTercero
#print axioms ReinasTercero.hilosDeFuerte
#print axioms ReinasTercero.Armazon.Firme.movil
