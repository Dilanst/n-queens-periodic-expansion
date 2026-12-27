import ReinasFila.FinalMeta
import ReinasFila.ColumnaMeta

/-!
# Resto geométrico

Enunciados sin pruebas.

* Parte 0. Tolerancia en la deriva del resto y criterio de cierre correspondiente.
* Parte 1. Parcelas firmadas de rectángulos. Deriva del patrón sin vértices.
* Parte 2. Máximo de las líneas congeladas.
* Parte 3. Ensamblaje del resto y criterio de cierre con las derivas físicas.

-/

namespace ReinasFila
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 3000000
variable {n J t : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

/-! ## Parte 0. Tolerancia en la deriva -/

/-- Como SinEjes, con una tolerancia ε en la deriva firmada. -/
structure SinEjesTol {ι : Type} (D : DatosTC n) (X : Proceso n) (b ρ : ℝ)
    (F : ι → Vista n → ℝ) (A B ε : ℝ) : Prop where
  arranque : ∀ i, |F i (tablero X b ρ).raiz| ≤ sinMargen D 1 0 id
  domina : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z →
    ∃ i, sinMargen D π t z ≤ F i (vista π (t,z))
  salto : ∀ i π t, t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ →
    ∀ r ∈ (filasRuta π t)ᶜ, ∀ k ∈ columnasDe π t z r,
      |cambio (F i) (vista π (t,z)) (inserta π t z r k)| ≤ B
  deriva : ∀ i π t, t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ →
      |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (F i) (vista π (t,z))) r| ≤
        ((n-t : ℕ) : ℝ) * (A * totalTC D π t z + ε)

/-- Como PorCasillas. La dominación y el arranque incluyen el desplazamiento ε. -/
structure PorCasillasTol {ι : Type} (D : DatosTC n) (X : Proceso n) (b ρ : ℝ)
    (F : ι → Vista n → ℝ) (A B ε : ℝ) : Prop where
  arranque : ∀ i, |F i (tablero X b ρ).raiz| ≤ totalTC D 1 0 id + ε
  domina : ∀ π t, t ≤ parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z →
    ∃ i, totalTC D π t z + ε ≤ |F i (vista π (t,z))|
  salto : ∀ i π t, t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ →
    ∀ r ∈ (filasRuta π t)ᶜ, ∀ k ∈ columnasDe π t z r,
      |cambio (F i) (vista π (t,z)) (inserta π t z r k)| ≤ B
  deriva : ∀ i π t, t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ →
      |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (F i) (vista π (t,z))) r| ≤
        ((n-t : ℕ) : ℝ) * (A * totalTC D π t z + ε)

/-- Como ActivoTC, con el radio radioVista D + ε. -/
structure ActivoTol {ι : Type} (D : DatosTC n) (X : Proceso n) (b ρ : ℝ)
    (F : ι → Vista n → ℝ) (A B ε : ℝ) : Prop where
  arranque : ∀ i, |F i (tablero X b ρ).raiz| ≤ totalTC D 1 0 id + ε
  domina : ∀ t ≤ parada b n, ∀ x, llegaHC (tablero X b ρ) t x →
    ∃ i, radioVista D x + ε ≤ |F i x|
  salto : ∀ i t, t < parada b n → ∀ x, radioVista D x < ρ →
    ∀ y ∈ fibraHC (tablero X b ρ) t x, (tablero X b ρ).peso y ≠ 0 →
    |n * (F i ((tablero X b ρ).leer y) - F i x)| ≤ B
  deriva : ∀ i t, t < parada b n → ∀ x, llegaHC (tablero X b ρ) t x → radioVista D x < ρ →
    |∑ y ∈ fibraHC (tablero X b ρ) t x, ((tablero X b ρ).peso y : ℝ) *
        (n * (F i ((tablero X b ρ).leer y) - F i x))| ≤
      (caudalHC (tablero X b ρ) t x : ℝ) * (A * radioVista D x + ε)

/-- El desplazamiento ε se suma a todas las coordenadas al injertar los ejes.
El número de coordenadas es el mismo que en LeyInjerto. -/
def LeyInjertoTol : Prop :=
  ∀ {n J p : ℕ} {X : Proceso n} {D : DatosTC n} {b ρ C c γ U A B ε : ℝ}
    {F : Fin p → Vista n → ℝ},
    X.desvio = totalTC D → 0 < b → 0 < ρ → 0 ≤ ε → Zona X J b ρ C c γ U →
    (∀ i, D.N.w i 0 = 0) → SinEjesTol D X b ρ F A B ε →
    ∃ G : Fin (2 ^ (2 * D.p) * p) → Vista n → ℝ,
      PorCasillasTol D X b ρ G (1/b + A) (4 + B) ε

def LeyDesdeCasillasTol : Prop :=
  ∀ {n J : ℕ} {ι : Type} {X : Proceso n} {D : DatosTC n}
    {b ρ C c γ U A B ε : ℝ} {F : ι → Vista n → ℝ},
    X.desvio = totalTC D → Previsible X → 0 < ρ → Zona X J b ρ C c γ U →
    PorCasillasTol D X b ρ F A B ε → ActivoTol D X b ρ F A B ε

/-- El radio desplazado sirve de mayorante en el control local. -/
def LeyDesdeActivosTol : Prop :=
  ∀ {n : ℕ} {ι : Type} {D : DatosTC n} {X : Proceso n} {b ρ A B ε α : ℝ}
    {F : ι → Vista n → ℝ} {L : Fin D.p → ℝ}, 0 < n → 0 < ρ → 0 ≤ A → 0 ≤ B → 0 ≤ ε →
    X.desvio = totalTC D → MallaInicial D 1 id L →
    (6*(D.p:ℝ) + 128*(D.p:ℝ)^4 + 64) / n + ε ≤ α →
    ActivoTol D X b ρ F A B ε →
    ControlHC (tablero X b ρ) n (parada b n) (malaVista X b ρ) F
      (fun x => radioVista D x + ε) (A + 1) B α ρ

/-- Como MallasResto, con una tolerancia fija acoplada al radio. -/
def MallasRestoTol (X : ∀ n, Proceso n) (b ρ : ℝ) : Prop :=
  ∃ (A B K ε : ℝ) (P N : ℕ), 0 ≤ A ∧ 0 < B ∧ 0 ≤ K ∧ 0 ≤ ε ∧
    ε * Real.exp (2 * (1/b + A + 1)) < ρ / 4 ∧
    ∀ n ≥ N, 0 < n → ∃ (D : DatosTC n) (L : Fin D.p → ℝ) (p : ℕ)
      (F : Fin p → Vista n → ℝ),
      (X n).desvio = totalTC D ∧ D.p ≤ P ∧ MallaInicial D 1 id L ∧
      (p : ℝ) ≤ K * (6 + 4 * (↑(2 * n - 1) : ℝ)) ∧ Previsible (X n) ∧
      (∀ i, D.N.w i 0 = 0) ∧ SinEjesTol D (X n) b ρ F A B ε

def LeyLocalesTol : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ},
    BaseTC X J a ρ lam cara fuera σ → MallasRestoTol X a ρ → DatosLocales X a ρ

/-- La forma anterior es el caso ε = 0. -/
def LeyRestoTol : Prop :=
  ∀ {X : ∀ n, Proceso n} {b ρ : ℝ}, 0 < ρ → MallasResto X b ρ → MallasRestoTol X b ρ

def LeyTolReindexa : Prop :=
  ∀ {n : ℕ} {ι κ : Type} {D : DatosTC n} {X : Proceso n} {b ρ A B ε ε' : ℝ}
    {F : ι → Vista n → ℝ} (e : κ ≃ ι), ε ≤ ε' →
    SinEjesTol D X b ρ F A B ε → SinEjesTol D X b ρ (fun i => F (e i)) A B ε'

/-! ## Parte 1. Parcelas firmadas de rectángulos -/

/-- Líneas vivas leídas en la propia vista: filas reveladas y sus columnas. -/
def vivasVista (v : Vista n) : Finset ℕ :=
  (range (6*n) \ (leidas v).biUnion (fun i => cuatro i (v.1.2 i))) \ {2*n,4*n}

def signoCaja {p : ℕ} (s : Caja p → Bool) (u : Caja p) : ℝ := if s u then 1 else -1

/-- Parcela firmada del patrón T, leída en la vista. -/
def cajaFirmada (D : DatosTC n) (T : Patron) (s : Caja D.p → Bool) (v : Vista n) : ℝ :=
  ∑ u : Caja D.p, signoCaja s u *
    (observaOblicua (cuadros n (vivasVista v) T) (caja D) (n^4) u -
      referencia (D.R T) (fraccion n v.1.1) u)

/-- La referencia del patrón sin vértices sólo tiene grado cuatro. -/
def CuartaVacia (D : DatosTC n) : Prop :=
  ∀ (u : Caja D.p) (k : Fin (12+1)), k.val ≠ 4 → (D.R ∅).w u k = 0

/-- Masa de los vértices legales de los cuadros sin patrón de la caja u. -/
def cruceCaja (D : DatosTC n) (X : Proceso n) (π : OrdenFila n) (t : ℕ) (z : Posicion n)
    (u : Caja D.p) : ℝ :=
  ∑ x ∈ (cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u),
    ∑ a : Bool, ∑ e : Bool,
      if x.2 e ∈ columnasDe π t z (x.1 a) then X.masas π t z (cuatro (x.1 a) (x.2 e)) else 0

def LeyVivasVista : Prop :=
  ∀ {n : ℕ} (π : OrdenFila n) (a : Historia n),
    vivasVista (vista π a) = vivas π a.1 a.2

def LeyVivasInserta : Prop :=
  ∀ {n t : ℕ} (π : OrdenFila n), t < n → ∀ (z : Posicion n) (r k : Fin n),
    r ∈ (filasRuta π t)ᶜ → vivasVista (inserta π t z r k) = vivas π t z \ cuatro r k

/-- Sin vértices, un cuadro sólo se pierde por su fila o por su columna. -/
def LeyCuadrosVacio : Prop :=
  ∀ {n : ℕ} (L : Finset ℕ) (r k : Fin n),
    cuadros n (L \ cuatro r k) ∅ =
      (cuadros n L ∅).filter (fun x => (∀ a, x.1 a ≠ r) ∧ ∀ e, x.2 e ≠ k)

def LeyEncierraCaja : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (T : Patron) (π : OrdenFila n) (t : ℕ) (z : Posicion n),
    (∀ s, |cajaFirmada D T s (vista π (t,z))| ≤ parcela D π t z T) ∧
    ∃ s, cajaFirmada D T s (vista π (t,z)) = parcela D π t z T

def LeySaltoCaja : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) (T : Patron) (s : Caja D.p → Bool) (π : OrdenFila n),
    t < n → ∀ (z : Posicion n) (r k : Fin n), r ∈ (filasRuta π t)ᶜ →
      |cambio (cajaFirmada D T s) (vista π (t,z)) (inserta π t z r k)| ≤ 24

/-- Intercambio de las dos sumas. Un cuadro que pierde fila y columna se descuenta una vez. -/
def LeyPerdidaCaja : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {X : Proceso n} {C c γ : ℝ},
    Perfil π t z (X.masas π t z) C c γ → ∀ (D : DatosTC n) (u : Caja D.p),
      (∑ r ∈ (filasRuta π t)ᶜ, ∑ k ∈ columnasDe π t z r, X.masas π t z (cuatro r k) *
        ((((cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u)).card : ℝ) -
          (((cuadros n (vivas π t z \ cuatro r k) ∅).filter
            (fun x => caja D x = u)).card : ℝ))) =
      4 * (((cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u)).card : ℝ) -
        cruceCaja D X π t z u

def LeyCruceCaja : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {X : Proceso n} {C c γ : ℝ},
    Perfil π t z (X.masas π t z) C c γ → ∀ (D : DatosTC n) (u : Caja D.p),
      0 ≤ cruceCaja D X π t z u ∧
      cruceCaja D X π t z u ≤ 4 * (C / ((n-t : ℕ) : ℝ)) *
        (((cuadros n (vivas π t z) ∅).filter (fun x => caja D x = u)).card : ℝ)

/-- Resto de Taylor de la referencia homogénea de grado cuatro en un paso. -/
def LeyCuartaPaso : Prop :=
  ∀ {n t : ℕ}, t < n → ∀ w : ℝ, 0 ≤ w →
    0 ≤ (n:ℝ) * (w * fraccion n (t+1) ^ 4 - w * fraccion n t ^ 4) +
      4 * w * fraccion n t ^ 3 ∧
    (n:ℝ) * (w * fraccion n (t+1) ^ 4 - w * fraccion n t ^ 4) +
      4 * w * fraccion n t ^ 3 ≤ 7 * w / n

/-- Ley exacta de la deriva del patrón sin vértices. -/
def LeyMediaCaja : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {X : Proceso n} {C c γ : ℝ},
    t < n → Perfil π t z (X.masas π t z) C c γ → ∀ (D : DatosTC n), CuartaVacia D →
    ∀ s : Caja D.p → Bool,
      (∑ r ∈ (filasRuta π t)ᶜ, fila X π t z
        (cambio (cajaFirmada D ∅ s) (vista π (t,z))) r) =
      -4 * (n:ℝ) * cajaFirmada D ∅ s (vista π (t,z)) +
        (∑ u : Caja D.p, signoCaja s u * cruceCaja D X π t z u) / (n:ℝ)^3 -
        ((n-t : ℕ) : ℝ) * ∑ u : Caja D.p, signoCaja s u *
          ((n:ℝ) * (referencia (D.R ∅) (fraccion n (t+1)) u -
              referencia (D.R ∅) (fraccion n t) u) +
            4 * (D.R ∅).w u 4 * fraccion n t ^ 3)

/-- Cota de deriva con tolerancia de orden 1/n antes del corte. -/
def LeyCotaCaja : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {X : Proceso n} {C c γ b : ℝ},
    0 < b → t < parada b n → 0 ≤ C → Perfil π t z (X.masas π t z) C c γ →
    ∀ (D : DatosTC n), CuartaVacia D → ∀ s : Caja D.p → Bool,
      |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z
        (cambio (cajaFirmada D ∅ s) (vista π (t,z))) r| ≤
        ((n-t : ℕ) : ℝ) * ((4/b) * parcela D π t z ∅ + (4*C/b^2 + 7)/n)

/-! ## Parte 2. Máximo de las líneas congeladas -/

/-- Signo de un intervalo. Los índices fuera de rango llevan signo +1. -/
def signoTramo {m : ℕ} (s : Fin m → Bool) (k : ℕ) : ℝ :=
  if h : k < m then (if s ⟨k,h⟩ then 1 else -1) else 1

/-- Error firmado de una línea, con las mismas referencias que activaTC. -/
def activaFirmada (D : DatosTC n) (s : Fin D.p → Bool) (π : OrdenFila n) (t : ℕ)
    (z : Posicion n) (j : ℕ) : ℝ :=
  if j < 2*n then
    ∑ k : Fin D.p, signoTramo s k.val *
      (observaOblicua (tramoD π t z j) (D.indice j) n k -
        referencia (D.F j) (fraccion n t) k)
  else
    ∑ k : Fin (D.oblicua j).p, signoTramo s k.val *
      (observaOblicua (tramoD π t z j) (D.oblicua j).I n k -
        objetivo (D.oblicua j) (fraccion n t) k)

/-- Valor firmado congelado. Sigue la misma recursión que congelada. -/
def congeladaFirmada (D : DatosTC n) (s : Fin D.p → Bool) (π : OrdenFila n) :
    ℕ → Posicion n → ℕ → ℝ
  | 0, z, j => activaFirmada D s π 0 z j
  | t+1, z, j => if j ∈ vivas π (t+1) z then activaFirmada D s π (t+1) z j
      else congeladaFirmada D s π t (restringe π t z) j

/-- Lectura en la vista. Cualquier representante da el mismo valor. -/
def lineaVista (D : DatosTC n) (s : Fin D.p → Bool) (j : ℕ) (v : Vista n) : ℝ :=
  if h : ∃ π, vista π v.1 = v then congeladaFirmada D s h.choose v.1.1 v.1.2 j else 0

def LeyEncierraActiva : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (j : ℕ),
    (∀ s, |activaFirmada D s π t z j| ≤ activaTC D π t z j) ∧
    ((2*n ≤ j → (D.oblicua j).p ≤ D.p) →
      ∃ s, activaFirmada D s π t z j = activaTC D π t z j)

def LeyEncierraCongelada : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (j : ℕ),
    (∀ s, |congeladaFirmada D s π t z j| ≤ congelada D π t z j) ∧
    ((2*n ≤ j → (D.oblicua j).p ≤ D.p) →
      ∃ s, congeladaFirmada D s π t z j = congelada D π t z j)

/-- El valor congelado firmado sólo depende del orden revelado y de sus columnas. -/
def LeyHistoriaFirmada : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) (s : Fin D.p → Bool) {π π' : OrdenFila n}
    {z z' : Posicion n},
    (∀ i : Fin n, i.val < t → π i = π' i) → (∀ i ∈ filasRuta π t, z i = z' i) →
    ∀ j, congeladaFirmada D s π t z j = congeladaFirmada D s π' t z' j

def LeyLineaVista : Prop :=
  ∀ {n : ℕ} (D : DatosTC n) (s : Fin D.p → Bool) (j : ℕ) (π : OrdenFila n)
    (a : Historia n),
    lineaVista D s j (vista π a) = congeladaFirmada D s π a.1 a.2 j

/-- Toda inserción en una fila libre es la vista de un orden con el mismo prefijo. -/
def LeyInsertaVista : Prop :=
  ∀ {n t : ℕ} (π : OrdenFila n) (ht : t < n) (z : Posicion n) (r : Fin n),
    r ∈ (filasRuta π t)ᶜ → ∃ σ : OrdenFila n, (∀ i : Fin n, i.val < t → σ i = π i) ∧
      σ ⟨t,ht⟩ = r ∧ ∀ k, inserta π t z r k = vista σ (t+1, coloca σ t ht z k)

def LeySaltoLinea : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) (s : Fin D.p → Bool) (π : OrdenFila n), t < n →
    ∀ z, ParcialLegal π t z → ∀ (r k : Fin n) (j : ℕ), r ∈ (filasRuta π t)ᶜ →
      k ∈ columnasDe π t z r →
      |cambio (lineaVista D s j) (vista π (t,z)) (inserta π t z r k)| ≤ 6

/-- La coordenada no cambia si la línea ya estaba congelada o la jugada la congela. -/
def LeyQuietaLinea : Prop :=
  ∀ {n t : ℕ} (D : DatosTC n) (s : Fin D.p → Bool) (π : OrdenFila n), t < n →
    ∀ z, ParcialLegal π t z → ∀ (r k : Fin n) (j : ℕ), r ∈ (filasRuta π t)ᶜ →
      (j ∉ vivas π t z ∨ j ∈ cuatro r k) →
      cambio (lineaVista D s j) (vista π (t,z)) (inserta π t z r k) = 0

def LeyDominaLineas : Prop :=
  ∀ {n : ℕ} (D : DatosTC n), 0 < n →
    (∀ j ∈ lineas n, 2*n ≤ j → (D.oblicua j).p ≤ D.p) →
    ∀ (π : OrdenFila n) (t : ℕ) (z : Posicion n),
      (∀ j ∈ lineas n, ∀ s, |lineaVista D s j (vista π (t,z))| ≤
        pico (lineas n) (congelada D π t z)) ∧
      ∃ j ∈ lineas n, ∃ s,
        lineaVista D s j (vista π (t,z)) = pico (lineas n) (congelada D π t z)

/-! ## Parte 3. Ensamblaje -/

/-- Coordenada del resto: las 16 parcelas firmadas y una línea firmada. Las líneas de
relleno 2n y 4n, que no están en lineas n, contribuyen con cero. -/
def restoFirmado (D : DatosTC n)
    (i : (Patron → Caja D.p → Bool) × Fin (6*n) × (Fin D.p → Bool)) (v : Vista n) : ℝ :=
  (∑ T : Patron, cajaFirmada D T (i.1 T) v) +
    (if i.2.1.val ∈ lineas n then lineaVista D i.2.2 i.2.1.val v else 0)

def LeyNumeroResto : Prop :=
  ∀ {n : ℕ} (D : DatosTC n),
    Fintype.card ((Patron → Caja D.p → Bool) × Fin (6*n) × (Fin D.p → Bool)) =
      2 ^ (16 * D.p ^ 4) * (6 * n * 2 ^ D.p)

/-- Deriva de las parcelas con algún vértice. Exige las vacancias del perfil. -/
def DerivaCajas (D : DatosTC n) (X : Proceso n) (b ρ A ε : ℝ) : Prop :=
  ∀ T : Patron, T ≠ ∅ → ∀ (s : Caja D.p → Bool) (π : OrdenFila n) (t : ℕ),
    t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ →
    |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (cajaFirmada D T s) (vista π (t,z))) r| ≤
      ((n-t : ℕ) : ℝ) * (A * totalTC D π t z + ε)

/-- Deriva de una línea mientras sigue viva en el padre. Exige las vacancias del perfil. -/
def DerivaLineas (D : DatosTC n) (X : Proceso n) (b ρ A ε : ℝ) : Prop :=
  ∀ j ∈ lineas n, ∀ (s : Fin D.p → Bool) (π : OrdenFila n) (t : ℕ),
    t < parada b n → ∀ z, ParcialLegal π t z →
    sinSalida π ((para X b ρ).F π) t z → totalTC D π t z < ρ → j ∈ vivas π t z →
    |∑ r ∈ (filasRuta π t)ᶜ, fila X π t z (cambio (lineaVista D s j) (vista π (t,z))) r| ≤
      ((n-t : ℕ) : ℝ) * (A * totalTC D π t z + ε)

/-- Resto completo con el patrón vacío ya demostrado y las líneas congeladas descargadas. -/
def LeyRestoFirmado : Prop :=
  ∀ {n J : ℕ} {X : Proceso n} {D : DatosTC n} {b ρ C c γ U A ε : ℝ},
    0 < n → X.desvio = totalTC D → 0 < b → 0 < ρ → 0 ≤ C → 0 ≤ A → 0 ≤ ε →
    Zona X J b ρ C c γ U → CuartaVacia D →
    (∀ j ∈ lineas n, 2*n ≤ j → (D.oblicua j).p ≤ D.p) →
    DerivaCajas D X b ρ A ε → DerivaLineas D X b ρ A ε →
    SinEjesTol D X b ρ (restoFirmado D) (4/b + 16*A) 390 (16*ε + (4*C/b^2 + 7)/n)

/-- Las únicas hipótesis profundas del resto son las dos derivas físicas. -/
def MallasFirmadas (X : ∀ n, Proceso n) (b ρ : ℝ) : Prop :=
  ∃ (A ε : ℝ) (P N : ℕ), 0 ≤ A ∧ 0 ≤ ε ∧
    16 * ε * Real.exp (2 * (5/b + 16*A + 1)) < ρ / 4 ∧
    ∀ n ≥ N, 0 < n → ∃ (D : DatosTC n) (L : Fin D.p → ℝ),
      (X n).desvio = totalTC D ∧ D.p ≤ P ∧ MallaInicial D 1 id L ∧ Previsible (X n) ∧
      (∀ i, D.N.w i 0 = 0) ∧ CuartaVacia D ∧
      DerivaCajas D (X n) b ρ A ε ∧ DerivaLineas D (X n) b ρ A ε

def LeyFirmadas : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ},
    BaseTC X J a ρ lam cara fuera σ → MallasFirmadas X a ρ → MallasRestoTol X a ρ

section Cierre
open ReinasOperador ReinasLimites ReinasMomentos ReinasNewton ReinasEquilibrio ReinasAnaliticas
open ReinasEnergia ReinasGanancia ReinasTaylor

/-- Criterio de segundo orden con el resto bajo tolerancia. -/
def LeyCierreRestoTol : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ}
    {α : Type} {lado : α → ℕ} {x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ}
    {F : ℕ → α → ℝ} {T T₀ : ℕ → α},
    Suficiente 2 J lam cara fuera σ → BaseTC X J a ρ lam cara fuera σ →
    MallasRestoTol X a ρ →
    InicioNeto (fun n => (X n).origen) P det (fun j n => F j (T n)) (fun j n => F j (T₀ n)) J →
    CosteUniversalFila lado x F → OrigenFisicoFila lado x T T₀ det M₂ E L → RestosDos E L b →
    (ConcluyeDos (logPredictor P det E L b) 𝔠 c₂ ↔
      Filter.Tendsto (fun n : ℕ =>
        (n:ℝ) * (junta (estacionarios E L b) (fun j i => F j (T i)) 1 n - 𝔠) +
        junta (estacionarios E L b) (fun j i => F j (T i)) 2 n) Filter.atTop (nhds c₂))

/-- Criterio de segundo orden. Del resto sólo quedan las dos derivas físicas. -/
def LeyCierreFirmado : Prop :=
  ∀ {X : ∀ n, Proceso n} {a ρ : ℝ} {J : ℕ} {lam cara fuera σ : ℝ}
    {P det M₂ : ℕ → ℝ} {E L b : CampoRaiz} {𝔠 c₂ : ℝ}
    {α : Type} {lado : α → ℕ} {x : ∀ U : α, Fin (lado U) → Fin (lado U) → ℝ}
    {F : ℕ → α → ℝ} {T T₀ : ℕ → α},
    Suficiente 2 J lam cara fuera σ → BaseTC X J a ρ lam cara fuera σ →
    MallasFirmadas X a ρ →
    InicioNeto (fun n => (X n).origen) P det (fun j n => F j (T n)) (fun j n => F j (T₀ n)) J →
    CosteUniversalFila lado x F → OrigenFisicoFila lado x T T₀ det M₂ E L → RestosDos E L b →
    (ConcluyeDos (logPredictor P det E L b) 𝔠 c₂ ↔
      Filter.Tendsto (fun n : ℕ =>
        (n:ℝ) * (junta (estacionarios E L b) (fun j i => F j (T i)) 1 n - 𝔠) +
        junta (estacionarios E L b) (fun j i => F j (T i)) 2 n) Filter.atTop (nhds c₂))

end Cierre

end
end ReinasFila
