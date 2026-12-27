import ReinasC2Absorcion
import Mathlib.RingTheory.LaurentSeries

/-! Artículo 6, inserciones: una sola ley de pesos para toda trayectoria con datos locales.
Sólo definiciones y leyes. Los dos lados se comparan con el mismo funcional de emparejamientos `gauss`:
los diagramas conexos son su logaritmo (raíz en un vértice) y la tabla física es su valor con los sitios
cuadráticos sin absorber. La variable u se invierte (nudos libres), de modo que cada peso es local. -/
namespace FilasR6
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasMarca
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open ReinasC2Pesos.Ventanas (todos)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

/-! ## Series en z con coeficientes de Laurent en u -/

abbrev Lau := LaurentSeries ℂ
abbrev DosL := PowerSeries Lau
def sube : Dos →+* DosL := PowerSeries.map (HahnSeries.ofPowerSeries ℤ ℂ)
def leeL (X : DosL) (a : ℕ) (g : ℤ) : ℂ := (PowerSeries.coeff Lau a X).coeff g
/-- El inverso de u, que cobra la suma libre de un nudo. -/
def ui : DosL := PowerSeries.C Lau (HahnSeries.single (-1) 1)
def num (c : ℂ) : DosL := sube (fija c)
/-- El inverso del factorial, que reparte los vértices ordenados. -/
def fac (n : ℕ) : DosL := num ((n.factorial:ℂ)⁻¹)

/-! ## Emparejamientos: funcional sobre polinomios de puertos y sumas conexas de palabras -/

section Abstracta
variable {α R : Type} [CommRing R]

/-- Suma sobre los emparejamientos de una lista de puertos, por el compañero del primero. -/
def haf (Q : α → α → R) : List α → R
  | [] => 1
  | p :: l => ∑ i : Fin l.length, Q p (l.get i) * haf Q (l.eraseIdx i)
termination_by l => l.length
decreasing_by
  simp only [List.length_cons]
  exact Nat.lt_succ_of_le (List.length_eraseIdx_le l i)

/-- El mismo recuento, extendido por linealidad a los polinomios en los puertos. -/
def gauss (Q : α → α → R) (F : MvPolynomial α R) : R :=
  F.sum fun m c => c * haf Q (Finsupp.toMultiset m).toList

structure Vertice (α R : Type) where
  peso : R
  puertos : List α

def Vertice.mono (v : Vertice α R) : MvPolynomial α R :=
  MvPolynomial.C v.peso * (v.puertos.map MvPolynomial.X).prod

abbrev Pie {k : ℕ} (x : Fin k → Vertice α R) := Σ i : Fin k, Fin (x i).puertos.length
def etiqueta {k : ℕ} (x : Fin k → Vertice α R) (p : Pie x) : α := (x p.1).puertos.get p.2
def antes {k : ℕ} {x : Fin k → Vertice α R} (p q : Pie x) : Prop :=
  p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2.val < q.2.val)
def esPareo {T : Type} (σ : T → T) : Prop := ∀ p, σ (σ p) = p ∧ σ p ≠ p
/-- Todo conjunto no vacío de vértices cerrado por el emparejamiento los contiene a todos. -/
def une {k : ℕ} {x : Fin k → Vertice α R} (σ : Pie x → Pie x) : Prop :=
  ∀ T : Finset (Fin k), T.Nonempty → (∀ p : Pie x, p.1 ∈ T → (σ p).1 ∈ T) → T = univ
def pesoPareo (Q : α → α → R) {k : ℕ} (x : Fin k → Vertice α R) (σ : Pie x → Pie x) : R :=
  ∏ p ∈ univ.filter (fun p : Pie x => antes p (σ p)), Q (etiqueta x p) (etiqueta x (σ p))

/-- Suma conexa de las palabras con raíz r y otros n vértices ordenados de la familia. -/
def conexa (Q : α → α → R) {ι : Type} (I : Finset ι) (v : ι → Vertice α R)
    (r : Vertice α R) (n : ℕ) : R :=
  ∑ w ∈ Fintype.piFinset (fun _ : Fin n => I), (r.peso * ∏ i, (v (w i)).peso) *
    ∑ σ ∈ (univ : Finset (Pie (Fin.cons r (fun i => v (w i)) : Fin (n+1) → Vertice α R) →
        Pie (Fin.cons r (fun i => v (w i)) : Fin (n+1) → Vertice α R))).filter
        (fun σ => esPareo σ ∧ une σ), pesoPareo Q _ σ

def familia {ι : Type} (I : Finset ι) (v : ι → Vertice α R) : MvPolynomial α R := ∑ i ∈ I, (v i).mono

end Abstracta

/-- Separación de la componente de la raíz. Vale para la marca y para la derivada, sin ventana. -/
def LeyRaiz : Prop :=
  ∀ (α R ι : Type) [CommRing R] (Q : α → α → R), (∀ a b, Q a b = Q b a) →
    ∀ (I : Finset ι) (v : ι → Vertice α R) (r : Vertice α R) (n : ℕ),
      gauss Q (r.mono * familia I v ^ n) =
        ∑ k ∈ range (n+1), (n.choose k : R) * conexa Q I v r k * gauss Q (familia I v ^ (n-k))

/-- Integración por partes: el primer puerto se empareja con cada uno de los demás. Con el valor en 1
determina el funcional; es la única propiedad que piden la absorción y la identidad de los nudos. -/
def LeyPaso : Prop :=
  ∀ (α R : Type) [CommRing R] (Q : α → α → R), (∀ a b, Q a b = Q b a) →
    ∀ (p : α) (F : MvPolynomial α R),
      gauss Q (MvPolynomial.X p * F) = ∑ q ∈ F.vars, Q p q * gauss Q (MvPolynomial.pderiv q F)

/-! ## Puertos, entradas y vértices del catálogo -/

/-- Un nudo se reparte en dos: cualquiera (peso uno) y libre (peso 1/u - 1, sólo extremos de campo). -/
inductive Modo
  | sitio | nudo | libre | marca
  deriving DecidableEq

abbrev Pto := Modo × ReinasExtraccion.Linea

def signoM : Modo → DosL
  | .sitio => -1 | .marca => -1 | .nudo => 1 | .libre => 1

/-- Precio del extremo de un enlace: `true` si el tramo adyacente es de campo. -/
def extremo : Modo → Bool → DosL
  | .libre, false => 0
  | .marca, false => sube u
  | _, _ => 1

def identidad : Modo → Modo → DosL
  | .sitio, .sitio => -1
  | .sitio, .nudo => 1 | .nudo, .sitio => 1
  | .sitio, .marca => -sube u | .marca, .sitio => -sube u
  | .nudo, .marca => sube u | .marca, .nudo => sube u
  | .libre, .marca => sube u | .marca, .libre => sube u
  | _, _ => 0

/-- La entrada de dos puertos, con las dos columnas juntas. -/
def arista (τ : Perfil → ReinasExtraccion.Linea → ReinasExtraccion.Linea → Dos) (p q : Pto) : DosL :=
  (if p.2 = q.2 then identidad p.1 q.1 else 0) +
    signoM p.1 * signoM q.1 * ∑ t : Perfil, extremo p.1 t.1 * extremo q.1 t.2 * sube (τ t p.2 q.2)

section Motor
variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

/-- Campo elemental, sin sitios cuadráticos. -/
def elemental (t : Perfil) (i j : ReinasExtraccion.Linea) : Dos :=
  if i ∈ A.S ∧ j ∈ A.S then directa (punta t.1) (punta t.2) A.E i j else 0

/-- Campo con todos los caminos de sitios cuadráticos, hasta el orden del motor. -/
def caminos (t : Perfil) (i j : ReinasExtraccion.Linea) : Dos :=
  if h : i ∈ A.S ∧ j ∈ A.S then
    matrizFinita A.S A.β A.δ A.E A.N t ⟨i,h.1⟩ ⟨j,h.2⟩ else 0

def Q0 := arista (elemental A)
def QC := arista (caminos A)

/-- El par de sitios cuadráticos, antes de absorberlo. -/
def cuadro : MvPolynomial Pto DosL :=
  ∑ i ∈ A.S, ∑ j ∈ A.S, MvPolynomial.C (num (1/2) * sube (sitio A.δ i j)) *
    (MvPolynomial.X (Modo.sitio,i) * MvPolynomial.X (Modo.sitio,j))

variable (M) in
def polSitio (F : Finset Fam) (p : Fin M.T.n × Fin M.T.n) : Dos :=
  ∑ b ∈ (M.X.sitio F p.1 p.2).claves, fija ((M.X.sitio F p.1 p.2).peso b) *
    (PowerSeries.X:Dos)^(M.etiquetas.sitio F p.1 p.2 b + 1)

def familias : List Fam := [.R,.C,.D,.A]

/-- Un sitio con sus tres o cuatro familias, o un nudo con su clase, su línea y su valencia. -/
abbrev Indice (M : Motor s K) :=
  (Finset Fam × (Fin M.T.n × Fin M.T.n)) ⊕ (Bool × ReinasExtraccion.Linea × ℕ)

def lineasDe (T : Tablero) : Finset ReinasExtraccion.Linea :=
  (univ : Finset Fam).biUnion fun f => (T.lineas f).image (fun x => (f,x))

variable (M) in
def indices (B : ℕ) : Finset (Indice M) :=
  ((univ.filter fun F : Finset Fam => F.card = 3 ∨ F.card = 4) ×ˢ univ).disjSum
    (univ ×ˢ lineasDe M.T ×ˢ Icc 3 B)

variable (M) in
def vertice : Indice M → Vertice Pto DosL
  | .inl (F,p) => ⟨sube (polSitio M F p),
      (familias.filter (· ∈ F)).map fun f => (Modo.sitio,M.T.linea f p)⟩
  | .inr (b,x,l) => ⟨num (pesoNudo l : ℂ) * (if b then ui - 1 else 1),
      List.replicate l (if b then Modo.libre else Modo.nudo,x)⟩

variable (M) in
def lineasMarca : Finset ReinasExtraccion.Linea :=
  ({Fam.R,Fam.C} : Finset Fam).biUnion fun f => (M.T.lineas f).image (fun x => (f,x))

variable (M) in
def marcaEn (x : ReinasExtraccion.Linea) : Vertice Pto DosL :=
  ⟨num ((1/(2*M.T.s) : ℝ) : ℂ),[(Modo.marca,x)]⟩

variable (M) in
abbrev vertices (B : ℕ) : MvPolynomial Pto DosL := familia (indices M B) (vertice M)

/-- Suma conexa sin marca con n+1 vértices. El divisor es el de los vértices ordenados. -/
def conexaU (B n : ℕ) : DosL :=
  fac (n+1) * ∑ i ∈ indices M B, conexa (QC A) (indices M B) (vertice M) (vertice M i) n
/-- Suma conexa que lleva la marca, con otros n vértices. -/
def conexaV (B n : ℕ) : DosL :=
  fac n * ∑ x ∈ lineasMarca M, conexa (QC A) (indices M B) (vertice M) (marcaEn M x) n
/-- Suma de todas las palabras de n vértices, conexas o no. -/
def total (B n : ℕ) : DosL := fac n * gauss (QC A) (vertices M B ^ n)

/-- El catálogo del motor es la suma conexa de palabras: una sola vez cada diagrama. -/
def LeyCatalogo : Prop :=
  ∀ {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) (a g B : ℕ), 5*a+2*g+2 ≤ B →
    (∑ D ∈ todos M false (a+3*g), Red.abierta A D a g) = leeL (∑ n ∈ range B, conexaU A B n) a g ∧
    (∑ D ∈ todos M true (a+3*g), Red.abierta A D a g) = leeL (∑ n ∈ range B, conexaV A B n) a g

/-- Cada vértice cuesta al menos uno en 5a+2g y ningún grado auxiliar es negativo. -/
def LeyOrden : Prop :=
  ∀ {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) (B n a : ℕ) (g : ℤ),
    (leeL (total A B n) a g ≠ 0 → 0 ≤ g ∧ (n:ℤ) ≤ 5*a+2*g) ∧
    (leeL (conexaU A B n) a g ≠ 0 → 0 ≤ g ∧ (n:ℤ)+1 ≤ 5*a+2*g) ∧
    (leeL (conexaV A B n) a g ≠ 0 → 0 ≤ g ∧ (n:ℤ)+1 ≤ 5*a+2*g)

/-- El tramo es la identidad menos el campo elemental. -/
def Tramos (A : Red.Datos M) : Prop :=
  ∀ i ∈ A.S, ∀ j ∈ A.S,
    tramo A.β (punta false) i j = (if i = j then 1 else 0) ∧
    tramo A.β (punta true) i j = -(fija (totalPaq (A.E i j)) * u)

/-- Absorción de los sitios cuadráticos en el campo. El factor común es el de los ciclos puros. -/
def LeyAbsorcion : Prop :=
  ∀ {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M), Tramos A → ∃ W : Dos,
    (∀ F : MvPolynomial Pto DosL, ∀ a ≤ A.N, ∀ g : ℤ,
      leeL (∑ k ∈ range (A.N+1), fac k * gauss (Q0 A) (cuadro A ^ k * F)) a g =
        leeL (sube W * gauss (QC A) F) a g) ∧
    ∀ G, Cerca A.N G (dz W) (dz (dos M.ciclos) * W)

end Motor

/-! ## Enlace del motor con la tabla de soportes -/

/-- La trayectoria x sobre las líneas L y los datos locales A describen los mismos pesos.
La función ν nombra las líneas. -/
structure Realiza {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) (U : Atomos)
    (L R C : Finset ℕ) (x : Finset ℕ → ℂ → ℂ) (r : ℝ) (ν : ℕ → ReinasExtraccion.Linea) : Prop where
  fondo : FondoAxial U L R C s
  regular : ∀ e ∈ U, AnalyticAt ℂ (x e) 0
  noVacio : ∀ e ∈ U, e.Nonempty
  /-- La acción suma sobre todo el catálogo: fuera de L no puede quedar peso. -/
  fuera : ∀ e ∈ U, ¬ e ⊆ L → x e = fun _ => 0
  margen : ∀ᶠ z in nhds (0:ℂ), ReinasMetas.Exterior.Margen U L x z
  nombres : Set.InjOn ν L
  soporte : A.S = L.image ν
  lineas : ∀ i, i ∈ lineasDe M.T ↔ i ∈ A.S
  ejes : lineasMarca M = (R ∪ C).image ν
  tramos : Tramos A
  campo : ∀ i ∈ L, ∀ j ∈ L,
    totalPaq (A.E (ν i) (ν j)) = (dTorres (R.image ν) (C.image ν) s (ν i) (ν j) : ℂ)
  pares : ∀ i ∈ L, ∀ j ∈ L, sitio A.δ (ν i) (ν j) = if i = j then 0 else
    ∑ k ∈ range A.N, fija (∑ e ∈ (fibrasFila U L).filter (fun e => i ∈ e ∧ j ∈ e),
      escalon (2*r) (x e) k) * PowerSeries.X^(k+1)
  sitios : ∃ c : Fin M.T.n × Fin M.T.n → Finset ℕ,
    (∀ p F, 3 ≤ F.card → polSitio M F p = if c p ∈ fibrasFila U L then
      ∑ k ∈ range A.N, fija (escalon (2*r) (x (c p)) k) * PowerSeries.X^(k+1) else 0) ∧
    (∀ p, c p ∈ fibrasFila U L → (c p).image ν = univ.image (fun f => M.T.linea f p)) ∧
    (∀ p q, c p ∈ fibrasFila U L → c p = c q → p = q) ∧
    (∀ e ∈ fibrasFila U L, 2 < e.card → ∃ p, c p = e)

variable {s : ℕ} {K : ℝ} (M : Motor s K) in
/-- Sólo los nudos, sin ningún sitio. -/
def nudosM (B : ℕ) : MvPolynomial Pto DosL :=
  familia ((univ : Finset Bool) ×ˢ lineasDe M.T ×ˢ Icc 3 B) (fun i => vertice M (.inr i))

/-- Identidad local. Los nudos convierten un producto de factores de línea 1+τ en el peso factorial:
cero si se repite una línea y, si no, el momento con h ejes ocupados. No interviene ningún sitio. -/
def LeyNudos : Prop :=
  ∀ {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) {U : Atomos}
    {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {r : ℝ} {ν : ℕ → ReinasExtraccion.Linea},
    Realiza A U L R C x r ν →
    ∀ l : List ℕ, (∀ i ∈ l, i ∈ L) →
      (l.filter (· ∈ R)).length = (l.filter (· ∈ C)).length →
    ∀ g B : ℕ, 2*g+l.length+2 ≤ B →
      let Y : MvPolynomial Pto DosL := (l.map fun i => 1 + MvPolynomial.X (Modo.sitio,ν i)).prod
      (s:ℂ)^g * leeL (∑ n ∈ range (B+1), fac n * gauss (Q0 A) (nudosM M B ^ n * Y)) 0 g =
        (if l.Nodup then ReinasComponentes.brutoW (l.filter (· ∈ R)).length g else 0) ∧
      (s:ℂ)^g * leeL (∑ n ∈ range (B+1), fac n * gauss (Q0 A)
          ((∑ y ∈ lineasMarca M, (marcaEn M y).mono) * (nudosM M B ^ n * Y))) 0 g =
        (if l.Nodup then ReinasComponentes.diferenciaW (l.filter (· ∈ R)).length g else 0)

open ReinasC2Pesos.Comun (fisica tabla)
open ReinasC2Pesos (Formula.masa)

/-- La tabla de soportes es el funcional elemental con los sitios cuadráticos como vértices.
Sin marca y con una marca, con la misma ventana. -/
def LeyFisica : Prop :=
  ∀ {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) {U : Atomos}
    {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {r : ℝ} {ν : ℕ → ReinasExtraccion.Linea},
    Realiza A U L R C x r ν →
    ∀ a ≤ A.N, ∀ g B : ℕ, 5*a+2*g+2 ≤ B →
      ReinasC2Pesos.Formula.masa (tabla U L R x r) false a g = (s:ℂ)^g *
        leeL (∑ k ∈ range (A.N+1), fac k * gauss (Q0 A) (cuadro A ^ k *
          ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n)) a g ∧
      ReinasC2Pesos.Formula.masa (tabla U L R x r) true a g = (s:ℂ)^g *
        leeL (∑ k ∈ range (A.N+1), fac k * gauss (Q0 A) (cuadro A ^ k *
          ((∑ y ∈ lineasMarca M, (marcaEn M y).mono) *
            ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n))) a g

/-! ## La ley general y las dos especializaciones -/

/-- Una sola ley de pesos para toda trayectoria con datos locales, en la ventana del motor. -/
def LeyPesos : Prop :=
  ∀ {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) {U : Atomos}
    {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {r : ℝ} {ν : ℕ → ReinasExtraccion.Linea},
    Realiza A U L R C x r ν →
    ∀ (m : Bool) (a : ℕ), (if m then a ≤ A.N else a < A.N) → ∀ g : ℕ,
      Red.coeficiente A m a g = fisica (tabla U L R x r) m a g

/-- Padre e hijas a la vez: basta un dato de rama cualquiera. -/
def LeyRama : Prop :=
  ∀ {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ} {w : Finset ℕ → ℂ → ℂ}
    (Y : ReinasRefina.DatosRama n s J p b B K r D L R C w),
    Realiza (datosFila Y) (ReinasCorrespondencia.catalogo n D) L R C
      (ReinasMetas.Exterior.viva L Y.x) r (ReinasMetas.Exterior.nombre n)

/-- Datos locales de una hoja de torres: el motor equilibrado con la tabla T. -/
def RealizaHoja {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)
    (T : Fin s → Fin s → ℝ) (ρ : ℝ) : Prop :=
  ∃ ν : ℕ → ReinasExtraccion.Linea, Realiza A (ReinasC2Pesos.Torres.base s)
    (ReinasC2Pesos.Torres.lineas s) (ReinasC2Pesos.Torres.filas s) (ReinasC2Pesos.Torres.cols s)
    (ReinasC2Pesos.Torres.camino T) ρ ν

end
end FilasR6
