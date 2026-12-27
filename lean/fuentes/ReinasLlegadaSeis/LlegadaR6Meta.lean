import ReinasC2Absorcion

/-!
# Llegada: enunciado corregido y leyes

Sólo definiciones y leyes, sin pruebas. `ReinasC2Pesos.Llegada` es falsa (`Refuta.lean`): en las ramas de
una fila activa pide `CampoLocal` en `Cara.atomos`, que no contiene las torres ficticias del fondo. Aquí las
ramas se escriben en el catálogo extendido `catalogo n (Cara.lineas R G)`, con peso uno en los átomos de la
cara y cero en los demás; las hojas no cambian. El enunciado corregido es `LlegadaR6`, y de él sale
`ReinasC2Cierre.Llegada` (`EnsamblaLlegada.lean`), que es la entrada que usa el cierre de c₂.

* Parte 1. Catálogo extendido, pesos y enunciado corregido.
* Parte 2. Masas de equilibrio y potencial de orden J de una máscara con pesos; potencial de la hoja.
* Parte 3. Ley de pesos de los diagramas. Se demuestra aparte y entra como hipótesis.
* Parte 4. Las seis leyes de la llegada.
-/

namespace ReinasLlegadaSeis
open Finset Filter Topology Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasComponentes ReinasComponentes.Llegada
open ReinasEstabilidad (OrdenFila Posicion ParcialLegal)
open ReinasTrayecto (numerados Corto vivas parada)
open ReinasRefina (DatosRama ejesF ejesC)
open ReinasDiscos (extiendeCero proyeccion)
open ReinasDiscos.Ancla (Clase)
open ReinasMetas.Exterior (soporte tablero sitio)
open ReinasFibras.Hoja (Escala base comun)
open ReinasC2Fisica ReinasC2Restos.Terminal
open ReinasEmpareja (Precios.mascara)
open ReinasOperador (gradoAux)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {n s : ℕ} {lam : ℝ}

/-! ## Parte 1. Enunciado corregido -/

/-- Catálogo de la cara: vacantes, casillas de cuatro líneas y todas las torres de los ejes libres, también las
ficticias. Es el mismo catálogo de la clase exterior. -/
def catalogoCara (R G : Fin s → Fin n) : Atomos := catalogo n (Cara.lineas R G)

/-- Peso uno en los átomos de la cara Y y cero en los ficticios. -/
def pesoCara (R G : Fin s → Fin n) (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) (e : Finset ℕ) : ℝ :=
  if e ∈ Cara.atomos R G A Y then 1 else 0

/-- Como `Terminal.campos`, con las ramas en el catálogo extendido. La razón de pesos se pide en todas las
opciones de la fila; en las ficticias vale cero. -/
def camposR6 (a : Escala lam) (J p : ℕ) (R G : Fin s → Fin n) (A : Finset (Fin s × Fin s))
    (Y : Finset (Fin s)) (P : Finset ℕ → ℝ) : Prop :=
  ∀ D T, Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) D T →
    (T = ∅ → Datos a J n (s-Y.card) (Cara.atomos R G A Y) D (P D)) ∧
    (T ≠ ∅ → ∃ i ∈ Y, R i ∈ T ∧ ∃ W F,
      CampoLocal n J p a.c (base a) (comun a J) (catalogoCara R G) D (R i).val W F ∧
      ∀ e ∈ ramaFila (catalogoCara R G) D (R i).val,
        pesoMascara D W F e 1 = ((pesoCara R G A Y e * Real.exp (P (D \ e) - P D) : ℝ) : ℂ))

/-- Como `Trayectoria.Construccion`, con `camposR6`. -/
def ConstruccionR6 {n : ℕ} {lam : ℝ} (C σ α : ℝ) (a : Escala lam)
    (J p : ℕ) (η : ℝ) (π : OrdenFila n) (t : ℕ) (q : Posicion n) (V : ℝ) : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ 4 + 24*W ≤ caja (comun a J) ∧
    ∀ (R G : Fin (n-t) → Fin n), numerados π t q R G →
      ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      ReinasNexos.Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v →
      let c := ReinasEmpareja.Llegada.origen u v M
      let F := ReinasC2Cierre.Mascaras.fisico R G (Precios.mascara π t q R G) M
      let r := 32*ReinasC2Cierre.Mascaras.K C σ*(α*C)
      ∃ Q : (Fin (n-t) → ℂ) × ReinasC2Cierre.Mascaras.Estado n (n-t) → ℂ,
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ < r → F (y,x) = 0 → AnalyticAt ℂ Q (y,x)) ∧
      (∀ (Y : Finset (Fin (n-t))) (b : ℂ), ‖b‖ = 4 → ∀ x, ‖x‖ < r →
        F (rayo Y b,x) = 0 → ‖Q (rayo Y b,x)‖ ≤ W*((n-t:ℕ):ℝ)^2) ∧
      (∀ x, ‖x‖ < r → F (bandera univ,x) = 0 → V = c + (Q (bandera univ,x)).re) ∧
      (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
        ∀ x, ‖x‖ < r → F (bandera Y,x) = 0 →
        ∃ T : Finset ℕ → ℝ, T (Cara.lineas R G) = c + (Q (bandera Y,x)).re ∧
          camposR6 a J p R G (Precios.mascara π t q R G) Y T)

/-- Enunciado corregido de la llegada, con el mismo orden de cuantificadores que el original. -/
def LlegadaR6 : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧ R^2 ≤ 4/3 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : Escala lam) (d : ℕ),
      a.C = 2*C ∧ a.ρ = 1-(1-max σ 0)/2 ∧ 2*a.c ≤ b ∧
      ReinasDiscos.Ancla.techo a.C a.E a.ρ + 1 + a.W ≤ ReinasFibras.Hoja.tope a J ∧
      2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (ReinasFila.Fisico.procesoFisico ReinasConjunto.Λlazos m J n).desvio π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        ConstruccionR6 C σ α a J p η π (parada b n) z (ReinasTasas.P J m b ρ π (parada b n) z)

/-! ## Parte 2. Potencial de una máscara con pesos -/

/-- Masas equilibradas de la máscara L con pesos w: forma producto y masa uno en cada línea libre. -/
structure Masas (U : Atomos) (w : Finset ℕ → ℝ) (L : Finset ℕ) (q : Finset ℕ → ℝ) : Prop where
  fuera : ∀ a, a ∉ fibrasFila U L → q a = 0
  dual : ∃ u : ℕ → ℝ, ∀ a ∈ fibrasFila U L, q a = w a * Real.exp (∑ i ∈ a, u i)
  eq : ∀ i ∈ L, ∑ a ∈ ramaFila U L i, q a = 1

/-- Masas elegidas; su unicidad es parte de las pruebas. -/
def masasDe (U : Atomos) (w : Finset ℕ → ℝ) (L : Finset ℕ) : Finset ℕ → ℝ :=
  if h : ∃ q, Masas U w L q then h.choose else fun _ => 0

/-- Filas libres de la máscara. -/
def talla (n : ℕ) (L : Finset ℕ) : ℕ := (ejesF n L).card

/-- Masas del fondo de torres. -/
def masasFondo (n : ℕ) (L : Finset ℕ) (a : Finset ℕ) : ℝ := precioOrigen (ejesF n L) (ejesC n L) (talla n L) a

/-- W = G + Π en las líneas de lazos, con las masas q. -/
def gramMasas (n : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) :
    Matrix (soporte n L) (soporte n L) ℂ :=
  ReinasFibras.Tubo.soporteGram n U L (ejesF n L) (ejesC n L) (talla n L) (fun a _ => (q a : ℂ)) 0

/-- Sitios: la masa de la casilla de cuatro líneas, la misma en todas las direcciones. -/
def sitiosMasas (n : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) : SitiosZ (tablero n (talla n L) L) :=
  fun F i j z => sitio (n:=n) U L (fun a _ => (q a : ℂ)) F i j () z

/-- Aristas: el campo d = I − G⁺ de `ins_campos`. -/
def aristasMasas (n : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) : AristasZ :=
  fun i j _ => extiendeCero (soporte n L)
    (1 - (gramMasas n U L q)⁻¹ + proyeccion (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L))
      (talla n L)) i j

/-- Suma de las contracciones de costes 0 a J. -/
def lazosMasas (J n : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) : ℂ :=
  lazosZ (T:=tablero n (talla n L) L) (sitiosMasas n U L q) (aristasMasas n U L q) J 0

/-- Potencial de orden J en las masas equilibradas. Es `ReinasFibras.Tubo.punto` sin su término de calibre. -/
def potBalance (J n : ℕ) (U : Atomos) (L : Finset ℕ) (q : Finset ℕ → ℝ) : ℝ :=
  logUnif (talla n L) + ∑ a ∈ fibrasFila U L, (q a - masasFondo n L a) -
    (Real.log ‖(gramMasas n U L q).det‖ - Real.log 2)/2 +
    (lazosMasas J n U L q - lazosMasas J n U L (masasFondo n L)).re

/-- Potencial P_J de la máscara L con pesos w (`eq:potential`). La entropía relativa es la suma de los
potenciales de línea. -/
def potPesos (J n : ℕ) (U : Atomos) (w : Finset ℕ → ℝ) (L : Finset ℕ) : ℝ :=
  let q := masasDe U w L
  potBalance J n U L q - ∑ a ∈ fibrasFila U L, q a * Real.log (q a / w a)

/-- Potencial de una máscara superviviente de la cara Y, con pesos unidad. -/
def potCara (J : ℕ) (R G : Fin s → Fin n) (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s))
    (L : Finset ℕ) : ℝ := potPesos J n (catalogoCara R G) (pesoCara R G A Y) L

/-- Masas de la hoja de torres con matriz D, en sus propias líneas. -/
def masasHoja (D : Fin s → Fin s → ℝ) : Finset ℕ → ℝ :=
  Function.extend (ReinasSaldo.Torres.par s) (fun e : Fin s × Fin s => D e.1 e.2) (fun _ => 0)

/-- P_J(D) en una hoja biestocástica. -/
def valorHoja (J : ℕ) (D : Fin s → Fin s → ℝ) : ℝ :=
  potBalance J s (catalogo s (ReinasC2Pesos.Torres.lineas s)) (ReinasC2Pesos.Torres.lineas s) (masasHoja D)

/-- `Terminal.Germen` con sus cuatro parámetros a la vista. -/
def GermenEn (K r R W : ℝ) (J N : ℕ) (D : Fin s → Fin s → ℝ) (v : ℝ) : Prop :=
  ∃ P : ℂ → ℂ, DifferentiableOn ℂ P (closedBall 0 R) ∧
    P 1 = ((v-logUnif s:ℝ):ℂ) ∧ (∀ z ∈ closedBall (0:ℂ) R, ‖P z‖ ≤ W) ∧
    ∃ (M : Motor s K) (x : SitiosZ M.T) (b : AristasZ) (c : ℂ → ℂ),
     (∀ F i j, Ajuste r N (x F i j) (sitioZ M.etiquetas F i j)) ∧
     (∀ i j, Ajuste r N (b i j) (campoZ M.etiquetas i j)) ∧
     ReinasUnica.AlRadio r N c (olvidaG M.ciclos) ∧
     (P =ᶠ[𝓝 0] fun z => potencialZ s J (fun _ => 0) c x b z - logPlano s) ∧
     ReinasC2Restos.Recorte.Primitivas M D r N (gradoAux N J)

/-- Cotas de las masas de un estado del árbol: difusión y brecha con el proyector. -/
structure CotasMasas (n : ℕ) (U : Atomos) (L : Finset ℕ) (B γ : ℝ) (q : Finset ℕ → ℝ) : Prop where
  dif : ∀ a ∈ fibrasFila U L, 1 < a.card → q a ≤ B/(talla n L)
  brecha : ReinasFirmada.Coerciva (ReinasDoble.Equilibrio.gramAxial U L (ejesF n L) (ejesC n L) (talla n L)
    (fun a _ => (q a : ℂ)) 0) γ

/-! ## Parte 3. Ley de pesos -/

/-- Igualdad de pesos de los diagramas para cualquier trayectoria con datos locales y ejes físicos.
Contiene `ReinasC2Absorcion.filas` (`EnsamblaLlegada.filasDePesos`) y, con el tablero de lado s, la igualdad
`hoja` (`ControlLlegada.hojaDeRama`). -/
def LeyPesosRama : Prop :=
  ∀ {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ} {w : Finset ℕ → ℂ → ℂ}
    (Y : DatosRama n s J p b B K r D L R C w), R = ejesF n L → C = ejesC n L → ReinasC2Absorcion.rama Y

/-! ## Parte 4. Leyes de la llegada -/

/-- L1 (bloque Q3). Potencial común en el polidisco de radio 8, cota cuadrática en el círculo de radio 4 y
valor en todas las banderas. Las constantes no dependen de la partición m ni del radio ρ. -/
def LeyPotencialComun : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∀ J : ℕ, 2 ≤ J → ∃ W : ℝ, 0 ≤ W ∧ ∀ᶠ n : ℕ in atTop,
      ∀ (π : OrdenFila n) (q : Posicion n), ParcialLegal π (parada b n) q → Corto π (parada b n) q α →
      ∀ R G, numerados π (parada b n) q R G → ∀ M u v,
      ReinasNexos.Escala.Equilibrio (Precios.mascara π (parada b n) q R G) C σ M u v →
      ∃ g : (Fin (n-parada b n) → ℂ) → ℂ, AnalyticOnNhd ℂ g (ball 0 8) ∧
        (∀ (Y : Finset (Fin (n-parada b n))) (b' : ℂ), ‖b'‖ = 4 →
          ‖g (rayo Y b')‖ ≤ W*((n-parada b n:ℕ):ℝ)^2) ∧
        ∀ Y : Finset (Fin (n-parada b n)),
          potCara J R G (Precios.mascara π (parada b n) q R G) Y (Cara.lineas R G) =
            ReinasEmpareja.Llegada.origen u v M + (g (bandera Y)).re

/-- L2 (bloque Q3). Con todas las filas activas, el potencial de la cara es el del proceso físico. Es una
igualdad exacta: las oblicuas sin casillas llevan una vacante de masa uno y no aportan nada. -/
def LeyExtremoFisico : Prop :=
  ∀ {n t J : ℕ} {C σ α : ℝ} {π : OrdenFila n} {q : Posicion n} {R G : Fin (n-t) → Fin n}
    {M : Fin (n-t) → Fin (n-t) → ℝ} {u v : Fin (n-t) → ℝ},
    1 ≤ C → σ < 1 → 0 < α → α ≤ ReinasC2Cierre.Mascaras.umbral C σ → ParcialLegal π t q → Corto π t q α →
    numerados π t q R G → ReinasNexos.Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v →
    ReinasFila.Fisico.potencialMascara ReinasConjunto.Λlazos J n (vivas π t q) (n-t) =
      potCara J R G (Precios.mascara π t q R G) univ (Cara.lineas R G)

/-- L3 (bloques Q2 y Q4). En una hoja de la cara hay una carta equilibrada y el potencial de la cara es
q + P_J(D). Es la covariancia por cambio de escala y de nombres. -/
def LeyCartaHoja : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ η : ℝ, 0 < η ∧ η ≤ 1/4 ∧
    ∀ {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {Y : Finset (Fin s)}
      {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {L : Finset ℕ} (J : ℕ),
      Function.Injective R → Function.Injective G → ReinasNexos.Escala.Equilibrio A C σ M u v →
      (Y.card:ℝ) ≤ η*s →
      Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) L ∅ →
      ∃ (H : PlanoTorres (s-Y.card) (Cara.atomos R G A Y) L (fun _ => 1))
        (D : Fin (s-Y.card) → Fin (s-Y.card) → ℝ) (f g : Fin (s-Y.card) → ℝ) (q : ℝ),
        Clase D (2*C) (1-(1-σ)/2) ∧ (∀ i, ∑ j, D i j = 1) ∧ (∀ j, ∑ i, D i j = 1) ∧
        (∀ i j, H.entrada i j = f i * g j * D i j) ∧
        (∏ _v ∈ H.V, (1:ℝ)) * ((∏ i, f i) * ∏ j, g j) = Real.exp q ∧
        potCara J R G A Y L = q + valorHoja J D

/-- L4 (bloques Q1 y Q2). Germen de la hoja en el disco: motor con sus datos locales, potencial holomorfo y
acotado y valor en uno. El radio r, el disco R y la constante K se fijan antes de J. -/
def LeyGermenHoja : Prop :=
  LeyPesosRama → ∀ C ρ : ℝ, 1 ≤ C → 0 ≤ ρ → ρ < 1 → ∃ K₀ : ℝ, 1 ≤ K₀ ∧ ∀ K, K₀ ≤ K →
    ∃ r R : ℝ, 0 < r ∧ r ≤ 1/288 ∧ 1 < R ∧ R*ρ < 1 ∧ ∀ J : ℕ, 2 ≤ J → ∃ W : ℝ, ∀ c : ℝ, 0 < c →
      ∀ᶠ n : ℕ in atTop, ∀ {s : ℕ} (D : Fin s → Fin s → ℝ), c*(n:ℝ) ≤ (s:ℝ) → Clase D C ρ →
        (∀ i, ∑ j, D i j = 1) → (∀ j, ∑ i, D i j = 1) →
        GermenEn K r R W J (ordenInsercion J n) D (valorHoja J D)

/-- L5 (bloque Q4, Lema de las caras pequeñas). En todo estado alcanzable hay masas equilibradas con la misma
difusión y la misma brecha. El fondo axial y el número de filas de cada estado ya están demostrados
(`ControlLlegada.fondoEstado`). -/
def LeyCaraChica : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ η B γ : ℝ, 0 < η ∧ η ≤ 1/4 ∧ 1 ≤ B ∧ 0 < γ ∧ γ ≤ 1 ∧
    ∀ {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {Y : Finset (Fin s)}
      {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {D : Finset ℕ} {T : Finset (Fin n)},
      Function.Injective R → Function.Injective G → ReinasNexos.Escala.Equilibrio A C σ M u v →
      (Y.card:ℝ) ≤ η*s →
      Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) D T →
      ∃ q, Masas (catalogoCara R G) (pesoCara R G A Y) D q ∧ CotasMasas n (catalogoCara R G) D B γ q

/-- L6 (bloque Q4). Rama de una fila en una máscara con pesos no negativos, masas equilibradas, difusión y
brecha: la misma construcción de la clase exterior con las masas q en lugar de las de Poisson. El número de
pasos p no depende de J. -/
def LeyRamaPesos : Prop :=
  LeyPesosRama → ∀ b : ℝ, 0 < b → b < 1 → ∀ B γ : ℝ, 1 ≤ B → 0 < γ → γ ≤ 1 → ∃ K₀ : ℝ, 1 ≤ K₀ ∧
    ∀ K, K₀ ≤ K → ∃ p : ℕ, ∀ J : ℕ, 2 ≤ J → ∃ B₁ : ℝ, ∀ᶠ n : ℕ in atTop,
      ∀ {D L : Finset ℕ} {w q : Finset ℕ → ℝ} {j : ℕ}, (∀ a, 0 ≤ w a) → L ⊆ D →
        FondoAxial (catalogo n D) L (ejesF n L) (ejesC n L) (talla n L) → 3/4*b*(n:ℝ) ≤ (talla n L : ℝ) →
        Masas (catalogo n D) w L q → CotasMasas n (catalogo n D) L B γ q → j ∈ ejesF n L →
        ∃ W F, CampoLocal n J p (b/2) (baseDiagramas*K^18) B₁ (catalogo n D) L j W F ∧
          ∀ e ∈ ramaFila (catalogo n D) L j, pesoMascara L W F e 1 =
            ((w e * Real.exp (potPesos J n (catalogo n D) w (L \ e) - potPesos J n (catalogo n D) w L) : ℝ) : ℂ)

/-- Todas las leyes propias de la llegada. -/
def LeyesLlegada : Prop :=
  LeyPotencialComun ∧ LeyExtremoFisico ∧ LeyCartaHoja ∧ LeyGermenHoja ∧ LeyCaraChica ∧ LeyRamaPesos

end
end ReinasLlegadaSeis
