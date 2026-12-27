import ReinasContinuacion.FisicoMeta

/-!
# P2, B3 y P4 partidas en lemas

Enunciados sin pruebas. Las leyes son proposiciones. Prefijos de los nombres: `fx_` (puntos), `fz_` (matrices), `fc_`
(contracción), `fr_` (referencia), `fs_` (residuo), `fb_` (brecha rectangular), `fq_` (ensamblaje).

* Parte D. Definiciones auxiliares: densidad ν₁, vacancia escalada, semillas de referencia, raíz
  pequeña de Bethe, enlace, núcleo de comparación y valor de un patrón.
* Parte P2. Existencia de los puntos desde B3 (tipo F, con la biblioteca).
* Parte R. Perfil, semillas y residuo de la referencia (tipo F).
* Parte G. Brecha rectangular (`PorPatrones`) y brecha completa con márgenes aproximados (tipo F).
* Parte N. Coercividad, inversa local, raíz de Bethe y contracción en norma del máximo (F y P).
* Parte E. Ensamblajes: reconstrucción cuantitativa, B3 y P4.

Convención: las leyes que dependen del perfil llevan `LeyPerfilUno →`; las genéricas no.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-! ## Parte D. Definiciones auxiliares -/

/-- Densidad de masa uno ν₁ del perfil físico. -/
def nuUno (r c : ℝ) : ℝ := densidadUno perfilFisico r c

/-- Vacancia escalada u/(u + x(1−u)); `vacRef n j x = vacEscala (vacLinea n j) x`. -/
def vacEscala (u x : ℝ) : ℝ := u / (u + x * (1 - u))

/-- Potencial de referencia de la línea de código j a fracción x: ½ log(b₀/(nx)) + log r en filas y
columnas, log(u/U(x)) en las oblicuas. -/
def potRef (n : ℕ) (x : ℝ) (j : ℕ) : ℝ :=
  if j < n then
    Real.log (perfilFisico.b₀ / ((n:ℝ) * x)) / 2 + Real.log (perfilFisico.fila (centroCasilla n j))
  else if j < 2*n then
    Real.log (perfilFisico.b₀ / ((n:ℝ) * x)) / 2 +
      Real.log (perfilFisico.columna (centroCasilla n (j - n)))
  else Real.log (vacRef n j x)

/-- Semillas de referencia de la máscara L: forma producto exacta, exp de la lectura de `potRef`. -/
def semillaRef (n : ℕ) (L : Finset ℕ) (x : ℝ) (a : Ind n L) : ℝ :=
  Real.exp (ReinasMascara.lectura (inc n L) (fun j => potRef n x (enumera L j)) a)

/-- Las mismas semillas como pesos sobre conjuntos de líneas. -/
def semillaPeso (n : ℕ) (L : Finset ℕ) (x : ℝ) : ReinasTrayecto.Peso :=
  pesoAtomos n L (semillaRef n L x)

/-- Semilla explícita de la casilla (i, c): b₀/(nx) · r_R · r_C · u/U de sus dos oblicuas. -/
def semillaCasilla (n : ℕ) (x : ℝ) (i c : Fin n) : ℝ :=
  perfilFisico.b₀ / ((n:ℝ) * x) * perfilFisico.fila (centroCasilla n i.val) *
    perfilFisico.columna (centroCasilla n c.val) *
    vacRef n (2*n + (ReinasEnergia.idD i c).val) x * vacRef n (4*n + (ReinasEnergia.idA i c).val) x

/-- Peso q positivo y a distancia logarítmica ≤ ε de las semillas en todas las casillas vivas (la
positividad hace falta: `Real.log` no distingue el signo). -/
def CercaSemilla (n : ℕ) (L : Finset ℕ) (x : ℝ) (q : ReinasTrayecto.Peso) (ε : ℝ) : Prop :=
  ∀ i c : Fin n, cuatro i c ⊆ L → 0 < q (cuatro i c) ∧
    |Real.log (q (cuatro i c) / semillaPeso n L x (cuatro i c))| ≤ ε

/-- Raíz pequeña de t(1−t)³ = y en [0, 1/4]; relleno 0 si no la hay. -/
def raizBethe (y : ℝ) : ℝ :=
  if h : ∃ t ∈ Set.Icc (0:ℝ) (1/4), t * (1 - t)^3 = y then h.choose else 0

/-- Función de enlace del átomo a con semilla y: raíz de Bethe en las casillas, exponencial en las
vacantes. Las masas de Bethe con potenciales v son `enlace n L y a (lectura v a)`. -/
def enlace (n : ℕ) (L : Finset ℕ) (y : Ind n L → ℝ) (a : Ind n L) (σ : ℝ) : ℝ :=
  if (inc n L a).card = 4 then raizBethe (y a * Real.exp σ) else y a * Real.exp σ

/-- Respuesta lineal de las masas de Bethe: t(1−t)/(1−4t) en las casillas y t en las vacantes. -/
def respuestaMasa (n : ℕ) (L : Finset ℕ) (q : Ind n L → ℝ) (a : Ind n L) : ℝ :=
  if (inc n L a).card = 4 then q a * (1 - q a) / (1 - 4 * q a) else q a

/-- Núcleo de comparación V = ν₁(centros)/(n−t) sobre las filas y columnas libres numeradas. -/
def nucleoRef (n t : ℕ) (R G : Fin (n-t) → Fin n) (i j : Fin (n-t)) : ℝ :=
  nuUno (centroCasilla n (R i).val) (centroCasilla n (G j).val) / ((n - t : ℕ) : ℝ)

/-- Valor del patrón T: suma sobre todas las cuaternas, con P en los vértices de T y V en los demás. -/
def valorPatron {m : ℕ} (P V : Fin m → Fin m → ℝ) (T : Patron) : ℝ :=
  ∑ x : Cuadro m, ∏ p : Esquina,
    if p ∈ T then P (x.1 p.1) (x.2 p.2) else V (x.1 p.1) (x.2 p.2)

/-- Centro común de los dieciséis patrones: ∫ ν₁(r₀,c₀) ν₁(r₀,c₁) ν₁(r₁,c₀) ν₁(r₁,c₁). -/
def centroPatrones : ℝ :=
  ∫ y in Set.Icc (0 : Fin 4 → ℝ) 1,
    nuUno (y 0) (y 2) * nuUno (y 0) (y 3) * nuUno (y 1) (y 2) * nuUno (y 1) (y 3)

/-! ## Parte P2. Existencia de los puntos desde B3 -/

/-- P2.1. Si las masas de Bethe elegidas reconstruyen, el punto de Bethe existe: si no existiera,
las masas serían nulas y el equilibrio de una fila libre daría 0 = 1. -/
def LeyBetheExiste : Prop :=
  ∀ {n t m : ℕ} {π : OrdenFila n} {z : Posicion n} {M ι γ : ℝ}, t < n → ParcialLegal π t z →
    ReconstruyeTC (Dfis m n) π t z (masaBethe n (vivas π t z)) M ι γ →
    ∃ q, EsPunto n (vivas π t z) 1 q

/-- P2.2. Poisson desde un perfil de Bethe (`padreReal` y `epsilonUniforme`; eq:bethe-poisson-local). -/
def LeyPoissonDesdePerfil : Prop :=
  ∀ {C b c γ : ℝ}, 0 < C → 0 < b → 0 < c → 0 < γ → γ ≤ 1 → ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ {t : ℕ} {π : OrdenFila n} {z : Posicion n} {q : ReinasTrayecto.Peso}, t ≤ n →
      ParcialLegal π t z → b * (n:ℝ) ≤ ((n - t : ℕ) : ℝ) → ReinasTrayecto.Perfil π t z q C c γ →
      ∃ p, EsPunto n (vivas π t z) 0 p

/-- P2.3. P2 es consecuencia de B3. -/
def LeyPuntosDesdeReconstruccion : Prop := LeyReconstruccionFisica → LeyExistePuntos

/-! ## Parte R. Perfil, semillas y residuo de la referencia -/

/-- R1. Cotas y regularidad del perfil físico: a = b₀c⁴ ≤ ν₁ ≤ A en el cuadrado, vacancias en [c,1]. -/
def LeyCotasPerfil : Prop :=
  LeyPerfilUno → ∃ a A c : ℝ, 0 < a ∧ a ≤ A ∧ 0 < c ∧ c ≤ 1 ∧ 0 < perfilFisico.b₀ ∧
    (∀ y ∈ Set.Icc (0:ℝ) 1, c ≤ perfilFisico.fila y ∧ perfilFisico.fila y ≤ A ∧
      c ≤ perfilFisico.columna y ∧ perfilFisico.columna y ≤ A) ∧
    (∀ y, c ≤ vacDif y ∧ vacDif y ≤ 1 ∧ c ≤ vacSum y ∧ vacSum y ≤ 1) ∧
    (∀ r ∈ Set.Icc (0:ℝ) 1, ∀ s ∈ Set.Icc (0:ℝ) 1, a ≤ nuUno r s ∧ nuUno r s ≤ A) ∧
    ∃ K : NNReal, LipschitzWith K perfilFisico.fila ∧ LipschitzWith K perfilFisico.columna ∧
      LipschitzWith K vacDif ∧ LipschitzWith K vacSum

/-- R2. Álgebra de la vacancia escalada u/U(x). -/
def LeyVacEscala : Prop :=
  ∀ {c u u' x : ℝ}, 0 < c → c ≤ u → u ≤ 1 → c ≤ u' → u' ≤ 1 → 0 ≤ x → x ≤ 1 →
    u ≤ vacEscala u x ∧ vacEscala u x ≤ 1 ∧ vacEscala u x * (u + x * (1 - u)) = u ∧
      |vacEscala u x - vacEscala u' x| ≤ |u - u'| / c^2

/-- R3. Las semillas son el producto del perfil: casillas y vacantes. -/
def LeySemillaProducto : Prop :=
  LeyPerfilUno → ∀ {n : ℕ} {L : Finset ℕ} {x : ℝ}, 0 < n → 0 < x →
    (∀ i c : Fin n, cuatro i c ⊆ L → semillaPeso n L x (cuatro i c) = semillaCasilla n x i c) ∧
    ∀ j ∈ L, 2*n ≤ j → j < 6*n → semillaPeso n L x {j} = vacRef n j x

/-- R4. Función generatriz de `coefMonomios` (generaliza `fm_coefSuma`, que es x = 1). -/
def LeyCoefGeneratriz : Prop :=
  ∀ {ι : Type} (a d : ℕ) (s : Finset ι) (u : ι → ℝ) (x : ℝ), a + s.card ≤ d →
    ∑ k : Fin (d+1), coefMonomios a s u k.val * x ^ k.val =
      x ^ a * ∏ i ∈ s, (u i + x * (1 - u i))

/-- R5. Las referencias de `Dfis` a fracción x son integrales de x U_D U_A, x⁴ ∏ U_D U_A y
x² U_opp. -/
def LeyReferenciaIntegral : Prop :=
  ∀ (m n : ℕ) (x : ℝ),
    (∀ j < n, ∀ k : Fin (m+1), referencia (axialFis m n j) x k =
      ∫ c in extremo m k.val..extremo m (k.val+1),
        x * (vacDif (centroCasilla n j - c) + x * (1 - vacDif (centroCasilla n j - c))) *
          (vacSum (centroCasilla n j + c) + x * (1 - vacSum (centroCasilla n j + c)))) ∧
    (∀ j, n ≤ j → j < 2*n → ∀ k : Fin (m+1), referencia (axialFis m n j) x k =
      ∫ r in extremo m k.val..extremo m (k.val+1),
        x * (vacDif (r - centroCasilla n (j-n)) + x * (1 - vacDif (r - centroCasilla n (j-n)))) *
          (vacSum (r + centroCasilla n (j-n)) + x * (1 - vacSum (r + centroCasilla n (j-n))))) ∧
    (∀ (T : Patron) (u : Caja (m+1)), referencia (cajaFis m T) x u =
      ∫ y in Set.Icc (cajaInf m u) (cajaSup m u),
        x^4 * ∏ v ∈ factoresVertice T, (vacVertice y v + x * (1 - vacVertice y v))) ∧
    ∀ (j : ℕ) (k : Fin (m+1)), objetivo (oblicuaFis m n j) x k =
      x^2 * ∫ r in segIni m n j k.val..segFin m n j k.val,
        (vacTransversal n j r + x * (1 - vacTransversal n j r))

/-- R6. Suma ponderada frente a referencias por cajas, con la discrepancia de recuentos. -/
def LeyRiemannDiscrepancia : Prop :=
  ∀ {ι κ : Type} [Fintype κ] [DecidableEq κ] (S : Finset ι) (I : ι → κ) (N : ℕ)
    (f : ι → ℝ) (F ref : κ → ℝ) (B ω : ℝ), 0 < N → (∀ k, |F k| ≤ B) →
    (∀ s ∈ S, |f s - F (I s)| ≤ ω) →
    |∑ s ∈ S, f s - (N:ℝ) * ∑ k, F k * ref k| ≤ (N:ℝ) * B * errorPart S I N ref + ω * S.card

/-- R7. Sumas por intervalos frente a la integral, con la oscilación en cada intervalo. g sólo
integrable: en las oblicuas se usa g por la indicatriz de [inicio, fin). -/
def LeyTramoIntegral : Prop :=
  ∀ (m : ℕ) (F g : ℝ → ℝ) (Fk : Fin (m+1) → ℝ) (ω : ℝ), Continuous F →
    IntervalIntegrable g MeasureTheory.volume 0 1 →
    (∀ k : Fin (m+1), ∀ y ∈ Set.Icc (extremo m k.val) (extremo m (k.val+1)), |F y - Fk k| ≤ ω) →
    |∑ k, Fk k * (∫ y in extremo m k.val..extremo m (k.val+1), g y) - ∫ y in (0:ℝ)..1, F y * g y| ≤
      ω * ∫ y in (0:ℝ)..1, |g y|

/-- R7′. Lo mismo con las (m+1)⁴ cajas del cubo unidad. -/
def LeyCajaIntegral : Prop :=
  ∀ (m : ℕ) (F g : (Fin 4 → ℝ) → ℝ) (Fu : Caja (m+1) → ℝ) (ω : ℝ), Continuous F →
    MeasureTheory.IntegrableOn g (Set.Icc (0 : Fin 4 → ℝ) 1) →
    (∀ u, ∀ y ∈ Set.Icc (cajaInf m u) (cajaSup m u), |F y - Fu u| ≤ ω) →
    |∑ u, Fu u * (∫ y in Set.Icc (cajaInf m u) (cajaSup m u), g y) -
        ∫ y in Set.Icc (0 : Fin 4 → ℝ) 1, F y * g y| ≤
      ω * ∫ y in Set.Icc (0 : Fin 4 → ℝ) 1, |g y|

/-- R8. Residuo de las semillas en una fila o columna viva, con su propia discrepancia. -/
def LeyResiduoEjes : Prop :=
  LeyPerfilUno → ∀ b : ℝ, 0 < b → b < 1 → ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
    ∀ (m n t : ℕ) (π : OrdenFila n) (z : Posicion n), 0 < n → t ≤ parada b n →
      ParcialLegal π t z → ∀ j ∈ vivas π t z, j < 2*n →
        |∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S),
            semillaPeso n (vivas π t z) (fraccion n t) S - 1| ≤
          K₁ * activaTC (Dfis m n) π t z j + K₂ * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ))

/-- R9. Residuo de las semillas en una oblicua viva, vacante incluida. -/
def LeyResiduoOblicuas : Prop :=
  LeyPerfilUno → ∀ b : ℝ, 0 < b → b < 1 → ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
    ∀ (m n t : ℕ) (π : OrdenFila n) (z : Posicion n), 0 < n → t ≤ parada b n →
      ParcialLegal π t z → ∀ j ∈ vivas π t z, 2*n ≤ j →
        |∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S),
            semillaPeso n (vivas π t z) (fraccion n t) S - 1| ≤
          K₁ * activaTC (Dfis m n) π t z j + K₂ * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ))

/-- R10. Residuo uniforme de las semillas, medido con el desvío total. -/
def LeyResiduoReferencia : Prop :=
  LeyPerfilUno → ∀ b : ℝ, 0 < b → b < 1 → ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
    ∀ (m n t : ℕ) (π : OrdenFila n) (z : Posicion n), 0 < n → t ≤ parada b n →
      ParcialLegal π t z → ∀ j ∈ vivas π t z,
        |∑ S ∈ (atomos n (vivas π t z)).filter (fun S => j ∈ S),
            semillaPeso n (vivas π t z) (fraccion n t) S - 1| ≤
          K₁ * totalTC (Dfis m n) π t z + K₂ * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ))

/-! ## Parte G. Brecha rectangular y brecha completa -/

/-- G1. Brecha de Doeblin: entradas ≥ a/m y sumas ≤ 1 + ε dan la segunda singular ≤ 1 − (a − ε). -/
def LeyDoeblin : Prop :=
  ∀ {m : ℕ} {V : Fin m → Fin m → ℝ} {a ε : ℝ}, 0 < m → 0 ≤ a →
    (∀ i j, a / (m:ℝ) ≤ V i j) → (∀ i, ∑ j, V i j ≤ 1 + ε) → (∀ j, ∑ i, V i j ≤ 1 + ε) →
    a ≤ 1 + ε → ReinasMascara.segunda V (a - ε)

/-- G2. Sumas del núcleo de comparación, con la discrepancia marginal. -/
def LeySumasNucleo : Prop :=
  LeyPerfilUno → ∀ b : ℝ, 0 < b → b < 1 → ∃ K₁ K₂ : ℝ, 0 ≤ K₁ ∧ 0 ≤ K₂ ∧
    ∀ (m n t : ℕ) (π : OrdenFila n) (z : Posicion n) (R G : Fin (n-t) → Fin n),
      0 < n → t ≤ parada b n → ParcialLegal π t z → numerados π t z R G →
      (∀ i, |∑ j, nucleoRef n t R G i j - 1| ≤
          K₁ * marginal (Dfis m n) π t z + K₂ * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ))) ∧
      (∀ j, |∑ i, nucleoRef n t R G i j - 1| ≤
          K₁ * marginal (Dfis m n) π t z + K₂ * (1 / ((m:ℝ) + 1) + 1 / (n:ℝ)))

/-- G3. Desarrollo exacto de la traza cuarta de P − V en los dieciséis patrones. -/
def LeyDieciseis : Prop :=
  ∀ {m : ℕ} (P V : Fin m → Fin m → ℝ),
    cuatroTraza (fun i j => P i j - V i j) =
      ∑ T : Patron, ReinasDiscrepancia.signo T * valorPatron P V T

/-- G4. Las cuaternas no ordinarias (filas, columnas u oblicuas repetidas) pesan O(1/m). -/
def LeyDegenerados : Prop :=
  ∀ {n m : ℕ} (R G : Fin m → Fin n) (W : Esquina → Fin m → Fin m → ℝ) (τ : ℝ), 0 < m → 0 ≤ τ →
    Function.Injective R → Function.Injective G → (∀ p i j, |W p i j| ≤ τ / (m:ℝ)) →
    |∑ x ∈ (univ : Finset (Cuadro m)).filter
        (fun x => ¬ ordinario ((R ∘ x.1, G ∘ x.2) : Cuadro n)),
      ∏ p : Esquina, W p (x.1 p.1) (x.2 p.2)| ≤ 8 * τ^4 / (m:ℝ)

/-- G5. Valor de cada patrón frente al centro común: parcela de rectángulos más malla, 1/n y el
desvío ε de las masas respecto de las semillas. -/
def LeyValorPatron : Prop :=
  LeyPerfilUno → ∀ b : ℝ, 0 < b → b < 1 → ∃ w K : ℝ, 0 ≤ w ∧ 0 ≤ K ∧
    ∀ (m n t : ℕ) (π : OrdenFila n) (z : Posicion n) (R G : Fin (n-t) → Fin n)
      (q : ReinasTrayecto.Peso) (ε : ℝ),
      0 < n → t ≤ parada b n → ParcialLegal π t z → numerados π t z R G → 0 ≤ ε → ε ≤ 1 →
      CercaSemilla n (vivas π t z) (fraccion n t) q ε → ∀ T : Patron,
        |valorPatron (axialReal (vivas π t z) q R G) (nucleoRef n t R G) T - centroPatrones| ≤
          w * parcela (Dfis m n) π t z T + K * (ε + 1 / ((m:ℝ) + 1) + 1 / (n:ℝ))

/-- G6. Brecha rectangular ([tc, Lema 4.6]): `PorPatrones` con γ₀ fijado por el perfil, para todo
peso cercano a las semillas. -/
def LeyBrechaRectangular : Prop :=
  LeyPerfilUno → ∃ γ₀ : ℝ, 0 < γ₀ ∧ γ₀ ≤ 1 ∧ ∀ b : ℝ, 0 < b → b < 1 →
    ∃ ρ₀ ε₀ : ℝ, 0 < ρ₀ ∧ 0 < ε₀ ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
        totalTC (Dfis m n) π t z < 2*ρ₀ → ∀ q : ReinasTrayecto.Peso,
        CercaSemilla n (vivas π t z) (fraccion n t) q ε₀ → ∀ R G, numerados π t z R G →
          PorPatrones (Dfis m n) π t z (axialReal (vivas π t z) q R G) γ₀

/-- G7. `PorPatrones` da la segunda singular (las tres líneas de `reconstruyeTC`). -/
def LeySegundaPatrones : Prop :=
  ∀ {n t : ℕ} {D : DatosTC n} {π : OrdenFila n} {z : Posicion n}
    {P : Fin (n-t) → Fin (n-t) → ℝ} {γ : ℝ}, PorPatrones D π t z P γ → ReinasMascara.segunda P γ

/-- G8. Brecha axial con sumas de filas y columnas aproximadas (variante de `gapAxial`). -/
def LeyGapAxialAprox : Prop :=
  ∀ {m : ℕ} {p : Fin m → Fin m → ℝ} {γ ε : ℝ}, 0 < m → 0 < γ → γ ≤ 1 → 0 ≤ ε →
    (∀ i j, 0 ≤ p i j) → (∀ i, |∑ j, p i j - 1| ≤ ε) → (∀ j, |∑ i, p i j - 1| ≤ ε) →
    ReinasMascara.segunda p γ → ∀ x y : Fin m → ℝ, (∑ i, x i) = (∑ j, y j) →
      (γ - 4*ε) * ((∑ i, (x i)^2) + ∑ j, (y j)^2) ≤ ∑ i, ∑ j, p i j * (x i + y j)^2

/-- G9. `gapCompleto` con márgenes ≤ 1 + ε en lugar del equilibrio exacto. -/
def LeyGapCompletoAprox : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ} {g : Fin r → ℝ}
    {O : Finset (Fin r)} {c γ ε : ℝ}, 0 < c → 0 < γ → 0 ≤ ε → (∀ i, 0 ≤ q i) →
    (∀ i, (a i).card ≤ 4) → (∀ j, ReinasMascara.margen a univ q j ≤ 1 + ε) →
    (∀ v, c * (∑ j, (parte O v j)^2) ≤ ReinasMascara.energia a univ q v) →
    (∀ v, ReinasMascara.calibre univ g v →
      γ * (∑ j, (parte Oᶜ v j)^2) ≤ ReinasMascara.energia a univ q (parte Oᶜ v)) →
    ReinasMascara.brecha a univ univ q g (γ * c / (2*c + 8*(1 + ε) + γ))

/-- G10. Brecha completa de la máscara sin equilibrio exacto (traducción de `padreReal` y `puente`). -/
def LeyBrechaMascara : Prop :=
  ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {p : Ind n (vivas π t z) → ℝ} {c γ ε : ℝ},
    t < n → ParcialLegal π t z → 0 < c → 0 < γ → γ ≤ 1 → 0 ≤ ε → 4*ε < γ → (∀ a, 0 ≤ p a) →
    (∀ j, |ReinasMascara.margen (inc n (vivas π t z)) univ p j - 1| ≤ ε) →
    (∀ j ∈ vivas π t z, 2*n ≤ j → c ≤ pesoAtomos n (vivas π t z) p {j}) →
    (∀ R G, numerados π t z R G →
      ReinasMascara.segunda (axialReal (vivas π t z) (pesoAtomos n (vivas π t z) p) R G) γ) →
    ReinasMascara.brecha (inc n (vivas π t z)) univ univ p (polar n (vivas π t z))
      ((γ - 4*ε) * c / (2*c + 8*(1 + ε) + (γ - 4*ε)))

/-! ## Parte N. Coercividad, inversa local, raíz de Bethe y contracción -/

/-- N0. Coercividad de `corregida` desde la brecha: la prueba de `proyectada` sin la estructura
`Banda` (sólo usa `nula` y la brecha), con `rayleigh`. -/
def LeyCoercivaBrecha : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {q : Fin s → ℝ} {g : Fin r → ℝ} {γ : ℝ}, 0 < γ →
    (∀ i, ReinasMascara.lectura a g i = 0) → (∑ j, g j ^ 2) ≠ 0 →
    ReinasMascara.brecha a univ univ q g γ →
    ∀ v : Fin r → ℝ, min γ 1 * (∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i * corregida a q g i j * v j

/-- N1. Inversa local en norma de filas (`eq:inverse-local`): W simétrica y coerciva, diagonal en
[1/2, 2] y entradas fuera de la diagonal ≤ τ con sumas ≤ β. -/
def LeyInversaLocal : Prop :=
  ∀ {r : ℕ} {W : Matrix (Fin r) (Fin r) ℝ} {κ τ β : ℝ}, 0 < κ → 0 ≤ τ → 0 ≤ β →
    (∀ i j, W i j = W j i) →
    (∀ v : Fin r → ℝ, κ * (∑ i, (v i)^2) ≤ ∑ i, ∑ j, v i * W i j * v j) →
    (∀ i, 1/2 ≤ W i i ∧ W i i ≤ 2) → (∀ i j, i ≠ j → |W i j| ≤ τ) →
    (∀ i, ∑ j ∈ univ.erase i, |W i j| ≤ β) →
    ∃ Y : Matrix (Fin r) (Fin r) ℝ, Y * W = 1 ∧ W * Y = 1 ∧
      ReinasGanancia.Filas Y (2 + 4*β + 4*β * Real.sqrt ((r:ℝ) * τ * β) / κ)

/-- N2. Raíz pequeña de t(1−t)³ = y: existencia, unicidad, y ≤ t ≤ 2y y desarrollo de segundo orden
de s ↦ raizBethe (y eˢ) con derivada t(1−t)/(1−4t) (lem:compare). -/
def LeyRaizBethe : Prop :=
  (∀ y, 0 ≤ y → y ≤ 27/256 →
      0 ≤ raizBethe y ∧ raizBethe y ≤ 1/4 ∧ raizBethe y * (1 - raizBethe y)^3 = y) ∧
  (∀ y t, 0 ≤ t → t ≤ 1/4 → t * (1 - t)^3 = y → raizBethe y = t) ∧
  (∀ y, 0 ≤ y → y ≤ 1/16 → y ≤ raizBethe y ∧ raizBethe y ≤ 2 * y) ∧
  ∀ y s s', 0 < y → y ≤ 1/64 → |s| ≤ 1 → |s'| ≤ 1 →
    |raizBethe (y * Real.exp s) - raizBethe (y * Real.exp s') -
        raizBethe y * (1 - raizBethe y) / (1 - 4 * raizBethe y) * (s - s')| ≤
      32 * raizBethe y * |s - s'| * (|s| + |s'|)

/-- N3. Las funciones de enlace de una máscara cumplen la hipótesis de segundo orden de N4 con su
respuesta lineal. -/
def LeyEnlaceMascara : Prop :=
  ∀ {n : ℕ} {L : Finset ℕ} {y : Ind n L → ℝ}, (∀ a, 0 < y a) → (∀ a, y a ≤ 1) →
    (∀ a, (inc n L a).card = 4 → y a ≤ 1/64) → ∀ (a : Ind n L) (σ σ' : ℝ), |σ| ≤ 1 → |σ'| ≤ 1 →
      |enlace n L y a σ - enlace n L y a σ' -
          respuestaMasa n L (fun b => enlace n L y b 0) a * (σ - σ')| ≤
        32 * respuestaMasa n L (fun b => enlace n L y b 0) a * |σ - σ'| * (|σ| + |σ'|)

/-- N4. Contracción de Newton en norma del máximo para los márgenes con funciones de enlace
(contracción de `ins_equilibrio`). W = `corregida a d g` es la jacobiana con la dirección nula
repuesta; Y es su inversa con filas ≤ K. -/
def LeyContraccionMascara : Prop :=
  ∀ {r s : ℕ} {a : Fin s → Finset (Fin r)} {ψ : Fin s → ℝ → ℝ} {d : Fin s → ℝ} {g : Fin r → ℝ}
    {Y : Matrix (Fin r) (Fin r) ℝ} {K Λ δ : ℝ},
    (∀ i, (a i).card ≤ 4) → (∀ i, ReinasMascara.lectura a g i = 0) → (∑ j, g j) = 0 →
    (∑ j, g j ^ 2) ≠ 0 → (∀ i, 0 ≤ d i) →
    (∀ j, ∑ i ∈ univ.filter (fun i => j ∈ a i), d i ≤ 2) → 0 < K → 0 ≤ Λ → 0 ≤ δ →
    (∀ i σ σ', |σ| ≤ 1 → |σ'| ≤ 1 →
      |ψ i σ - ψ i σ' - d i * (σ - σ')| ≤ Λ * d i * |σ - σ'| * (|σ| + |σ'|)) →
    Y * Matrix.of (corregida a d g) = 1 → ReinasGanancia.Filas Y K →
    (∀ j, |∑ i ∈ univ.filter (fun i => j ∈ a i), ψ i 0 - 1| ≤ δ) →
    256 * K^2 * Λ * δ ≤ 1 → 8 * K * δ ≤ 1 →
    ∃ v : Fin r → ℝ, ReinasMascara.calibre univ g v ∧ (∀ j, |v j| ≤ 2 * K * δ) ∧
      equilibrioEn a univ (fun i => ψ i (ReinasMascara.lectura a v i)) univ

/-! ## Parte E. Ensamblajes -/

/-- E1. Reconstrucción cuantitativa ([tc, Prop. 4.9 y Cor. 4.12] con la contracción): en el doble
radio existe un punto de Bethe a distancia logarítmica ≤ A(Δ + 1/(m+1) + 1/n) de las semillas, con
difusión M y vacancia ι del perfil y A del corte. -/
def LeyReconstruccionCuantitativa : Prop :=
  ∃ M ι : ℝ, 0 < M ∧ 0 < ι ∧ ∀ b : ℝ, 0 < b → b < 1 → ∃ A ρ₀ : ℝ, 0 ≤ A ∧ 0 < ρ₀ ∧
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ), t ≤ parada b n → ∀ z, ParcialLegal π t z →
        totalTC (Dfis m n) π t z < 2*ρ₀ →
        ∃ q, EsPunto n (vivas π t z) 1 q ∧
          (∀ a, |Real.log (q a / semillaRef n (vivas π t z) (fraccion n t) a)| ≤
            A * (totalTC (Dfis m n) π t z + 1 / ((m:ℝ) + 1) + 1 / (n:ℝ))) ∧
          (∀ a, (inc n (vivas π t z) a).card = 4 → q a ≤ M / ((n - t : ℕ) : ℝ)) ∧
          (∀ a, (inc n (vivas π t z) a).card = 1 → ι ≤ q a)

/-- E1′. E1 desde las piezas R, G y N (ensamblaje; la única pieza P es N4). -/
def LeyCuantitativaDesdePiezas : Prop :=
  LeyPerfilUno → LeyCotasPerfil → LeyVacEscala → LeySemillaProducto → LeyResiduoReferencia →
    LeyBrechaRectangular → LeySegundaPatrones → LeyBrechaMascara → LeyCoercivaBrecha →
    LeyInversaLocal → LeyRaizBethe → LeyEnlaceMascara → LeyContraccionMascara →
    LeyReconstruccionCuantitativa

/-- E2. El punto de Bethe elegido es el construido (unicidad U1). -/
def LeyElegidoConstruido : Prop :=
  ∀ {n : ℕ} {L : Finset ℕ} {q : Ind n L → ℝ}, EsPunto n L 1 q → masaBethe n L = pesoAtomos n L q

/-- E3. B3 desde la reconstrucción cuantitativa y la brecha rectangular. -/
def LeyReconstruccionDesdeCuantitativa : Prop :=
  LeyPerfilUno → LeyReconstruccionCuantitativa → LeyBrechaRectangular → LeyReconstruccionFisica

/-- E4. P4 desde la reconstrucción cuantitativa: la semilla de la vacante {j} es u/U(x). -/
def LeyVacanciasDesdeCuantitativa : Prop :=
  LeyPerfilUno → LeyReconstruccionCuantitativa → LeyVacanciasEstables

end
end ReinasFila.Fisico
