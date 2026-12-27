import ReinasComponentes.Puntual
import ReinasComponentes.Nombres
import ReinasComponentes.Potencial
import ReinasComponentes.Llegada
import ReinasComponentes.Trazas
import ReinasComponentes.Dimensiones

/-! Transferencia por componentes. Las dos igualdades locales son premisas
físicas. La distribución de nombres y las equivalencias no las presuponen. -/

namespace ReinasComponentes
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {N G a g s J n : ℕ} {K r : ℝ} {A B : Dos} {Y Z : Serie2}
  {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}

open ReinasOperador

/-- Toda la contribución de grado a de un soporte marcado por j filas.
    El exponente recibe el resto de los nombres, incluidos cero nombres. -/
def momentoNombres (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (r : ℝ) (a j : ℕ) :=
  ∑ Y ∈ U.powerset, if cabe U L Y then
    ((cuentaFila R Y).choose j:ℂ) *
      (((2*r)^a) • (repartida P x Y a / (a.factorial:ℂ))) else 0

theorem momentosRepartidos (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) :
    transformada (bruta U L x P (cuentaFila R) r) = momentoNombres U L R x P r := by
  funext k j
  rw [enSoportes H hp hx,momentoNombres]
  refine sum_congr rfl fun T ht => ?_
  rw [recobraPieza hp (fun e he => hx e (mem_powerset.mp ht he))]

/-- Ambas contracciones se leen de la misma tabla de nombres. -/
def contraeNombres (E : Serie2) (marca : Bool) (a g : ℕ) :=
  ∑ j ∈ range (min (a+1) (if marca then 2*g else 2*g+1)),
    salto j (fun h => if marca then diferenciaW h g else brutoW h g) 0 * E a j

def PruebaNombres (M : Motor s K) (E : Serie2) (N G : ℕ) : Prop :=
  (∀ a < N, ∀ g ≤ G, LocalU M (contraeNombres E false) a g) ∧
  (∀ a ≤ N, ∀ g ≤ G, LocalV M (contraeNombres E false) (contraeNombres E true) a g)

theorem desdeNombres (M : Motor s K) (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (N G : ℕ) :
    ReinasUnica.Canon.cotejo M U L R C x r N G ↔
      PruebaNombres M (momentoNombres U L R x (accion U x) r) N G := by
  have hp : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hx
  rw [← momentosRepartidos H hp hx r]
  exact soloDos M H hx r N G

/-- Puerta de B5 y B6 con las dos sumas por soportes y los tres campos.
    No se postula CampoConexo ni la correspondencia completa. -/
theorem redPorNombres {b ρ D : ℝ} {w : Finset ℕ → ℂ → ℂ} {v : ℕ → ℂ → ℂ}
    (M : Motor s K) {y : SitiosZ M.T} {d : AristasZ} {c : ℂ → ℂ}
    (hs : 0 < s) (hb : b*(n:ℝ) ≤ (s:ℝ))
    (hn : ordenInsercion J n ≤ s) (H : FondoAxial U L R C s)
    (ho : OrigenPlano U L R C s x)
    (hv : ∀ i ∈ L, AnalyticAt ℂ (v i) 0) (hcal : Calibre U L w x v)
    (hd : Disco U L x s ρ D) (hc : 32*r*baseDisco ρ D ≤ 1)
    (h : PruebaNombres M (momentoNombres U L R x (accion U x) r)
      (ordenInsercion J n) (gradoAux (ordenInsercion J n) J))
    (hy : ∀ F i j, Ajuste r (ordenInsercion J n) (y F i j) (sitioZ M.etiquetas F i j))
    (ha : ∀ i j, Ajuste r (ordenInsercion J n) (d i j) (campoZ M.etiquetas i j))
    (ht : AlRadio r (ordenInsercion J n) c (olvidaG M.ciclos)) :
    Realiza U L w (fun z => potencialZ s J (accion U x) c y d z - sumaCampo L v z)
      r b K J n :=
  realizaPotencial M hs hb hn H ho hv hcal hd hc
    ((desdeNombres M H hd.analitica r _ _).mpr h) hy ha ht

open Filter Topology
theorem c2ConCasillas (he : ExteriorCampos) (hi : InteriorCampos)
    {a b c : ℝ}
    (h₁ : Tendsto (fun n : ℕ =>
      (n:ℝ)*(casillasFisicasV (corta nucleoV.J 1 n) - a)) atTop (𝓝 b))
    (h₂ : Tendsto (fun n : ℕ => cuboSegundoV (corta nucleoV.J 1 n)) atTop (𝓝 c)) :
    ReinasFila.Fisico.ObjetivoFinal :=
  c2MallaFisica he hi (afinDesdeCasillasFisicasV h₁ h₂)

/-- Límite conjunto. La segunda respuesta permanece dentro del límite,
    de modo que se conservan las posibles cancelaciones con la primera. -/
def primeraPerfil (n : ℕ) : ℝ :=
  tresMediasV (ReinasEnergia.peso limitePerfilMuestreadoV.choose)
    (cortaPerfilV limitePerfilMuestreadoV.choose
      (limitePerfilMuestreadoV.choose_spec.choose).J n)
def juntaPerfil (a : ℝ) (n : ℕ) : ℝ :=
  (n:ℝ) * (primeraPerfil n - a) + cuboSegundoV (corta nucleoV.J 1 n)

theorem restoMuestreado (a : ℝ) :
    Tendsto (fun n : ℕ => (mallaV nucleoV.J n - n*a) - juntaPerfil a n)
      atTop (𝓝 0) := by
  have h := limitePerfilMuestreadoV.choose_spec.choose_spec.2
  apply h.congr'
  filter_upwards with n
  unfold mallaPerfilV juntaPerfil primeraPerfil
  ring

theorem conjuntoIff (a b : ℝ) :
    Tendsto (fun n : ℕ => mallaV nucleoV.J n - n*a) atTop (𝓝 b) ↔
    Tendsto (juntaPerfil a) atTop (𝓝 b) := by
  constructor
  · intro h
    have t := h.sub (restoMuestreado a)
    rw [sub_zero] at t
    exact t.congr' (Eventually.of_forall (by intro n; ring))
  · intro h
    have t := (restoMuestreado a).add h
    rw [zero_add] at t
    exact t.congr' (Eventually.of_forall (by intro n; ring))

theorem c2PorLimiteConjunto (he : ExteriorCampos) (hi : InteriorCampos)
    {a b : ℝ} (hm : Tendsto (juntaPerfil a) atTop (𝓝 b)) :
    ReinasFila.Fisico.ObjetivoFinal :=
  c2MallaFisica he hi ⟨a,b,(conjuntoIff a b).mpr hm⟩
end
end ReinasComponentes
