import ReinasCorrespondencia.Radios
import ReinasCorrespondencia.Circulo
import ReinasCorrespondencia.Calibre
import ReinasCorrespondencia.Factor
import ReinasCorrespondencia.Planos
import ReinasCorrespondencia.Puertos
namespace ReinasCorrespondencia
open ReinasRecorte ReinasInserta ReinasExtraccion
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 4400000
open ReinasCoste ReinasOperador

/-- El tope y las dos etiquetas se adjuntan a los paquetes antes de sumar. -/
structure Motor (s : ℕ) (K : ℝ) where
  T : Tablero
  X : Campos T
  etiquetas : Etiquetas X
  ciclos : Serie2
  escala : T.s = (s:ℝ)
  tam : Acotado K T
  dom : Dominados X
  gradoC : ∀ a g, ciclos a g ≠ 0 → g ≤ a

variable {U : Atomos} {L A D : Finset ℕ} {w x : Finset ℕ → ℂ → ℂ}
    {s N J n : ℕ} {P : ℂ → ℂ} {v : ℕ → ℂ → ℂ} {r b K R B : ℝ}

/-- Construcción a partir de coeficientes de Taylor, sin pedir al usuario
    ni una tabla de grados ni una cota sobre productos de caminos.
    El grado residual de cada etiqueta es la primera coordenada del jet. -/
def desdeCampos {ι κ : Type} {S R₀ C₀ : Finset ReinasExtraccion.Linea}
    (T : Tablero) (he : T.s = (s:ℝ)) (hs : 1 ≤ T.s)
    (hn : (T.n:ℝ) ≤ K*T.s) (hl : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s)
    (hk : 1 ≤ K) (ha : Disjoint R₀ C₀) (hr₀ : (R₀.card:ℝ) ≤ T.s)
    (hc₀ : (C₀.card:ℝ) ≤ T.s)
    (hr : 0 < R) (hp : 0 ≤ r) (hh : (2*r)/R ≤ 1/2) (hb : 0 ≤ B)
    (hu : 2*(2*((2*r)/R)*B) ≤ 1/2) (hk' : 1+8*(2*((2*r)/R)*B) ≤ K)
    (I : Finset ι) (Y : ReinasExtraccion.Linea → ReinasExtraccion.Linea → ι → ℂ → ℂ)
    (h : Incidencias S I Y R B T.s)
    (O : Finset κ) (X : Finset Fam → Fin T.n → Fin T.n → κ → ℂ → ℂ)
    (hd : ∀ F i j, ∀ a ∈ O, DifferentiableOn ℂ (X F i j a) (Metric.closedBall 0 R))
    (hx : ∀ F i j, ∀ z : ℂ, ‖z‖ = R →
      ∑ a ∈ O, ‖X F i j a z - X F i j a 0‖ ≤ B/T.s)
    (N : ℕ) : Motor s K := by
  let H := hPaq (2*r) N I Y
  let δ : GradosH H := fun _ _ q => q.1
  let β := tramosTorres R₀ C₀ T.s
  let P := fun F i j => jetsPaq (2*r) N O (X F i j)
  have ht : 0 < T.s := zero_lt_one.trans_le hs
  have hρ : 0 ≤ 2*r := by positivity
  have hm := radioDesdeDisco ht ha hr₀ hc₀ hr hρ hh hb hu h N
  have hp' (F i j) : carga (P F i j) ≤ K/T.s := by
    refine (circuloPaq hr hρ hh (div_nonneg hb ht.le) (hd F i j) (hx F i j) N).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) ht.le
  exact ⟨techoTablero T K, camposCaminos T K P S (eTorres R₀ C₀ T.s) (pTorres R₀ C₀ T.s) H N,
    etiquetasFisicas T K P S (eTorres R₀ C₀ T.s) N β δ (fun _ _ _ q => q.1),
    ciclosTraza S β δ N, he, techoAcotado T hk hs hn hl,
    dominadosCaminos hm (costeETorres ht R₀ C₀) hp' hk' N, gradoCiclos S β δ N⟩

def ordenes (M : Motor s K) : GradosRed M.X := grados (fichasRed M.etiquetas)

def logRed (M : Motor s K) := lecturaG s
  (ReinasRecorte.marca (sinMarca M.X (ordenes M) M.ciclos) (conMarca M.X (ordenes M)))

def logCampo (M : Motor s K) (J a : ℕ) :=
  ∑ j ∈ range (J+1), marcaUna (sinMarcaUna M.X (ordenes M) M.ciclos)
    (conMarcaUna M.X (ordenes M)) j (a+1)

def logPlano (s : ℕ) : ℂ := (Real.log ((s.factorial:ℝ)/(s:ℝ)^s) : ℂ)

theorem normalizacion (hs : 0 < s) (h : Plana U L x s 0) :
    Complex.exp (logPlano s) = particionMascara U x L 0 := by
  have hp : 0 < (s:ℝ) := by positivity
  have hf : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s
  rw [logPlano,← Complex.ofReal_exp,Real.exp_log (by positivity),
    particionMascara,particionPlana h,ReinasOperador.valorFondo,Nat.sub_zero]
  congr 1
  field_simp
  ring

/-- Las dos identidades formales pendientes para una realización.
    El parámetro de los momentos es el grado de la variable colectiva. -/
structure Correspondencia (M : Motor s K) (U : Atomos) (A L : Finset ℕ)
    (x : Finset ℕ → ℂ → ℂ) (P : ℂ → ℂ) (r : ℝ) (J n : ℕ) : Prop where
  origen : P 0 = logPlano s
  derivada : ∃ T : ℕ → ℕ → ℝ, T 0 0 ≠ 0 ∧
    (∀ h k, ReinasOperador.marca T (h+1) k = T h k) ∧
    DerivadaCruda T (bruta U L x (accion U x) (cuentaFila A) r) (logRed M)
      (ordenInsercion J n) (gradoAux (ordenInsercion J n) J)
  potencial : ∀ a < ordenInsercion J n, ((2*r)^(a+1)) •
    coefGermen (relativo P (accion U x)) a = logCampo M J a

theorem datosConstruidos (M : Motor s K) (hs : 0 < s) (hb : b*(n:ℝ) ≤ (s:ℝ))
    (hn : ordenInsercion J n ≤ s) (h : FondoAxial U L A D s)
    (ho : OrigenPlano U L A D s x) (hv : ∀ e ∈ U, e.Nonempty)
    (hd : Disco U L x s R B) (hc : 32*r*baseDisco R B ≤ 1)
    (hm : Correspondencia M U A L x P r J n) : DatosRed U L x P r b K J n := by
  have hp := planos h ho (ordenInsercion J n)
  have ha : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hd.analitica
  have he : Complex.exp (P 0) = particionMascara U x L 0 := by
    rw [hm.origen,normalizacion hs hp.1]
  obtain ⟨T,h0,ht,hg⟩ := hm.derivada
  exact ⟨s,M.T,M.X,ordenes M,M.ciclos,accion U x,cuentaFila A,baseDisco R B,
    M.escala,hb,hs,hn,hd.positiva,hc,ha,he,hp,(fun i hi _ => hd.carga hv i hi),
    M.tam,M.dom,registradas M.X (fichasRed M.etiquetas),M.gradoC,
    retiraLibre h0 ht (ecuacionDeRed hg),hm.potencial⟩

/-- La física local puede equilibrarse en cada restricción de forma
    independiente. La transferencia conserva la familia original w. -/
def Realiza (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (r b K : ℝ) (J n : ℕ) : Prop :=
  ∃ (s : ℕ) (M : Motor s K) (A D : Finset ℕ) (v : ℕ → ℂ → ℂ)
    (x : Finset ℕ → ℂ → ℂ) (R B : ℝ),
    0 < s ∧ b*(n:ℝ) ≤ (s:ℝ) ∧ ordenInsercion J n ≤ s ∧ FondoAxial U L A D s ∧
    OrigenPlano U L A D s x ∧ (∀ j ∈ L, AnalyticAt ℂ (v j) 0) ∧ Calibre U L w x v ∧
    Disco U L x s R B ∧ 32*r*baseDisco R B ≤ 1 ∧
    Correspondencia M U A L x (fun z => P z + sumaCampo L v z) r J n

theorem aperturaRealizada (hk : 1 ≤ K) (hr : 0 ≤ r) (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0)
    (hv : ∀ e ∈ U, e.Nonempty) (h : Realiza U L w P r b K J n) :
    Apertura (particionMascara U w L) P r b (baseDiagramas*K^18) J n := by
  obtain ⟨s,M,A,D,v,x,R,B,hs,hb,hn,h,ho,ha,he,hd,hc,hm⟩ := h
  have ht : AnalyticAt ℂ (sumaCampo L v) 0 := Finset.analyticAt_sum (f:=v) L ha
  exact vuelveApertura (analiticaParticion U L hw) ht (particionCalibre he)
    (abreRed hk hr hd.analitica hv (datosConstruidos M hs hb hn h ho hv hd hc hm))

theorem entradaRealizada {tope W C : ℝ} {j p : ℕ} {F : Finset ℕ → ℂ → ℂ}
    (hk : 1 ≤ K) (hr : 0 ≤ r) (ha : W * Real.exp C ≤ tope)
    (hc : CaminoMascara U L j w F W C r p)
    (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0) (hv : ∀ e ∈ U, e.Nonempty)
    (h : Realiza U L w (F L) r b K J n)
    (h' : ∀ e ∈ ramaFila U L j, Realiza U (L \ e) w (F (L \ e)) r b K J n) :
    EntradaApertura n J p b (baseDiagramas*K^18) tope U L j w F :=
  ⟨W,C,r,ha,hc,hw,aperturaRealizada hk hr hw hv h,
    fun e he => aperturaRealizada hk hr hw hv (h' e he)⟩

end
end ReinasCorrespondencia
