import ReinasExtraccion.Fondo
import ReinasExtraccion.Diagonal
import ReinasExtraccion.CotaJets
import ReinasExtraccion.Logaritmo
import ReinasExtraccion.Aristas
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

variable {U : Atomos} {L : Finset ℕ} {w : Finset ℕ → ℂ → ℂ}
    {P H : ℂ → ℂ} {s N n J : ℕ} {cuenta : Atomos → ℕ} {r D b K : ℝ}

/-- Ninguna hipótesis de extracción ni de logaritmo. Sólo se inspeccionan
    las hojas del fondo que pertenecen al corte. -/
def Planos (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ)
    (cuenta : Atomos → ℕ) (s N : ℕ) : Prop :=
  Plana U L w s 0 ∧ (∀ Y, cabe U L Y → cuenta Y ≤ Y.card) ∧
    ∀ Y, cabe U L Y → Y.card ≤ N → Plana U (libre L Y) w s (cuenta Y)

def palabraFisica (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ)
    (H : ℂ → ℂ) (cuenta : Atomos → ℕ) (r : ℝ) (a : ℕ) : Palabras :=
  cargaPal (palabrasLog (bruta U L w H cuenta r) a)

/-- hF en un fondo de torres plano con los pesos de las terminaciones.
    El mismo argumento vale para la máscara inicial y para cada hija. -/
theorem extraccionFisica (hl : AnalyticAt ℂ H 0)
    (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0) (hv : ∀ e ∈ U, e.Nonempty)
    (hn : particionMascara U w L 0 ≠ 0) (hpl : Planos U L w cuenta s N)
    (r : ℝ) (a : ℕ) (ha : a < N) :
    ((2*r)^(a+1)) • coefGermen (desfase (particionMascara U w L) H) a =
      valorTorres (palabraFisica U L w H cuenta r a) s := by
  have hZ := analiticaParticion U L hw
  let Z := particionMascara U w L
  have hc : AnalyticAt ℂ (fun z => Z z / Z 0) 0 := hZ.div analyticAt_const hn
  have hf : AnalyticAt ℂ (desfase Z H) 0 :=
    (hc.clog (by simp [div_self (show Z 0 ≠ 0 from hn)])).sub (hl.sub analyticAt_const)
  have hf0 : desfase Z H 0 = 0 := by simp [ReinasRecorte.desfase,div_self (show Z 0 ≠ 0 from hn)]
  have hb : Complementos U L w cuenta s N :=
    fun Y hy hN => cocientePlano hpl.1 (hpl.2.2 Y hy hN)
  exact hFDesdeCoeficientes hf hf0 (bruta U L w H cuenta r)
    (fun k _ hk => porNumeroDeEjes hl hw hv hn hpl.2.1 hb r k hk) a ha

/-- Lectura formal del catálogo antes de sustituir u=1/s. -/
def lecturaG (s : ℕ) (M : ℕ → Serie2) : Serie2 :=
  fun a g => (s:ℂ)^g * ∑' j, M j (a+1) g

theorem identificaG {B : Serie2} {M : ℕ → Serie2} {G : ℕ}
    (hs : 0 < s) (hd : Recurre B (lecturaG s M) N G) (a : ℕ) (ha : a < N)
    (g : ℕ) (hg : g ≤ G) :
    ((1/(s:ℝ))^g) • tablaIns (cargaPal (palabrasLog B a)) g =
      ∑' j, M j (a+1) g := by
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  rw [diagonalUnica hd a ha g hg,lecturaG,Complex.real_smul,Complex.ofReal_pow,
    Complex.ofReal_div,Complex.ofReal_natCast,Complex.ofReal_one,← mul_assoc,← mul_pow,one_div,
    inv_mul_cancel₀ hn,one_pow,one_mul]

/-- Entradas físicas en una máscara. El dato de cada red es local.
    Se conservan explícitamente las dos igualdades de identificación
    con el catálogo, por grado y por potencial, que aún hay que construir. -/
def DatosRed (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (r b K : ℝ) (J n : ℕ) : Prop :=
  let N := ordenInsercion J n
  ∃ (s : ℕ) (T : ReinasCoste.Tablero) (X : Campos T) (d : GradosRed X) (ciclos : Serie2)
    (H : ℂ → ℂ) (cuenta : Atomos → ℕ) (D : ℝ),
    T.s = (s:ℝ) ∧ b*(n:ℝ) ≤ (s:ℝ) ∧ 0 < s ∧ N ≤ s ∧ 0 ≤ D ∧ 32*r*D ≤ 1 ∧
    AnalyticAt ℂ H 0 ∧ Complex.exp (P 0) = particionMascara U w L 0 ∧
    Planos U L w cuenta s N ∧ (∀ i, 0 < i → i ≤ N → cargaLocal H U w i ≤ s*D^i) ∧
    ReinasCoste.Acotado K T ∧ Dominados X ∧ Registradas X d ∧
    (∀ a g, ciclos a g ≠ 0 → g ≤ a) ∧
    Recurre (bruta U L w H cuenta r)
      (lecturaG s (ReinasRecorte.marca (sinMarca X d ciclos) (conMarca X d)))
        N (gradoAux N J) ∧
    (∀ a < N, ((2*r)^(a+1)) • coefGermen (relativo P H) a =
      ∑ j ∈ range (J+1), marcaUna (sinMarcaUna X d ciclos) (conMarcaUna X d) j (a+1))

theorem abreRed (hk : 1 ≤ K) (hr : 0 ≤ r) (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0)
    (hv : ∀ e ∈ U, e.Nonempty) (h : DatosRed U L w P r b K J n) :
    Apertura (particionMascara U w L) P r b (baseDiagramas*K^18) J n := by
  obtain ⟨s,T,X,d,ciclos,H,cuenta,D,hesc,hb,hs,hN,hD,hc,hl,h0,hpl,hp,hT,hd,hdg,ht,hg,hP⟩ := h
  have hn : particionMascara U w L 0 ≠ 0 := by rw [← h0]; exact Complex.exp_ne_zero _
  have hpr := presupuestoFisico L cuenta hl hw hs hD hr hp
  exact aperturaDesdeRedes (C := K^18) (D := D) (L := H) (palabraFisica U L w H cuenta r)
    (sinMarca X d ciclos) (conMarca X d) hb hs hN hr (by positivity) hD hc hl h0
    (fun _ ha => longitudesDesdeLetras hpr ha)
    (fun j hj _ => by
      rw [← hesc]
      exact huFisica X d ciclos hk hT hd _ _ j hj)
    (soporteFisico X d ciclos hdg ht _)
    (extraccionFisica hl hw hv hn hpl r) (identificaG hs hg)
    (fun a ha => (hP a ha).trans (proyectaPotencial X d ciclos hdg ht (a+1) J).symm)

theorem entradaDeRed {A M C : ℝ} {j p : ℕ} {F : Finset ℕ → ℂ → ℂ}
    (hk : 1 ≤ K) (hr : 0 ≤ r) (ha : M * Real.exp C ≤ A)
    (hc : CaminoMascara U L j w F M C r p)
    (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0) (hv : ∀ e ∈ U, e.Nonempty)
    (h : DatosRed U L w (F L) r b K J n)
    (h' : ∀ e ∈ ramaFila U L j, DatosRed U (L \ e) w (F (L \ e)) r b K J n) :
    EntradaApertura n J p b (baseDiagramas*K^18) A U L j w F :=
  ⟨M,C,r,ha,hc,hw,abreRed hk hr hw hv h,fun e he => abreRed hk hr hw hv (h' e he)⟩


end
end ReinasExtraccion
