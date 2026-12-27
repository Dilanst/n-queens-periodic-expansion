import ReinasC2Conjunto.Pares
import ReinasC2Conjunto.MarcaFinal
import ReinasC2Conjunto.Listas
import ReinasC2Conjunto.LogAccion
import ReinasC2Conjunto.Malla

/-! Existencia y valor de segundo orden. Cada premisa física queda en el tipo. -/

namespace ReinasC2Conjunto.Pares
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma
open ReinasC2Radios.Firma (amplitud vertical ejes reparte)
open ReinasC2Comparacion.Respuestas
open ReinasCierreDos.Borde (bajoU bajoV)
open ReinasEnlace.General (selloN)
open ReinasFibras.Insercion (disponibles)
open Raiz
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 3600

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def Igualdad : Prop :=
    (∀ a < ordenInsercion J n, ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoU a g → lado Y (ordinaria Y) (redU Y a g) a g = 0) ∧
    (∀ a < ordenInsercion J n, ∀ g ≤ gradoAux (ordenInsercion J n) J,
       ¬ bajoV (a+1) g → lado Y (marcada Y) (redV Y a g) a g = 0)

theorem exacta : Igualdad Y ↔ ReinasC2Comparacion.Respuestas.Pendiente Y :=
  (porPares Y).symm

end
end ReinasC2Conjunto.Pares

namespace ReinasC2Conjunto.Entrada
open ReinasC2Soportes
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja ReinasTasas ReinasC2Gamma
open ReinasEmpareja.Local (Sitio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 3700
variable {n : ℕ} {C σ ζ χ δ : ℝ}

def prueba (C σ ζ χ δ B : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) : Prop :=
  ∃ R G : Fin (n-t) → Fin n, numerados π t z R G ∧
    ∃ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v ∧
      ∃ p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ,
        |Accion.correccion n (n-t) (vivas π t z) -
          Accion.costo n (vivas π t z) (Accion.campo R G u v) -
          (ReinasFisica.Gamma.campo p.H p.W 0).re -
          Listas.peso (Precios.mascara π t z R G) M (Precios.original R G)
            (Carta.valor p) (5*Nat.clog 2 n)| ≤ B/(n:ℝ)^3

def condicion : Prop :=
  ∃ C σ ζ χ δ : ℝ, 1 ≤ C ∧ σ < 1 ∧ 0 < ζ ∧ 0 < χ ∧ 0 < δ ∧
    ∀ K : ℝ, 0 < K → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
      ∀ b : ℝ, 0 < b → b < 1 → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
        0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m 2 n).desvio π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m 2 n).masas π (parada b n) z) (K*α) →
        prueba C σ ζ χ δ B π (parada b n) z

theorem valorListas {s : ℕ} {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
    (u v : Fin s → ℝ) (R G : Fin s → Fin n) (p : Carta.Datos A M ζ χ δ) (d : ℕ) :
    Log.valor u v (Precios.original R G) p d =
      Ancla.valor u v p + Listas.peso A M (Precios.original R G) (Carta.valor p) d := by
  have hs : Symmetric (Precios.original R G) := Precios.simetria (fun u => (R u).val) (fun u => (G u).val)
  unfold Log.valor
  exact congrArg (Ancla.valor u v p + ·)
    (Listas.equivalencia (M:=M) (A:=A) (f:=Carta.valor p) hs d)

theorem transferencia : LlegaTres 2 ↔ condicion := by
  rw [Log.llegada]
  constructor
  all_goals
    rintro ⟨C,σ,ζ,χ,δ,hC,hσ,hζ,hχ,hδ,h⟩
    refine ⟨C,σ,ζ,χ,δ,hC,hσ,hζ,hχ,hδ,?_⟩
    intro K hK
    obtain ⟨a,ha,h1⟩ := h K hK
    refine ⟨a,ha,?_⟩
    intro α hα ha' b hb hb'
    obtain ⟨r,hr,h2⟩ := h1 α hα ha' b hb hb'
    obtain ⟨r',hr',h3⟩ := Accion.punto hb hb'
    refine ⟨min r r',lt_min hr hr',?_⟩
    intro ρ hp hp' hs
    obtain ⟨m₀,hm₀⟩ := h2 ρ hp (le_min_iff.mp hp').1 hs
    obtain ⟨m₁,hm₁⟩ := h3 ρ hp (le_min_iff.mp hp').2
    refine ⟨max m₀ m₁,?_⟩
    intro m hm
    obtain ⟨B,hB,hm'⟩ := hm₀ m (le_trans (le_max_left _ _) hm)
    have hh := hm₁ m (le_trans (le_max_right _ _) hm)
    refine ⟨B,hB,?_⟩
    filter_upwards [hm',hh] with n hn hN'
    intro hpos π z hlegal hdev hco hba
    obtain ⟨R,G,hRG,M,u,v,he,p,hp'⟩ := hn hpos π z hlegal hdev hco hba
    have hpt := hN' hpos π z hlegal hdev
    refine ⟨R,G,hRG,M,u,v,he,p,?_⟩
    have eq := Accion.cancela hRG he hpt p m (5*Nat.clog 2 n) b ρ
    have hh' := valorListas u v R G p (5*Nat.clog 2 n)
    unfold Log.valor at hh'
    rw [add_left_cancel hh'] at eq
  · rw [eq] at hp'
    exact hp'
  · rw [eq]
    exact hp'

end
end ReinasC2Conjunto.Entrada

namespace ReinasC2Conjunto
open ReinasC2Radios
open ReinasC2Campo.Marca
open ReinasEnlace
open ReinasCoste (sumasFinitas)
open ReinasEmpareja ReinasNexos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio (filasC bordesComunes)
open ReinasRefina
open ReinasMetas.Puertos (PendientePositivo)
open ReinasFibras.Insercion ReinasFibras.Tubo ReinasUnica.Bloques ReinasMarca ReinasFirmada
open scoped Classical
open ReinasRamas
open Balance (motor pares)
open ReinasFirmada.Cierre ReinasMetas
open ReinasRetorno.Cierre (precio ordinario)
open ReinasFisica ReinasFisica.Cierre
noncomputable section
set_option maxHeartbeats 3600000
set_option Elab.async false
set_option maxRecDepth 1200
open ReinasCierreDos.Borde (bajoU bajoV)

def Inserciones : Prop :=
  ∀ {n t j J p : ℕ} {b B K A r : ℝ} {L : Finset ℕ},
    3 ≤ J → 0 < b → b < 1 → K = 6/b → 2 ≤ A → 1 ≤ B → 1 < n-t →
    76800*(2*(2*A))^2*B ≤ ((n-t:ℕ):ℝ) →
    PesosFila n (n-t) L B →
    ∀ Z : MotoresFila n (n-t) j J p b B K r L, TieneTubo Z A →
      Pares.Igualdad Z.padre ∧
      ∀ d, ∀ hd : d ∈ opciones n L j, Pares.Igualdad (Z.hija d hd)

theorem convierte : Inserciones → FilaCuarta 3 := by
  intro h
  apply ReinasC2Radios.fila
  apply ReinasC2Comparacion.filaIff.mp
  intro n t j J p b B K A r L hJ hb hb' hK hA hB hs hh hP Z hz
  obtain ⟨hy,hc⟩ := h hJ hb hb' hK hA hB hs hh hP Z hz
  exact ⟨Marca.grafo _, (Pares.exacta _).mp hy, fun i hi => (Pares.exacta _).mp (hc i hi)⟩

def primero := ReinasRefina.Cierre.principal + corrUno
def segundoCoef (r : ℝ) := (r - Malla.limiteLisa.choose/4) + Malla.correccion + corrDos

theorem conValor (hi : Inserciones) (hl : Entrada.condicion) (r : ℝ) :
    ConcluyeDos predictorFis primero (segundoCoef r) ↔
      Tendsto Malla.saldoCruces atTop (𝓝 r) :=
  Malla.valorCruces (convierte hi) (Entrada.transferencia.mpr hl) r

theorem existeIff (hi : Inserciones) (hl : Entrada.condicion) :
    ObjetivoFinal ↔ Malla.Refina Malla.saldoCruces :=
  Malla.objetivoCruces (convierte hi) (Entrada.transferencia.mpr hl)

theorem segundo (hi : Inserciones) (hl : Entrada.condicion)
    (hm : Malla.Refina Malla.saldoCruces) : ObjetivoFinal :=
  (existeIff hi hl).mpr hm

/-- Lectura absoluta de la malla. Conserva el signo y el cuarto de la traza regular. -/
def lecturaFisica (n : ℕ) : ℝ := segundoCoef (Malla.saldoCruces n)

theorem identifica (hi : Inserciones) (hl : Entrada.condicion) (y : ℝ) :
    ConcluyeDos predictorFis primero y ↔ Tendsto lecturaFisica atTop (𝓝 y) := by
  let x := y - corrDos - Malla.correccion + Malla.limiteLisa.choose / 4
  have eq : segundoCoef x = y := by unfold segundoCoef x; ring
  constructor
  · intro h
    have hx := (conValor hi hl x).mp (eq.symm ▸ h : ConcluyeDos predictorFis primero (segundoCoef x))
    have e : Tendsto lecturaFisica atTop (𝓝 (segundoCoef x)) :=
      ((hx.sub_const (Malla.limiteLisa.choose/4)).add_const Malla.correccion).add_const corrDos
    rw [eq] at e
    exact e
  · intro h
    have hx : Tendsto Malla.saldoCruces atTop (𝓝 x) := by
      have e := ((h.sub_const corrDos).sub_const Malla.correccion).add_const (Malla.limiteLisa.choose/4)
      simpa only [lecturaFisica,segundoCoef,add_sub_cancel_right,sub_add_cancel] using e
    rw [← eq]
    exact (conValor hi hl x).mpr hx

/-- Se permite una subsucesión de mallas para el recinto, sólo una vez
demostrada la convergencia global. Una lista finita de tamaños no sirve. -/
def Banda (a b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n ≥ N, a - ε ≤ lecturaFisica n ∧ lecturaFisica n ≤ b + ε

theorem recinto (hi : Inserciones) (hl : Entrada.condicion)
    (hm : Malla.Refina Malla.saldoCruces) (a b : ℝ) :
    (∃ y, ConcluyeDos predictorFis primero y ∧ a ≤ y ∧ y ≤ b) ↔ Banda a b := by
  constructor
  · rintro ⟨y,hy,ha,hb⟩ ε hε N
    obtain ⟨k,hk⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp
      ((identifica hi hl y).mp hy) ε hε)
    refine ⟨max N k,le_max_left _ _,?_⟩
    have h := hk (max N k) (le_max_right _ _)
    rw [Real.dist_eq,abs_lt] at h
    constructor <;> linarith
  · intro h
    obtain ⟨x,hx⟩ := Malla.refinaIff.mp hm
    have hc := (conValor hi hl x).mpr hx
    refine ⟨_,hc,?_⟩
    have est (ε : ℝ) (he : 0 < ε) :
        a - 2*ε ≤ segundoCoef x ∧ segundoCoef x ≤ b + 2*ε := by
      obtain ⟨N,hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.mp
        ((identifica hi hl _).mp hc) ε he)
      obtain ⟨n,hn,ha,hb⟩ := h ε he N
      have hp := hN n hn
      rw [Real.dist_eq,abs_lt] at hp
      constructor <;> linarith
    constructor
    · by_contra! hh
      have := (est ((a - segundoCoef x)/4) (by linarith only [hh])).1
      linarith
    · by_contra! hh
      have := (est ((segundoCoef x - b)/4) (by linarith only [hh])).2
      linarith

end
end ReinasC2Conjunto
