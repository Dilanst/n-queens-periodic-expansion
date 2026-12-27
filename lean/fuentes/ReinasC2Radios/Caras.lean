import ReinasC2Radios.Cubo
import ReinasC2Radios.Traslado

namespace ReinasC2Radios.Caras
open ReinasC2Radios.Cubo
open ReinasUnion
open ReinasSaldo ReinasContraccion ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Activacion Ramas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000

variable {lam : ℝ} {n t d p J s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {η ρ V B C K α : ℝ}


open ReinasEmpareja.Local (Sitio Cotas)


set_option maxRecDepth 3900

/-- Identidades de derivación y desarrollo en el origen para cada máscara suficientemente grande.
La misma serie sirve para todos los cortes y todas las caras. -/
def Origen : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → ∀ hσ : σ < 1, ∀ ζ χ δ : ℝ, 0 < ζ → 0 < χ → 0 < δ →
    ∀ᶠ s : ℕ in atTop,
    ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
    ∀ he : ReinasNexos.Escala.Equilibrio A C σ M u v,
    ∀ hp : ReinasFisica.Enlace.Fisica A M C σ ζ χ δ,
    Traslado.Taylor (ReinasC2Campo.Elegida.rama he hσ hp) (Traslado.radio ζ)

/-- Dos identidades escalares sobre el campo elegido. La estimación de los
coeficientes y el paso a todas las caras se deducen sin hipótesis de precio. -/
def Identidades : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → ∀ hσ : σ < 1, ∀ ζ χ δ : ℝ, 0 < ζ → 0 < χ → 0 < δ →
    ∀ᶠ s : ℕ in atTop,
    ∀ {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ},
    ∀ he : ReinasNexos.Escala.Equilibrio A C σ M u v,
    ∀ hp : ReinasFisica.Enlace.Fisica A M C σ ζ χ δ,
    Traslado.Cambio (ReinasC2Campo.Elegida.rama he hσ hp)

theorem deIdentidades (h : Identidades) : Origen := by
  intro C σ hC hσ ζ χ δ hζ hχ hδ
  filter_upwards [h C σ hC hσ ζ χ δ hζ hχ hδ,eventually_gt_atTop 0] with s ht hs
  intro A M u v he hp
  exact Traslado.deCambio hs hζ (ht he hp)

theorem analitica (h : Origen) : Cubo.Analitica := by
  intro C σ hC hσ ζ χ δ hζ hχ hδ
  obtain ⟨hk,hk',ha,ha'⟩ := Traslado.constantes hζ hχ
  let L := 32 * Traslado.radio ζ * Arbol.escala (4+1)^2
  have hr := zero_lt_one.trans_le (Traslado.radioPos ζ)
  have hL : 0 < L := by unfold L Arbol.escala; positivity
  have hC' := zero_lt_one.trans_le hC
  refine ⟨_,_,1/(L*C),hk,hk',ha,ha',by positivity,?_⟩
  intro α _hα hα
  have hu : L*(α*C) ≤ 1 := by
    rw [show L*(α*C) = α*(L*C) by ring]
    exact (le_div_iff₀ (by positivity : 0 < L*C)).mp hα
  filter_upwards [h C σ hC hσ ζ χ δ hζ hχ hδ,eventually_gt_atTop 0] with s ht hs
  intro A M u v he hp d
  exact Traslado.conjunta hs hζ hχ hu (ht he hp)

/-- La función en las filas se contrasta sólo en subconjuntos pequeños.
La cota de carga del logaritmo del menor no forma parte de estos datos. -/
def Datos (C σ : ℝ) (a : ReinasFibras.Hoja.Escala lam) (d J p : ℕ) (η ρ : ℝ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let c := ReinasEmpareja.Llegada.origen u v M
    ∃ (F : Finset (Fin (n-t)) → ℂ → ℂ) (B : ℝ),
    V = c + (F univ 1).re ∧ ρ^2 ≤ 4/3 ∧ 0 ≤ B ∧
    2*((n-t:ℕ):ℝ)+2 + 24*B ≤ caja (comun a J)*(n:ℝ)^2 ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ B) ∧
    GermenComun F ∧
    (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = ReinasEmpareja.Campo.masa A D Y ∧ T L = c + (F Y 1).re ∧
      Ramas a d n J p U w T L Y.card)

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Datos C σ a d J p η R π (parada b n) z (P J m b ρ π (parada b n) z)


theorem construye (h : Cubo.Analitica) (hc : Pendiente) : ReinasRamas.Llegada.Construccion := by
  intro _M _hM
  obtain ⟨C,σ,e₀,hC,hσ,he₀,hbase⟩ := ReinasNexos.Escala.fisica
  obtain ⟨t,pt,he⟩ := activada h hC hσ
  obtain ⟨K,_hK,N,hN⟩ := ReinasEmpareja.Local.fisica C hC hσ
  obtain ⟨a₀,pa,hsmall⟩ := hc C σ hC hσ
  refine ⟨min e₀ (min t a₀),lt_min he₀ (lt_min pt pa),?_⟩
  intro α hα ha b hb hb'
  obtain ⟨h1,h2⟩ := le_min_iff.mp ha
  obtain ⟨r₀,hr₀,hb0⟩ := hbase α hα h1 b hb hb'
  obtain ⟨p,l,η,R,hl,hη,hη',hr,hr',hh⟩ := hsmall α hα (le_min_iff.mp h2).2 b hb hb'
  refine ⟨p,l,η,R,hl,hη,hη',hr,hr',?_⟩
  intro J hJ
  obtain ⟨r,pr,hρ⟩ := hh J hJ
  refine ⟨min r r₀,lt_min pr hr₀,?_⟩
  intro ρ hρ' hρ'' hcut
  obtain ⟨m₀,hm⟩ := hρ ρ hρ' (le_min_iff.mp hρ'').1 hcut
  obtain ⟨m₁,hbase'⟩ := hb0 ρ hρ' (le_min_iff.mp hρ'').2
  refine ⟨max m₀ m₁,?_⟩
  intro m hum
  obtain ⟨a,d,hac,hd,hn⟩ := hm m ((le_max_left _ _).trans hum)
  refine ⟨a,d,hac,hd,?_⟩
  have hinf := ReinasTransferencias.Llegada.tamano hb hb'
  filter_upwards [hn,hbase' m ((le_max_right _ _).trans hum),hinf.eventually (eventually_ge_atTop N),
    hinf.eventually (he α hα (le_min_iff.mp h2).1)] with n hn' heq hs hg
  intro hpos π z hz hdev hco _hbaja
  obtain ⟨R',G,hRG,hsym,_,_,hf⟩ := hN (show parada b n ≤ n from Nat.sub_le _ _) hs hz hα.le hco
  obtain ⟨M,u,v,hM⟩ := heq hpos π z hz hdev hco R' G hRG
  obtain ⟨F,B,hv,hrr,hB,hbox,hdiff,hf',hgerm,hY⟩ := hn' hpos π z hz hdev hco R' G hRG M u v hM
  let A := Precios.mascara π (parada b n) z R' G
  let D := Precios.original R' G
  have hcharge : Arbol.Carga D A M (α*C) := Arbol.cargaGrado hM.1
    (fun _ hi => Precios.dosTramos hco hRG.1 hRG.2.1 Precios.disponibleMascara hi)
  have hact := hg hM D hsym hcharge
  obtain ⟨hcl,hi,hj,hsc,hprod⟩ := hM
  obtain ⟨P',hP⟩ := hf M hcl hi hj
  let Z := activaMenor M (Oblicuas.legal D)
  let c := ReinasEmpareja.Llegada.origen u v M
  refine ⟨Sitio (n-parada b n),A,Prod.fst,Z,F,c,_,B,
    ReinasEmpareja.Llegada.extremo hz hRG hsc hP.positiva hprod,hv,hrr,hB,hbox,hact,hdiff,hf',hgerm,?_⟩
  intro Y hy
  obtain ⟨U,w,T,L,hh₁,hh₂,hR⟩ := hY Y hy
  refine ⟨U,w,T,L,hh₁.trans ((ReinasEmpareja.Campo.normaliza D hsc hP.positiva hprod Y).trans ?_),hh₂,hR⟩
  unfold porFilas
  refine congrArg (fun W : Finset (Fin (n-parada b n) × Fin (n-parada b n)) => Real.exp c * Z W) ?_
  ext i
  simp only [mem_filter,A]

theorem llegada (h : Origen) (hc : Pendiente) : ReinasTasas.LlegaTres 2 :=
  ReinasRamas.Llegada.transferencia (construye (analitica h) hc)

end
end ReinasC2Radios.Caras
