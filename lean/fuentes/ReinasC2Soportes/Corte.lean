import ReinasC2Soportes.Modelo
import ReinasC2Soportes.Paso

namespace ReinasC2Soportes.Corte
open ReinasRealiza.Empalme (largo reserva)
open ReinasRealiza.Puente (extremo)
open ReinasRealiza.Sitios (normada fisica cubierta)
open ReinasOperador (gradoAux)
open ReinasC2Campo.Potencial ReinasC2Campo.Elegida
open ReinasEmpareja.Local (Sitio)
open ReinasUnion.Norma (precio)
open ReinasC2Paso ReinasCierreDos ReinasC2Avance
open ReinasSaldo ReinasContraccion ReinasFisica ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasUnion.Actividad (Admite piezasZ)
open ReinasUnion
open scoped Classical
noncomputable section
set_option maxHeartbeats 5800000
set_option maxRecDepth 3700
variable {s d : ℕ} {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {C σ ζ χ δ α : ℝ}


open ReinasC2Gamma

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n}

/-- Comparación de una sola máscara, con una sola carta para el vacío y
para todas sus prescripciones cortas. -/
def lectura (C σ ζ χ δ B : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∃ R G : Fin (n-t) → Fin n, numerados π t z R G ∧
    ∃ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v ∧
      ∃ p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ,
        |V - Modelo.valor u v (Precios.original R G) p (5*Nat.clog 2 n)| ≤ B/(n:ℝ)^3

def condicion : Prop :=
  ∃ C σ ζ χ δ : ℝ, 1 ≤ C ∧ σ < 1 ∧ 0 < ζ ∧ 0 < χ ∧ 0 < δ ∧
    ∀ K : ℝ, 0 < K → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
      ∀ b : ℝ, 0 < b → b < 1 → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
        0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m 2 n).desvio π (parada b n) z < ρ →
        Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m 2 n).masas π (parada b n) z) (K*α) →
        lectura C σ ζ χ δ B π (parada b n) z (P 2 m b ρ π (parada b n) z)

theorem mascara (hC : 1 ≤ C) (hσ : σ < 1) (hz : 0 < ζ) (hx : 0 < χ)
    (hd : 0 < δ) :
    ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∀ᶠ n : ℕ in atTop,
    ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
    Corto π (parada b n) z α →
    ∀ R G : Fin (n-parada b n) → Fin n, numerados π (parada b n) z R G →
    ∀ {M : Fin (n-parada b n) → Fin (n-parada b n) → ℝ} {u v : Fin (n-parada b n) → ℝ},
    ReinasNexos.Escala.Equilibrio (Precios.mascara π (parada b n) z R G) C σ M u v →
    ∀ p : Carta.Datos (Precios.mascara π (parada b n) z R G) M ζ χ δ,
      0 < terminan (filasRuta π (parada b n)) z ∧
      |Real.log (terminan (filasRuta π (parada b n)) z) -
        Modelo.valor u v (Precios.original R G) p (5*Nat.clog 2 n)| ≤
        (2/(n:ℝ))*(1/(n:ℝ)^3) := by
  obtain ⟨t,ht,h⟩ := Modelo.efectivo hC hσ hz hx hd
  refine ⟨t,ht,?_⟩
  intro α ha ht' b hb hb'
  filter_upwards [h α ha ht' b hb hb'] with n hn
  intro π z hlegal hc R G hRG M u v he p
  let T := Precios.mascara π (parada b n) z R G
  let D := Precios.original R G
  have hcharge : Arbol.Carga D T M (α*C) := Arbol.cargaGrado he.1
    (fun _ hi => Precios.dosTramos hc hRG.1 hRG.2.1 Precios.disponibleMascara hi)
  obtain ⟨hp,hpos,herr⟩ := hn he D (Precios.simetria _ _) hcharge p
  rw [ReinasEmpareja.Llegada.extremo hlegal hRG he.2.2.2.1 hp he.2.2.2.2]
  refine ⟨mul_pos (Real.exp_pos _) hpos,?_⟩
  rw [Real.log_mul (Real.exp_pos _).ne' hpos.ne',Real.log_exp]
  rw [Paso.peso,Paso.largo] at herr
  exact herr

theorem suficiente (ht : condicion) : LlegaTres 2 := by
  obtain ⟨C,σ,ζ,χ,δ,hC,hσ,hz,hx,hd,h⟩ := ht
  obtain ⟨a,ha,ht⟩ := mascara hC hσ hz hx hd
  intro K hK
  obtain ⟨a₁,ha₁,hk⟩ := h K hK
  refine ⟨min a a₁,lt_min ha ha₁,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨r,hr,hρ⟩ := hk α hα (le_min_iff.mp hα').2 b hb hb'
  refine ⟨r,hr,?_⟩
  intro ρ hρ₀ hρ' hc
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₀ hρ' hc
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨B,hB,hn⟩ := hm m hm'
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hn.and (ht α hα (le_min_iff.mp hα').1 b hb hb'))
  refine ⟨B+2,by positivity,N,?_⟩
  intro n hn' hpos π z hz' hdev hco hba
  obtain ⟨h₁,h₂⟩ := hN n hn'
  obtain ⟨R,G,hRG,M,u,v,he,p,hg⟩ := h₁ hpos π z hz' hdev hco hba
  obtain ⟨hx',he'⟩ := h₂ π z hz' hco R G hRG he p
  exact Paso.ancho hpos hx' he' hg

/-- El sentido inverso impide que la elección de una carta introduzca
una condición de regularidad ajena al enunciado de llegada. -/
theorem necesario (hl : LlegaTres 2) : condicion := by
  obtain ⟨C,σ,a,hC,hσ,ha,hbase⟩ := ReinasNexos.Escala.fisica
  obtain ⟨ζ,χ,δ,_,_,hz,hx,hd,_,_,hcarta⟩ := Carta.uniforme hC hσ
  obtain ⟨a₁,ha₁,hmodelo⟩ := mascara hC hσ hz hx hd
  obtain ⟨_,_,N,hN⟩ := ReinasEmpareja.Local.fisica C hC hσ
  refine ⟨C,σ,ζ,χ,δ,hC,hσ,hz,hx,hd,?_⟩
  intro K hK
  obtain ⟨a₂,ha₂,hK'⟩ := hl K hK
  refine ⟨min a (min a₁ a₂),lt_min ha (lt_min ha₁ ha₂),?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨hl₁,hlr⟩ := le_min_iff.mp hα'
  obtain ⟨hl₂,hl₃⟩ := le_min_iff.mp hlr
  obtain ⟨r₁,hr₁,h₁⟩ := hbase α hα hl₁ b hb hb'
  obtain ⟨r₂,hr₂,h₂⟩ := hK' α hα hl₃ b hb hb'
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,?_⟩
  intro ρ hρ hρ' hc
  obtain ⟨m₁,hm₁⟩ := h₁ ρ hρ (le_min_iff.mp hρ').1
  obtain ⟨m₂,hm₂⟩ := h₂ ρ hρ (le_min_iff.mp hρ').2 hc
  refine ⟨max m₁ m₂,?_⟩
  intro m hm
  obtain ⟨B,hB,N',hN'⟩ := hm₂ m ((le_max_right _ _).trans hm)
  refine ⟨B+2,by positivity,?_⟩
  have hinf := ReinasTransferencias.Llegada.tamano hb hb'
  filter_upwards [hm₁ m ((le_max_left _ _).trans hm),hmodelo α hα hl₂ b hb hb',
    hinf.eventually hcarta,hinf.eventually (eventually_ge_atTop N),eventually_ge_atTop N']
    with n hesc hmod hca hn hn'
  intro hpos π z hlegal hdev hco hba
  obtain ⟨R,G,hRG,_⟩ := hN (show parada b n ≤ n from Nat.sub_le _ _) hn hlegal hα.le hco
  obtain ⟨M,u,v,he⟩ := hesc hpos π z hlegal hdev hco R G hRG
  obtain ⟨p⟩ := (hca he).1
  refine ⟨R,G,hRG,M,u,v,he,p,?_⟩
  obtain ⟨hx',he'⟩ := hmod π z hlegal hco R G hRG he p
  exact Paso.regreso hpos hx' he' (hN' n hn' hpos π z hlegal hdev hco hba)

theorem equivalente : LlegaTres 2 ↔ condicion :=
  ⟨necesario,suficiente⟩

end
end ReinasC2Soportes.Corte
