import ReinasTransferencias.Fisicas
import ReinasTransferencias.Wick

namespace ReinasTransferencias.Llegada
open ReinasFisica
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

def pago {s : ℕ} (A : Finset (Fin s × Fin s)) (W : Finset (Fin s × Fin s) → ℂ)
    (Y : Finset (Fin s)) :=
  (∑ U ∈ A.powerset, if U.image Prod.fst ⊆ Y then W U else 0).re

def Caras (C σ ζ : ℝ) (a : ReinasFibras.Hoja.Escala lam) (d J p : ℕ) (η ρ : ℝ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let c := ReinasEmpareja.Llegada.origen u v M
    ∃ W : Finset (Fin (n-t) × Fin (n-t)) → ℂ,
    V = c + pago A W univ ∧ ρ^2 ≤ 4/3 ∧
    ζ*((n-t:ℕ):ℝ)/4+1 + 24*Activa.precio A W ≤ caja (comun a J)*(n:ℝ)^2 ∧
    (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Campo.masa A D Y ∧ T L = c + pago A W Y ∧
      Ramas a d n J p U w T L Y.card)

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∀ t : ℝ, 0 < t → ∃ ζ α₀ : ℝ,
    0 < ζ ∧ ζ ≤ t ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Caras C σ ζ a d J p η R π (parada b n) z (P J m b ρ π (parada b n) z)

theorem tamano {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    Tendsto (fun n : ℕ => n - parada b n) atTop atTop := by
  refine tendsto_atTop.2 fun k => ?_
  obtain ⟨N,hN⟩ := exists_nat_gt ((k:ℝ)/b)
  filter_upwards [eventually_ge_atTop N] with n hn
  have hl := (div_lt_iff₀ hb).mp (hN.trans_le (Nat.cast_le.mpr hn))
  have hu : ⌈b*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr (mul_le_of_le_one_left (by positivity) hb'.le)
  change k ≤ n - (n - ⌈b*(n:ℝ)⌉₊)
  rw [Nat.sub_sub_self hu]
  exact (Nat.cast_le (α := ℝ)).mp
    (hl.le.trans (by rw [mul_comm];exact Nat.le_ceil _))

theorem transferencia (h4 : Wick.Algebraica) (h : Pendiente) : ReinasFisica.Hoja.B6 := by
  intro C σ K B hC hσ _ hB
  obtain ⟨t,B₁,d₁,ht,hB₁,hd₁,hf⟩ := Union.transferencia hC hσ
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hf
  obtain ⟨L,hL,hL₁,hr₁,hL₄,hr₄⟩ : ∃ L : ℝ, B ≤ L ∧ d₁ ≤ L ∧ ReinasTerna.Borrado.radio d₁ ≤ L ∧
      4 ≤ L ∧ ReinasTerna.Borrado.radio 4 ≤ L :=
    ⟨B + d₁ + |ReinasTerna.Borrado.radio d₁| + 4 + |ReinasTerna.Borrado.radio 4|, by
      have hD := abs_nonneg (ReinasTerna.Borrado.radio d₁)
      have hQ := abs_nonneg (ReinasTerna.Borrado.radio 4)
      have hu := le_abs_self (ReinasTerna.Borrado.radio d₁)
      have hv := le_abs_self (ReinasTerna.Borrado.radio 4)
      refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith only [hB,hd₁,hD,hQ,hu,hv]⟩
  have hpos := hB.trans_le hL
  obtain ⟨ζ,u,hζ,hζ',hu,ha⟩ := h C σ hC hσ _ (lt_min ht (by positivity : 0 < 1/(2*L)))
  have hz₁ : 2*L*ζ ≤ 1 := (le_div_iff₀' (by positivity : 0 < 2*L)).mp
    (hζ'.trans (min_le_right _ _))
  refine ⟨L,ζ,B₁,d₁,u,hL,hζ,hB₁.le,hd₁,hL₁,hr₁,hL₄,hr₄,hz₁,hu,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨p,lam,η,R,hla,hη,hη',hR,hR',hi⟩ := ha α hα hα' b hb hb'
  refine ⟨p,lam,η,R,hla,hη,hη',hR,hR',?_⟩
  intro J hJ
  obtain ⟨r,hr,hj⟩ := hi J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ' hcut
  obtain ⟨m₀,hm⟩ := hj ρ hρ hρ' hcut
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨a,d,hc,hd,hn⟩ := hm m hm'
  refine ⟨a,d,hc,hd,?_⟩
  filter_upwards [hn, (tamano hb hb').eventually (eventually_ge_atTop s₀)] with n hn' hs
  intro hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  obtain ⟨W,hV,hρ₂,hcaja,hpe⟩ := hn' hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  have hp := (hs₀ _ hs _ _ _ _ ζ (hζ'.trans (min_le_left _ _)) he (Wick.transferencia.mpr h4)).1
  let A := Precios.mascara π (parada b n) z R' G
  refine ⟨hp,Activa.F A Prod.fst W,Activa.precio A W,?_,hρ₂,?_,hcaja,
    Activa.regular _ _ _,Activa.disco _ _ _,Activa.comun _ _ _,?_⟩
  · rw [Activa.origen]
    exact hV
  · unfold Activa.precio
    exact sum_nonneg fun _ _ => by positivity
  intro Y hy
  rw [Activa.origen]
  exact hpe Y hy

end
end ReinasTransferencias.Llegada

