import ReinasEmpareja.Llegada

namespace ReinasEmpareja.Umbral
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
set_option maxHeartbeats 2800000

variable {lam : ℝ} {n t d p J s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {η ρ V B C K α : ℝ}


/-- Hipótesis que quedan en cada máscara. La masa se lee directamente
en las permutaciones y el logaritmo sólo se pide para los soportes cortos. -/
def Datos (C σ ζ : ℝ) (a : Escala lam) (d J p : ℕ) (η ρ : ℝ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∃ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ)
    (F : Finset (Fin (n-t)) → ℂ → ℂ) (B : ℝ),
    Clase M C σ ∧ (∀ i, ∑ j, M i j = 1) ∧ (∀ j, ∑ i, M i j = 1) ∧
    (∀ i j, (if (i,j) ∈ Precios.mascara π t z R G then (1:ℝ) else 0) =
      u i * v j * M i j) ∧
    (0 < (∏ i, u i) * ∏ j, v j) ∧
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let Z := activaMenor M (Oblicuas.legal D)
    let c := ReinasEmpareja.Llegada.origen u v M
    (∀ T ⊆ A, 0 < Larga.prefijo ζ (n-t) Z T) ∧
    normaSitios A (fun T => Real.log (Larga.prefijo ζ (n-t) Z T)) ≤ ζ*((n-t:ℕ):ℝ)/4 ∧
    V = c + (F univ 1).re ∧ ρ^2 ≤ 4/3 ∧ 0 ≤ B ∧
    ζ*((n-t:ℕ):ℝ)/4+1 + 24*B ≤ caja (comun a J)*(n:ℝ)^2 ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ B) ∧
    GermenComun F ∧
    (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Campo.masa A D Y ∧ T L = c + (F Y 1).re ∧
      Ramas a d n J p U w T L Y.card)

/-- Elección de parámetros en el orden del artículo. La brecha y el
corte en las prescripciones se fijan antes de acotar la carga diagonal. -/
def B6 : Prop :=
  ∀ M : ℝ, 0 < M → ∃ C σ ζ α₀ : ℝ, 1 ≤ C ∧ σ < 1 ∧ 0 < ζ ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m J n).masas π (parada b n) z) (M*α) →
        Datos C σ ζ a d J p η R π (parada b n) z (P J m b ρ π (parada b n) z)

theorem construye (h : B6) : ReinasRamas.Llegada.Construccion := by
  intro M hM
  obtain ⟨C,σ,ζ,α₀,hC,hσ,hζ,h₀,ha⟩ := h M hM
  obtain ⟨K,hK,N,hN⟩ := Local.fisica C hC hσ
  obtain ⟨e,he,hE⟩ := Mascara.umbral K 1 hζ
  refine ⟨min e α₀,lt_min he h₀,?_⟩
  intro α hα hu b hb hb'
  obtain ⟨p,l,η,R,hl,hη,hη',hR,hR',h₁⟩ := ha α hα (le_min_iff.mp hu).2 b hb hb'
  refine ⟨p,l,η,R,hl,hη,hη',hR,hR',?_⟩
  intro J hJ
  obtain ⟨r,hr,h₂⟩ := h₁ J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ' hcut
  obtain ⟨m₀,h₃⟩ := h₂ ρ hρ hρ' hcut
  refine ⟨m₀,?_⟩
  intro m hm
  obtain ⟨a,d,hc,hd,hn⟩ := h₃ m hm
  refine ⟨a,d,hc,hd,?_⟩
  let L : ℕ := max N ⌈2/ζ⌉₊
  filter_upwards [hn,eventually_ge_atTop L,eventually_ge_atTop ⌈(L:ℝ)/b⌉₊] with n hn' hL ht
  intro hnpos π z hz hdev hco hbaja
  have hle : L ≤ n-parada b n := by
    have hbig := (Nat.le_ceil ((L:ℝ)/b)).trans (Nat.cast_le.mpr ht)
    have hx : (L:ℝ) ≤ b*n := by rw [mul_comm];exact (div_le_iff₀ hb).mp hbig
    have hy : L ≤ ⌈b*(n:ℝ)⌉₊ := Nat.cast_le.mp (hx.trans (Nat.le_ceil _))
    unfold parada
    omega
  have hsize : 2 ≤ ζ*((n-parada b n:ℕ):ℝ) := by
    have hx := (Nat.le_ceil (2/ζ)).trans (Nat.cast_le.mpr ((le_max_right N _).trans hle))
    rw [mul_comm];exact (div_le_iff₀ hζ).mp hx
  obtain ⟨R',G,heq,_,_,_,hf⟩ := hN (show parada b n ≤ n from Nat.sub_le _ _)
    ((le_max_left _ _).trans hle) hz hα.le hco
  obtain ⟨D,u,v,F,B,hd',hi,hj,hsc,hp,hz',hlog,hv,hrr,hB,hbox,hf',ht',hg,hY⟩ :=
    hn' hnpos π z hz hdev hco hbaja R' G heq
  obtain ⟨P',hP⟩ := hf D hd' hi hj
  exact ReinasEmpareja.Llegada.transfiere a d J p hz heq hsc hp hP hα.le hd'.tam hK.le
    (hE α hα.le (le_min_iff.mp hu).1).2 hζ hsize F hz' hlog hv hrr hB hbox hf' ht' hg hY

theorem entrega (h : B6) : LlegaTres 2 :=
  ReinasRamas.Llegada.transferencia (construye h)

end
end ReinasEmpareja.Umbral
