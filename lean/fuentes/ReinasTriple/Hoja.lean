import ReinasTriple.Activas

/-! El pago de dos filas se fija antes de construir la parte grande.
La cota conserva el descuento firmado en todos los demás grados. -/
namespace ReinasTriple.Baja
open Finset Filter ReinasContraccion ReinasSaldo ReinasSaldo.Signo
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

variable {s : ℕ} (q f : Finset (Fin s) → ℝ)

def dos (f : Finset (Fin s) → ℝ) (Y : Finset (Fin s)) : ℝ :=
  if Y.card = 2 then f Y else 0

def alta (q : Finset (Fin s) → ℝ) := ∀ Y, Y.card ≤ 2 → q Y = 0

theorem chica (h : alta q) {Y : Finset (Fin s)} (hy : Y.card ≤ 2) :
    Filas.cuenta (q + dos f) Y = dos f Y := by
  unfold Filas.cuenta
  rw [sum_eq_single_of_mem Y (mem_powerset.mpr (Subset.rfl))]
  · simp [h Y hy]
  intro S hs ne
  have ht := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨mem_powerset.mp hs,ne⟩)
  simp [h S (by omega),dos,show S.card ≠ 2 by omega]

theorem uno (h : alta q) {Y : Finset (Fin s)} (hy : Y.card ≤ 1) :
    Filas.cuenta (q + dos f) Y = 0 := by
  rw [chica q f h (by omega)]
  exact if_neg (show Y.card ≠ 2 by omega)

theorem pareja (h : alta q) {i j : Fin s} (hij : i ≠ j) :
    Filas.cuenta (q + dos f) {i,j} = f {i,j} := by
  have ht : ({i,j} : Finset (Fin s)).card = 2 := by simp [hij]
  rw [chica q f h ht.le,dos,if_pos ht]

theorem presupuesto : cupo (q + f) ≤ cupo q + Filas.precio f := by
  have h₁ : Filas.precio (q + f) ≤ Filas.precio q + Filas.precio f := by
    unfold Filas.precio
    rw [← sum_add_distrib]
    exact sum_le_sum fun S _ => by
      rw [Pi.add_apply,← add_mul]
      exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
  have h₂ : coste (q + f) univ ≤ coste q univ + coste f univ := by
    unfold coste
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    simp only [nivel,Pi.add_apply,sum_add_distrib,← add_mul]
    exact mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)
  unfold cupo
  linarith only [h₁,h₂,domina f univ]

theorem precio {K : ℝ} (hs : 0 < s) (hf : ∀ Y, Y.card = 2 → |f Y| ≤ 4*K^2/s) :
    Filas.precio (dos f) ≤ 32*K^2*s := by
  have hu : (univ : Finset (Finset (Fin s))) = (univ : Finset (Fin s)).powerset := by
    ext; simp
  have hp : 0 < (s:ℝ) := by positivity
  have ht : ((s.choose 2 : ℕ) : ℝ) ≤ (s:ℝ)^2/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show s.choose 2 * 2 ≤ s^2 from by
      rw [Nat.choose_two_right,sq]
      exact (Nat.div_mul_le_self _ _).trans (Nat.mul_le_mul_left _ (Nat.sub_le _ _)))
  unfold Filas.precio
  rw [hu]
  have hw (Y : Finset (Fin s)) : |dos f Y| * 4^Y.card =
      if Y.card = 2 then |f Y| * 4^Y.card else 0 := by
    by_cases h : Y.card = 2 <;> simp [dos,h]
  simp_rw [hw]
  rw [← sum_filter,← powersetCard_eq_filter]
  refine (sum_le_card_nsmul _ _ (64*K^2/s) ?_).trans ?_
  · intro Y hy
    rw [(mem_powersetCard.mp hy).2]
    exact (mul_le_mul_of_nonneg_right (hf _ (mem_powersetCard.mp hy).2) (by norm_num :
      (0:ℝ) ≤ 4^2)).trans (le_of_eq (by ring))
  · rw [card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right ht (by positivity : (0:ℝ) ≤ 64*K^2/s)).trans ?_
    apply le_of_eq
    field_simp
    <;> ring

theorem reserva {K : ℝ} (hs : 0 < s) (hf : ∀ Y, Y.card = 2 → |f Y| ≤ 4*K^2/s) :
    cupo (q + dos f) ≤ cupo q + 32*K^2*s :=
  (presupuesto q (dos f)).trans (add_le_add le_rfl (precio f hs hf))

end
end ReinasTriple.Baja

namespace ReinasTriple.Hoja
open ReinasSaldo
open ReinasContraccion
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

def lectura (A : Finset (Fin s × Fin s)) (D : (Fin s × Fin s) → (Fin s × Fin s) → Prop)
    (M : Fin s → Fin s → ℝ) (Y : Finset (Fin s)) : ℝ :=
  (∑ i ∈ Y, ∑ j ∈ Y, if i = j then 0 else Real.log (Activas.saldo A D M i j)) / 2

theorem lee {s : ℕ} {A : Finset (Fin s × Fin s)} {M : Fin s → Fin s → ℝ}
    {u v : Fin s → ℝ} {C σ : ℝ} (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (R G : Fin s → Fin n) {i j : Fin s} (hij : i ≠ j) :
    lectura A (Precios.original R G) M {i,j} = Real.log (Activas.saldo A (Precios.original R G) M i j) := by
  simp [lectura,hij,Ne.symm hij]
  have hD : Symmetric (Precios.original R G) := Precios.simetria _ _
  rw [Activas.simetrica he hD j i]
  ring

theorem lineal {C σ : ℝ} (hC : 1 ≤ C) (hσ : σ < 1) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ s : ℕ in atTop, ∀ (A : Finset (Fin s × Fin s))
    (M : Fin s → Fin s → ℝ) (u v : Fin s → ℝ), ReinasNexos.Escala.Equilibrio A C σ M u v →
      ∀ {n : ℕ} (R G : Fin s → Fin n), Function.Injective G →
      ∀ q : Finset (Fin s) → ℝ,
      Signo.cupo (q + Baja.dos (lectura A (Precios.original R G) M)) ≤ Signo.cupo q + 32*K^2*s := by
  obtain ⟨K,hK,hk⟩ := Activas.logUniforme hC hσ
  refine ⟨K,hK,?_⟩
  filter_upwards [hk,eventually_gt_atTop 0] with s hs hpos
  intro A M u v he n R G hG q
  refine Baja.reserva q _ hpos ?_
  intro Y hy
  obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp hy
  rw [lee he R G hij]
  exact hs A M u v he R G hG i j hij

def Grandes (C σ ζ : ℝ) (a : ReinasFibras.Hoja.Escala lam) (d J p : ℕ) (η ρ : ℝ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let c := ReinasEmpareja.Llegada.origen u v M
    ∃ q₀ : Finset (Fin (n-t)) → ℝ,
    let q := q₀ + Baja.dos (lectura A D M)
    Baja.alta q₀ ∧
    V = c + Filas.cuenta q univ ∧ ρ^2 ≤ 4/3 ∧
    ζ*((n-t:ℕ):ℝ)/4+1 + 24*Signo.cupo q ≤ caja (comun a J)*(n:ℝ)^2 ∧
    (∀ Y : Finset (Fin (n-t)), 3 ≤ Y.card → (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
      ∃ (U : Atomos) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Campo.masa A D Y ∧ T L = c + Filas.cuenta q Y ∧
      Ramas a d n J p U w T L Y.card)

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∀ t W : ℝ, 0 < t → 0 < W → ∃ ζ α₀ : ℝ,
    0 < ζ ∧ ζ ≤ t ∧ 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      0 ≤ a.C ∧ 2 ≤ a.R^d ∧ C ≤ a.C ∧ σ ≤ a.ρ ∧ W+2 ≤ a.W ∧ a.c ≤ b ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Grandes C σ ζ a d J p η R π (parada b n) z (P J m b ρ π (parada b n) z)


theorem transferencia (h : Pendiente) : ReinasFisica.Hoja.B6 := by
  intro C σ K B hC hσ _ hB
  obtain ⟨t,B₁,d₁,ht,hB₁,hd₁,hf⟩ := Junta.gamma hC hσ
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
  obtain ⟨ζ,u,hζ,hζ',hu,ha⟩ := h C σ hC hσ _ B₁ (lt_min ht (by positivity : 0 < 1/(2*L))) hB₁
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
  obtain ⟨a,d,hc,hd,hCa,hσa,hW,hb₀,hn⟩ := hm m hm'
  refine ⟨a,d,hc,hd,?_⟩
  have he₁ := Activas.fisica a d C σ ζ B₁ d₁ hc hd hd₁ hW hCa hσa hσ
  have he₂ := Activas.pareja a d C σ ζ B₁ d₁ hc hd hd₁ hW hCa hσa hσ hC
  filter_upwards [hn, (ReinasTransferencias.Llegada.tamano hb hb').eventually
    (eventually_ge_atTop s₀), he₁,he₂] with n hn' hs hem hpar
  intro hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  obtain ⟨q₀,hq,hV,hρ₂,hcaja,hpe⟩ := hn' hnpos π z hz hdev hco R' G hRG M u₀ v₀ he
  let f := lectura (Precios.mascara π (parada b n) z R' G) (Precios.original R' G) M
  let q := q₀ + Baja.dos f
  have hp := (hs₀ _ hs _ _ _ _ ζ (hζ'.trans (min_le_left _ _)) he).1
  obtain ⟨ha,hf,hg⟩ := Signo.extendida q (Signo.uniforme q)
  refine ⟨hp,Signo.fase q, Signo.cupo q,?_,hρ₂,Signo.noNeg q,hcaja,ha,hf,hg,?_⟩
  · rw [Signo.uno]; exact hV
  intro Y hy
  rw [Signo.uno]
  have ht : a.c * (n:ℝ) ≤ ((n-parada b n:ℕ):ℝ) := by
    have hu : ⌈b*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr
      (mul_le_of_le_one_left (by positivity) hb'.le)
    change a.c * (n:ℝ) ≤ ((n-(n-⌈b*(n:ℝ)⌉₊):ℕ):ℝ)
    rw [Nat.sub_sub_self hu]
    exact (mul_le_mul_of_nonneg_right hb₀ (Nat.cast_nonneg n)).trans (Nat.le_ceil _)
  have hpay : 0 ≤ pesoOrden n J lam := Real.rpow_nonneg (Nat.cast_nonneg _) _
  by_cases h₁ : Y.card ≤ 1
  · refine hem (Precios.original R' G) Y (Filas.cuenta q Y) p J he (Nat.sub_le _ _) ht hp
      (Activas.simple h₁) ?_
    rw [show Filas.cuenta q Y = 0 from Baja.uno q₀ f hq h₁,abs_zero]
    exact hpay
  by_cases h₂ : Y.card = 2
  · obtain ⟨i,j,hij,rfl⟩ := Finset.card_eq_two.mp h₂
    refine hpar R' G i j (Filas.cuenta q {i,j}) p J he (Nat.sub_le _ _) ht hp hRG.2.1 hij ?_
    rw [show Filas.cuenta q {i,j} = Real.log _ from
      (Baja.pareja q₀ f hq hij).trans (lee he R' G hij),sub_self,abs_zero]
    exact hpay
  exact hpe Y (by omega) hy

end
end ReinasTriple.Hoja
