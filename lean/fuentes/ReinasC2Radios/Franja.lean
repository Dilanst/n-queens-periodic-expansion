import ReinasC2Radios.Cubo

namespace ReinasC2Radios.Franja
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
variable {s : ℕ} {A : Finset (Sitio s)} {D : Sitio s → Sitio s → Prop}
  {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {C σ ζ χ δ α : ℝ}

/-- Sólo entran subconjuntos cubiertos de tamaño a lo sumo d, con signo.
El conjunto vacío se conserva para la normalización del permanente. -/
def saldo (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (M : Fin s → Fin s → ℝ) (d : ℕ) : ℝ :=
  ∑ U ∈ A.powerset.filter (fun U => U.card ≤ d ∧ ReinasNexos.Aisladas.cubierta D U),
    diferenciaActiva (ReinasRealiza.Sitios.fisica M D) U

theorem signo (h : Symmetric D) (d : ℕ) :
    saldo A D M d = extremo A (ReinasRealiza.Sitios.fisica M D) d := by
  rw [saldo,ReinasRealiza.Puente.extremo,sum_filter]
  refine sum_congr rfl fun U _ => ?_
  by_cases hu : diferenciaActiva (ReinasRealiza.Sitios.fisica M D) U = 0
  · simp [hu]
  simp only [cubierta h hu, and_true]

/-- Error con signo después de acortar. No requiere ni la carta ni el corte de la trayectoria. -/
theorem cola (h : Symmetric D) (d : ℕ)
    (hp : precio A Prod.fst d (ReinasRealiza.Sitios.fisica M D) ≤ 2*(s:ℝ)+1) :
    2^(d+1) * |ReinasRealiza.Sitios.fisica M D A - saldo A D M d| ≤ 2*(s:ℝ)+1 := by
  let g := ReinasRealiza.Sitios.fisica M D
  rw [signo h,ReinasRealiza.Puente.extremo]
  change (2:ℝ)^(d+1) * |g A - ∑ U ∈ A.powerset, (if U.card ≤ d then diferenciaActiva g U else 0)| ≤ _
  rw [← invierteActiva g A,← sum_sub_distrib]
  refine ((mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity : (0:ℝ) ≤ 2^(d+1))).trans ?_).trans hp
  rw [mul_sum,ReinasUnion.Norma.precio]
  refine sum_le_sum fun U _ => ?_
  by_cases hU : U.card ≤ d
  · rw [if_pos hU,sub_self,abs_zero,mul_zero]
    exact mul_nonneg (Norma.pos _ _ _) (abs_nonneg _)
  rw [if_neg hU,sub_zero]
  exact mul_le_mul_of_nonneg_right
    ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show d+1 ≤ U.card by omega)).trans
      (ReinasRealiza.Sitios.domina Prod.fst d U)) (abs_nonneg _)

theorem orden {n J : ℕ} {θ : ℝ} (hn : 0 < n) (hs : s ≤ n) (h : Symmetric D)
    (hp : precio A Prod.fst (largo n J θ) (ReinasRealiza.Sitios.fisica M D) ≤ 2*(s:ℝ)+1) :
    |ReinasRealiza.Sitios.fisica M D A - saldo A D M (largo n J θ)| ≤
      (3/(2*(n:ℝ))) * pesoOrden n J θ := by
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₂ : (s:ℝ) ≤ n := by exact_mod_cast hs
  have h₃ : 0 < (n:ℝ) := by positivity
  have h₄ := cola h _ hp
  rw [pow_succ] at h₄
  refine le_of_mul_le_mul_left ?_ (by positivity : (0:ℝ)<(2:ℝ)^largo n J θ*2)
  calc
    _ ≤ 2*(s:ℝ)+1 := h₄
    _ ≤ 3*(n:ℝ) := by linarith
    _ = (3/(n:ℝ))*n^2 := by field_simp; ring
    _ ≤ (3/(n:ℝ))*(2^largo n J θ*pesoOrden n J θ) :=
      mul_le_mul_of_nonneg_left (reserva hn J θ) (by positivity)
    _ = _ := by ring

variable {n t J : ℕ} {π : OrdenFila n} {z : Posicion n} {θ B : ℝ}

/-- Una comparación local en lugar de la terminal de todas las filas.
No se exige precio de Möbius ni error en otra máscara. -/
def Lectura (C σ θ B : ℝ) (J : ℕ)
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let T := Precios.mascara π t z R G
    let d := largo n J θ
    let δ := V - ReinasEmpareja.Llegada.origen u v M - saldo T (Precios.original R G) M d
    |δ| ≤ B*pesoOrden n J θ


def Condicion : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ : ℝ, 0 < θ ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Lectura C σ θ B J π (parada b n) z (P J m b ρ π (parada b n) z)


theorem suficiente (h : Cubo.Analitica) (hl : Condicion) : ReinasRealiza.Puente.Condicion := by
  intro C σ hC hσ
  obtain ⟨a,pa,hy⟩ := hl C σ hC hσ
  obtain ⟨t,pt,hc⟩ := Cubo.cubo h hC hσ
  refine ⟨min a t,lt_min pa pt,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨θ,hθ,hJ⟩ := hy α hα (le_min_iff.mp hα').1 b hb hb'
  refine ⟨θ,hθ,?_⟩
  intro J hj
  obtain ⟨r,hr,hρ⟩ := hJ J hj
  refine ⟨r,hr,?_⟩
  intro ρ hρ₀ hρ₁ hρ₂
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₀ hρ₁ hρ₂
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨B,hB,hn⟩ := hm m hm'
  refine ⟨max B 3,hB.trans (le_max_left _ _),?_⟩
  filter_upwards [hn,(ReinasTransferencias.Llegada.tamano hb hb').eventually
    (hc α hα (le_min_iff.mp hα').2)] with n hn' hs
  intro hpos π z hz hdev hco R G hRG M u v he
  let T := Precios.mascara π (parada b n) z R G
  let D := Precios.original R G
  have hsym : Symmetric D := Precios.simetria _ _
  have hcharge : Arbol.Carga D T M (α*C) := Arbol.cargaGrado he.1
    (fun _ hi => Precios.dosTramos hco hRG.1 hRG.2.1 Precios.disponibleMascara hi)
  have hp := (hs he D hsym hcharge (largo n J θ)).2
  have hloc := hn' hpos π z hz hdev hco R G hRG M u v he
  dsimp only at hloc ⊢
  rw [signo hsym] at hloc
  refine ⟨hloc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) ?_),?_⟩
  · unfold ReinasInserta.pesoOrden
    positivity
  rw [normada]
  refine hp.trans ?_
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast hpos
  have h₂ : ((n-parada b n:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.sub_le n (parada b n)
  nlinarith only [h₁,h₂, mul_le_mul_of_nonneg_right (le_max_right B (3:ℝ))
    (sq_nonneg (n:ℝ)),mul_nonneg (sub_nonneg.mpr h₁) (Nat.cast_nonneg (α:=ℝ) n)]

theorem llega (h : Cubo.Analitica) (hl : Condicion) : LlegaTres 2 :=
  ReinasRetorno.Cierre.llegada
    (ReinasFisica.Hoja.reduce (ReinasRealiza.Puente.transferencia (suficiente h hl)))

end
end ReinasC2Radios.Franja
