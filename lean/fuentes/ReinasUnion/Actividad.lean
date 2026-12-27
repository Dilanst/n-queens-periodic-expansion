import ReinasUnion.Cociente
import ReinasUnion.Arbol
import ReinasUnion.Llegada
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Paso de las sumas de árboles de la máscara a la partición completa
del gas con incompatibilidades. Se admite inclinación por pieza. -/
namespace ReinasUnion.Inclina
open Filter Finset Topology ReinasInserta ReinasUnion.Norma
open scoped Classical
noncomputable section
variable {κ : Type} {s : ℕ} (A : Finset κ) (r : κ → Fin s) (d : ℕ) (f : Finset κ → ℝ)

theorem potencias (j : ℕ) : precio A r d (fun Y => f Y ^ j) ≤ precio A r d f ^ j := by
  induction j with
  | zero =>
    have h := Arbol.precioZeta r d (empty_subset A) 1
    simpa [precio,Arbol.zeta,ReinasRealiza.Sitios.vacio] using h.le
  | succ j ih =>
    simp only [pow_succ]
    exact (producto A r d (fun Y => f Y ^ j) f).trans
      (mul_le_mul_of_nonneg_right ih (pago _ _ _ _))

def suma (k : ℕ) (Y : Finset κ) : ℝ := ∑ j ∈ range k, f Y ^ j / j.factorial

theorem parcial (k : ℕ) : precio A r d (suma f k) ≤
    ∑ j ∈ range k, precio A r d f ^ j / j.factorial := by
  induction k with
  | zero => simp [precio,suma,diferenciaActiva]
  | succ j ih =>
    rw [sum_range_succ]
    have he : suma f (j+1) = fun Y => suma f j Y + (j.factorial:ℝ)⁻¹ * (f Y)^j := by
      funext Y
      rw [suma,sum_range_succ,suma,div_eq_inv_mul]
    rw [he]
    refine (triangular A r d (suma f j) (fun Y => (f Y)^j) _).trans (add_le_add ih ?_)
    rw [div_eq_inv_mul,abs_of_nonneg (by positivity : 0 ≤ (j.factorial:ℝ)⁻¹)]
    exact mul_le_mul_of_nonneg_left (potencias A r d f j) (by positivity)

theorem converge (x : ℝ) : Tendsto (fun k => ∑ j ∈ range k, x^j / j.factorial)
    atTop (𝓝 (Real.exp x)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ℝ x).tendsto_sum_nat

theorem exponencial :
    precio A r d (fun Y => Real.exp (f Y)) ≤ Real.exp (precio A r d f) := by
  have hd (I : Finset κ) :
      Tendsto (fun n => diferenciaActiva (suma f n) I) atTop
        (𝓝 (diferenciaActiva (fun Y => Real.exp (f Y)) I)) := by
    unfold diferenciaActiva
    exact tendsto_finset_sum _ fun Y _ => (converge (f Y)).const_mul _
  have ht : Tendsto (fun n => precio A r d (suma f n)) atTop
      (𝓝 (precio A r d (fun Y => Real.exp (f Y)))) := by
    unfold precio
    exact tendsto_finset_sum _ fun I _ => (hd I).abs.const_mul _
  exact le_of_tendsto_of_tendsto ht (converge _) (Eventually.of_forall (parcial A r d f))

end
end ReinasUnion.Inclina

namespace ReinasUnion.Actividad
open Finset ReinasEmpareja
open ReinasEmpareja.Bosque (piezas)
open ReinasEmpareja.Local (Sitio)
open ReinasUnion
open ReinasUnion.Arbol (peso escala)
open ReinasEstabilidad (OrdenFila Posicion)
open ReinasTrayecto (numerados Corto)
open ReinasNexos.Escala (Equilibrio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000

variable {s : ℕ} {D : Sitio s → Sitio s → Prop} {A : Finset (Sitio s)}
    {M : Fin s → Fin s → ℝ} {ε a : ℝ} {d : ℕ}
    {W : Finset (Sitio s) → Finset (Sitio s) → ℝ}

def choque (D : Sitio s → Sitio s → Prop) (U V : Finset (Sitio s)) :=
  ∃ i ∈ U, ∃ j ∈ V, Vecinos.incompatible D i j

theorem sim (hd : Symmetric D) : Symmetric (choque D) := by
  rintro U V ⟨i,hi,j,hj,h⟩
  exact ⟨j,hj,i,hi,Vecinos.simetria hd h⟩

def piezasZ (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (W : Finset (Sitio s) → Finset (Sitio s) → ℝ) :=
  Gas.Z (choque D) W (piezas D A)

def Admite (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (M : Fin s → Fin s → ℝ) (a : ℝ) (d : ℕ)
    (W : Finset (Sitio s) → Finset (Sitio s) → ℝ) :=
  ∀ U ∈ piezas D A, Norma.precio A Prod.fst d (W U) ≤ peso D M a d U

theorem natural (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s))
    (hm : ∀ i j, 0 ≤ M i j) (a : ℝ) (d : ℕ) :
    Admite D A M a d (Arbol.monomio D M a) := by
  intro U hu
  exact le_of_eq (Arbol.precio D a d hm (mem_powerset.mp (mem_filter.mp hu).1))

/-- Una inclinación por campo del cubo. Si se anula la actividad
por incompatibilidad axial, también se admite el valor cero. -/
theorem inclina (hm : ∀ i j, 0 ≤ M i j)
    (E : Finset (Sitio s) → Finset (Sitio s) → ℝ)
    (hE : ∀ U ∈ piezas D A, Norma.precio A Prod.fst d (E U) ≤ a*U.card)
    (hw : ∀ U ∈ piezas D A, (∀ Y ⊆ A, W U Y = 0) ∨
      ∀ Y ⊆ A, W U Y = Arbol.monomio D M 0 U Y * Real.exp (E U Y)) :
    Admite D A M a d W := by
  intro U hu
  have hp := mem_powerset.mp (mem_filter.mp hu).1
  have he : peso D M a d U = Real.exp (a*U.card) * peso D M 0 d U := by
    rw [mul_comm a,Real.exp_nat_mul]
    simp only [peso,Real.exp_zero,one_pow,mul_one]
    ring
  have hm₀ : Norma.precio A Prod.fst d (Arbol.monomio D M 0 U) = peso D M 0 d U :=
    Arbol.precio D 0 d hm hp
  rw [he,← hm₀,mul_comm]
  rcases hw U hu with hz|hz
  · rw [Norma.coincide A Prod.fst d (W U) (fun _ => 0) hz]
    have hp₀ := Norma.pago A Prod.fst d (Arbol.monomio D M 0 U)
    simp only [Norma.precio,ReinasInserta.diferenciaActiva,mul_zero,sum_const_zero,abs_zero]
    exact mul_nonneg hp₀ (Real.exp_pos _).le
  exact (Norma.coincide A Prod.fst d (W U) _ hz).trans_le
    ((Norma.producto A Prod.fst d (Arbol.monomio D M 0 U) (fun Y => Real.exp (E U Y))).trans
      (mul_le_mul_of_nonneg_left ((Inclina.exponencial A Prod.fst d (E U)).trans
        (Real.exp_le_exp.mpr (hE U hu))) (Norma.pago _ _ _ _)))

theorem sube (D : Sitio s → Sitio s → Prop) (M : Fin s → Fin s → ℝ)
    (a : ℝ) (d : ℕ) (U : Finset (Sitio s)) :
    peso D M (a+1) d U = Real.exp U.card * peso D M a d U := by
  rw [peso,peso,Real.exp_add,mul_pow,← Real.exp_nat_mul 1 U.card]
  rw [mul_one]
  ring

theorem sumaLocal (h : Arbol.Cotas D A M ε (a+1))
    (hb : 4*(escala (a+1))^2*(2+2*ε)*ε ≤ 1/2) (d : ℕ)
    {U : Finset (Sitio s)} (hu : U ⊆ A) :
    (∑ V ∈ piezas D A with choque D U V, peso D M (a+1) d V) ≤ (1/2)*U.card := by
  have ef : (piezas D A).filter (choque D U) =
      (piezas D A).filter fun V => ∃ j ∈ Vecinos.vecinos D A U, j ∈ V := by
    apply filter_congr
    intro V hV
    have hv := mem_powerset.mp (mem_filter.mp hV).1
    constructor
    · rintro ⟨i,hi,j,hj,hij⟩
      exact ⟨j,mem_filter.mpr ⟨hv hj,i,hi,hij⟩,hj⟩
    rintro ⟨j,hj,hv'⟩
    obtain ⟨_,i,hi,hij⟩ := mem_filter.mp hj
    exact ⟨i,hi,j,hv',hij⟩
  rw [ef]
  exact Arbol.costo h hb d hu

theorem reserva (ha : Admite D A M a d W) (h : Arbol.Cotas D A M ε (a+1))
    (hb : 4*(escala (a+1))^2*(2+2*ε)*ε ≤ 1/2) :
    Cociente.Reserva A Prod.fst d (choque D) W (piezas D A) (peso D M (a+1) d) := by
  have pos (V) (hv : V ∈ piezas D A) : 0 ≤ peso D M (a+1) d V := by
    rw [sube]
    exact mul_nonneg (Real.exp_pos _).le ((Norma.pago _ _ _ _).trans (ha V hv))
  intro U hu
  obtain ⟨ht,hlen,_⟩ := mem_filter.mp hu
  have hs := mem_powerset.mp ht
  refine ⟨pos U hu,?_,?_⟩
  · obtain ⟨i,hi⟩ := card_pos.mp (show 0 < U.card by omega)
    have hi' : ({i} : Finset (Sitio s)) ⊆ A := singleton_subset_iff.mpr (hs hi)
    have hm := sumaLocal h hb d hi'
    rw [card_singleton,Nat.cast_one,mul_one] at hm
    refine le_trans ?_ hm
    exact single_le_sum (fun V hv => pos V (mem_filter.mp hv).1)
      (mem_filter.mpr ⟨hu,i,mem_singleton_self i,i,hi,Or.inl rfl⟩)
  have he : (∑ V ∈ piezas D A with choque D U V, 2*peso D M (a+1) d V) ≤ (U.card:ℝ) := by
    rw [← mul_sum]
    linarith only [sumaLocal h hb d hs]
  rw [sube D M a d U]
  exact mul_le_mul (Real.exp_le_exp.mpr he) (ha U hu) (Norma.pago _ _ _ _) (Real.exp_pos _).le

theorem particion (hd : Symmetric D) (ha : Admite D A M a d W)
    (h : Arbol.Cotas D A M ε (a+1)) (_hε : 0 ≤ ε)
    (hb : 4*(escala (a+1))^2*(2+2*ε)*ε ≤ 1/2) :
    (∀ Y ⊆ A, 0 < piezasZ D A W Y) ∧
    Norma.precio A Prod.fst d (fun Y => Real.log (piezasZ D A W Y)) ≤
      8*(escala (a+1))^2*s*ε ∧ 8*(escala (a+1))^2*s*ε ≤ s := by
  have hz := Cociente.suprime (sim hd) (reserva ha h hb) _ (Subset.refl _)
  refine ⟨hz.1,hz.2.1.trans ?_,?_⟩
  · rw [← mul_sum]
    exact (mul_le_mul_of_nonneg_left (h d).2.2 (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
  have he : 8*(escala (a+1))^2*ε ≤ 1 := by
    have hl : 0 ≤ (escala (a+1))^2*ε^2 := by positivity
    linarith only [hb,hl]
  exact le_trans (le_of_eq (by ring : 8*(escala (a+1))^2*s*ε = 8*(escala (a+1))^2*ε*s))
    (mul_le_of_le_one_left (Nat.cast_nonneg _) he)

/-- Umbral antes de elegir la máscara y el grado de corte.
Las actividades pueden depender de ambos. -/
theorem uniforme (a C : ℝ) (hC : 1 ≤ C) :
    ∃ c : ℝ, 0 < c ∧ ∀ α : ℝ, 0 ≤ α → α ≤ c →
    ∀ {n t : ℕ} {π : OrdenFila n} {z : Posicion n}
      {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ}
      {u v : Fin (n-t) → ℝ} {σ : ℝ},
    Corto π t z α → numerados π t z R G →
    Equilibrio (Precios.mascara π t z R G) C σ M u v →
    ∀ d W, Admite (Precios.original R G) (Precios.mascara π t z R G) M a d W →
    let z₁ := piezasZ (Precios.original R G) (Precios.mascara π t z R G) W
    (∀ Y ⊆ Precios.mascara π t z R G, 0 < z₁ Y) ∧
    Norma.precio (Precios.mascara π t z R G) Prod.fst d (fun Y => Real.log (z₁ Y)) ≤
      ((n-t:ℕ):ℝ) := by
  obtain ⟨c,hc,hh⟩ := Arbol.umbralCosto (a+1) hC (β:=1/2) (by norm_num)
  refine ⟨c,hc,?_⟩
  intro α hα ha n t π z R G M u v σ hco hr he d W hw
  obtain ⟨h₁,h₂⟩ := hh α hα ha
  have hs : Symmetric (Precios.original R G) :=
    Precios.simetria (fun i => (R i).val) (fun j => (G j).val)
  obtain ⟨hz,hb,hl⟩ := particion hs hw (Arbol.fisica hα hco hr he h₁)
    (mul_nonneg hα (zero_le_one.trans hC)) h₂
  exact ⟨hz,hb.trans hl⟩

end
end ReinasUnion.Actividad

namespace ReinasUnion.Empalme
open ReinasSaldo ReinasContraccion ReinasFisica ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRealiza.Empalme (largo)
open ReinasRealiza.Puente (extremo)
open ReinasUnion.Actividad (Admite piezasZ)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4200000

/-- Las entradas físicas que faltan en el cambio de medida.
La función p corresponde a la parte escalar del desplazamiento,
y f al error relativo tras centrar los menores. -/
def Datos (C σ θ B a : ℝ) (J : ℕ) {n : ℕ}
    (π : OrdenFila n) (t : ℕ) (z : Posicion n) (V : ℝ) : Prop :=
  ∀ (R G : Fin (n-t) → Fin n), numerados π t z R G →
  ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
    ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v →
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let d := largo n J θ
    ∃ (W : Finset (Fin (n-t) × Fin (n-t)) → Finset (Fin (n-t) × Fin (n-t)) → ℝ) (p f : Finset (Fin (n-t) × Fin (n-t)) → ℝ),
      Admite D A M a d W ∧
      (∀ Y ⊆ A, activaMenor M (Oblicuas.legal D) Y =
        Real.exp (p Y) * piezasZ D A W Y * (1+f Y)) ∧
      Norma.precio A Prod.fst d p ≤ B*(n:ℝ) ∧
      Norma.precio A Prod.fst d f ≤ 1/2 ∧
      |V - ReinasEmpareja.Llegada.origen u v M -
        (p A + Real.log (piezasZ D A W A) + Real.log (1+extremo A f d))| ≤ B*pesoOrden n J θ

def Pendiente : Prop :=
  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ a α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ θ : ℝ, 0 < θ ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Datos C σ θ B a J π (parada b n) z (P J m b ρ π (parada b n) z)

theorem suficiente (h : Pendiente) : ReinasRealiza.Puente.Condicion := by
  intro C σ hC hσ
  obtain ⟨a,u,hu,hα⟩ := h C σ hC hσ
  obtain ⟨c,hc,hc'⟩ := Actividad.uniforme a C hC
  refine ⟨min u c,lt_min hu hc,?_⟩
  intro α ha ha' b hb hb'
  obtain ⟨hu',ha''⟩ := le_min_iff.mp ha'
  obtain ⟨θ,hθ,hJ⟩ := hα α ha hu' b hb hb'
  refine ⟨θ,hθ,?_⟩
  intro J hj
  obtain ⟨r,hr,hρ⟩ := hJ J hj
  refine ⟨r,hr,?_⟩
  intro ρ hρ₀ hρ₁ hρ₂
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₀ hρ₁ hρ₂
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨B,hB,hn⟩ := hm m hm'
  refine ⟨2*B+3,by positivity,?_⟩
  filter_upwards [hn] with n hn'
  intro hnpos π z hz hdev hco R G hRG M u' v he
  obtain ⟨W,p,f,hw,heq,hp,hf,hv⟩ := hn' hnpos π z hz hdev hco R G hRG M u' v he
  obtain ⟨hT,ht⟩ := hc' α ha.le ha'' hco hRG he _ W hw
  have ht' := ht.trans (Nat.cast_le.mpr (Nat.sub_le n (parada b n)))
  have hn₁ : (1:ℝ) ≤ n := by exact_mod_cast hnpos
  have hp' := hp.trans (mul_le_mul_of_nonneg_left (show (n:ℝ) ≤ (n:ℝ)^2 by nlinarith) hB)
  obtain ⟨_,hd,hl⟩ := ReinasUnion.Llegada.cierra hnpos hB hT ht' heq hp' hf hv
  refine ⟨hd,?_⟩
  rw [ReinasRealiza.Sitios.normada]
  exact hl

theorem transferencia (h : Pendiente) : ReinasFisica.Hoja.B6 :=
  ReinasRealiza.Puente.transferencia (suficiente h)

end
end ReinasUnion.Empalme
