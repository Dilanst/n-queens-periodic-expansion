import ReinasRecorte.Potencias
import ReinasL2.Secciones
import ReinasL2.Transferencia
import ReinasOperador.Pares
import ReinasOperador.HilbertIntegral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Normed

namespace ReinasRecorte
open Filter Topology ReinasInserta
open scoped RealInnerProductSpace
noncomputable section
set_option maxHeartbeats 2400000

/-- Majorante geométrico con una posición distinguida. -/
def cobroMalla (A B ρ : ℝ) (s : ℕ) := (A + B*s)*ρ^s

theorem cobroSumable {ρ : ℝ} (hρ : 0 ≤ ρ) (h₁ : ρ < 1) (A B : ℝ) :
    Summable (cobroMalla A B ρ) := by
  have h : ‖ρ‖ < 1 := by rwa [Real.norm_eq_abs, abs_of_nonneg hρ]
  have h₀ := (summable_geometric_of_norm_lt_one h).mul_left A
  have h₁' := (summable_pow_mul_geometric_of_norm_lt_one 1 h).mul_left B
  exact (h₀.add h₁').congr (by intro s; simp [cobroMalla,add_mul,mul_assoc])

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {T U : E →L[ℝ] E} {ρ a M C : ℝ}

theorem saltoEscalado {x y x' y' : E} {n : ℕ} (hn : 0 < n) (hC : 0 ≤ C)
    (ht : ‖T‖ ≤ ρ) (hu : ‖U‖ ≤ ρ) (he : ‖T-U‖ ≤ (C/n)*ρ)
    (hs : SimetricaD U) (h₀ : 0 ≤ a) (ha : a < ρ) (hM : 0 ≤ M)
    (hx : ‖x‖ ≤ M) (hy' : ‖y'‖ ≤ M)
    (hdx : ExtremoD T a M (C/n) (x'-x) y') (hdy : ExtremoD U a M (C/n) (y'-y) x)
    (s : ℕ) : |(n:ℝ)*(parD T x' y' s - parD U x y s)| ≤
      cobroMalla (2*precioD a M ρ*C) (M^2*C) ρ s := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [abs_mul, abs_of_pos hn']
  have hi : 0 ≤ C/(n:ℝ) := by positivity
  refine (mul_le_mul_of_nonneg_left (diferenciaParD ht hu he hi hs h₀ ha hi hM hx hy' hdx hdy s)
    hn'.le).trans_eq ?_
  unfold cobroMalla
  rw [← mul_assoc]
  apply congrArg (fun t : ℝ => t * ρ^s)
  field_simp
  ring

/-- El término constante existe al sumar todos los exponentes de la inversa
si existe para cada exponente fijo y el error escalado admite el precio común.
La pendiente es la suma de los coeficientes lineales. -/
theorem serieAfin {ι : Type} {F : ℕ → ι → ℝ} {p b B : ι → ℝ}
    (hp : Summable p) (hB : Summable B)
    (h : ∀ i, Tendsto (fun n : ℕ => F n i - (n:ℝ)*p i) atTop (𝓝 (b i)))
    (hd : ∀ᶠ n in atTop, ∀ i, |F n i - (n:ℝ)*p i| ≤ B i) :
    Tendsto (fun n : ℕ => (∑' i, F n i) - (n:ℝ)*(∑' i, p i)) atTop (𝓝 (∑' i, b i)) := by
  let G := fun n : ℕ => fun i : ι => F n i - (n:ℝ)*p i
  have hdom : ∀ᶠ n in atTop, ∀ i, ‖G n i‖ ≤ B i := by
    simpa only [G, Real.norm_eq_abs] using hd
  refine (tendsto_tsum_of_dominated_convergence (f:=G) hB h hdom).congr' ?_
  filter_upwards [hdom] with n hn
  have hG : Summable (G n) := hB.of_norm_bounded _ hn
  have hF : Summable (F n) := (hG.add (hp.mul_left (n:ℝ))).congr (by intro i; simp [G])
  exact (hF.tsum_sub (hp.mul_left (n:ℝ))).trans (by rw [tsum_mul_left])

/-- Una expansión con términos no iterados y una familia de potencias.
Las entradas son límites para una palabra fija y dominación, no el límite
de la suma de las palabras. -/
theorem mallaPorSerie {F : ℕ → ℕ → ℝ} {p b d : ℕ → ℝ} {A B v w : ℝ}
    (hρ : 0 ≤ ρ) (h₁ : ρ < 1) (hp : Summable p)
    (h : ∀ s, Tendsto (fun n : ℕ => F n s - (n:ℝ)*p s) atTop (𝓝 (b s)))
    (hd : ∀ᶠ n in atTop, ∀ s, |F n s - (n:ℝ)*p s| ≤ cobroMalla A B ρ s)
    (hl : Tendsto (fun n : ℕ => d n - (n:ℝ)*v) atTop (𝓝 w))
    (hF : ∀ᶠ n in atTop, sumaPares n = d n + ∑' s, F n s) : MallaPares := by
  refine ⟨v + ∑' i, p i,w + ∑' i, b i, ?_⟩
  refine (hl.add (serieAfin hp (cobroSumable hρ h₁ A B) h hd)).congr' ?_
  filter_upwards [hF] with n hn
  rw [hn]
  ring

section
open ReinasOperador ReinasTaylor ReinasGanancia ReinasL2 MeasureTheory

theorem saltoPorL1 {d u : Espacio} {δ : ℝ} {f g : Linea → ℝ}
    (hd : Representa f d) (hu : Representa g u) (hδ : (∫ x, |f x| ∂tab) ≤ δ)
    (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M) :
    |⟪d,u⟫| ≤ M * δ := by
  obtain ⟨hi,he⟩ := integralClase hd hu
  rw [innerₗ_apply] at he
  have hf : Integrable f tab := (integrableClase d).congr hd.2.symm
  rw [he]
  refine (abs_integral_le_integral_abs).trans ?_
  calc
    _ ≤ ∫ x, M * |f x| ∂tab := by
        apply integral_mono hi.abs (hf.abs.const_mul M)
        intro x
        change |f x * g x| ≤ M * |f x|
        rw [abs_mul,mul_comm]
        exact mul_le_mul_of_nonneg_right (hg x) (abs_nonneg _)
    _ ≤ M * δ := by
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hδ hM

/-- Paso relajado sobre el operador físico del perfil. -/
def pasoD {P : Perfil} (hp : Fisico P) (a θ : ℝ) : Espacio →L[ℝ] Espacio :=
  a • (1 : Espacio →L[ℝ] Espacio) - θ • operador hp

theorem simetricaFisica {P : Perfil} (hp : Fisico P) (θ : ℝ) :
    SimetricaD (pasoD hp a θ) := by
  intro u v
  have ha := adjunto hp u v
  rw [innerₗ_apply,innerₗ_apply] at ha
  simp only [pasoD, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_sub_left, inner_sub_right,
    real_inner_smul_left, real_inner_smul_right, (coincide hp).1, ha]

/-- El término de salto contra la parte no escalar de R usa cotaPuntual.
El extremo d puede ser una diferencia de secciones escalonadas y continuas. -/
theorem extremoFisico {P : Perfil} (hp : Fisico P) {K θ δ : ℝ}
    (hk : ControlH P K) (hK : 0 ≤ K) (hθ : 0 ≤ θ) (hθK : θ*(3*K) ≤ M)
    {d y : Espacio} {f g : Linea → ℝ} (hd : Representa f d) (hy : Representa g y)
    (hδ : (∫ x, |f x| ∂tab) ≤ δ) (hpδ : 0 ≤ δ) (hM : 0 ≤ M) (hg : ∀ x, |g x| ≤ M) :
    ExtremoD (pasoD hp a θ) a M δ d y := by
  refine ⟨saltoPorL1 hd hy hδ hM hg, ?_⟩
  intro v
  have hc : ∀ x, |imagen P v x| ≤ 3*K*‖v‖ := by
    intro x
    have hh : |imagen P v x|^2 ≤ (3*K*‖v‖)^2 := by
      rw [sq_abs]
      exact (cotaPuntual hp hk v x).trans (by nlinarith [sq_nonneg (K*‖v‖)])
    exact le_of_sq_le_sq hh (by positivity)
  have h := saltoPorL1 hd (accionL2 hp v) hδ (by positivity) hc
  simp only [pasoD, ContinuousLinearMap.sub_apply, ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.one_apply, inner_sub_right, real_inner_smul_right, (coincide hp).1]
  rw [sub_right_comm,sub_self,zero_sub,abs_neg,abs_mul,abs_of_nonneg hθ]
  calc
    _ ≤ θ*(3*K*‖v‖*δ) := mul_le_mul_of_nonneg_left h hθ
    _ = θ*(3*K)*(δ*‖v‖) := by ring
    _ ≤ M * (δ * ‖v‖) := mul_le_mul_of_nonneg_right hθK (by positivity)
    _ = _ := by ring


/-- Variación en la coordenada de una hoja física, uniforme en la otra,
incluso al cruzar las esquinas de los indicadores. Se utiliza saltoIntegralCon
del módulo HilbertIntegral y se conserva la potencia lineal de la distancia. -/
theorem variacionPorPotencia {P : Perfil} (hp : Fisico P) {K θ : ℝ}
    (hk : ControlH P K) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h₀ : 0 ≤ a) (ha : a < ρ)
    (ht : ‖pasoD hp a θ‖ ≤ ρ) (i : Fin 6) {s t : ℝ} (hs : Dom i s) (hu : Dom i t)
    (y : Linea) (l : ℕ) :
    |parD (pasoD hp a θ) (columnas P (i,t)) (columnas P y) l -
     parD (pasoD hp a θ) (columnas P (i,s)) (columnas P y) l| ≤
      precioD a (3*K) ρ * (390*K*|t-s|) * ρ^l := by
  letI : IsFiniteMeasure tab := finita
  have hK := hk.1
  have hs1 := saltoIntegralCon saltoH tab (integrableL2 hp) hk masaTab.2 i s t hs hu
  have hM : 0 ≤ 3*K := by positivity
  have hy : ‖columnas P y‖ ≤ 3*K := by
    apply le_of_sq_le_sq _ hM
    exact (cotaColumna hp hk y).trans (by nlinarith [sq_nonneg K])
  have hd := resta _ _ _ _ (filaL2 hp (i,t)) (filaL2 hp (i,s))
  have hdy := extremoFisico (a:=a) hp hk hK hθ (mul_le_of_le_one_left hM hθ1)
    hd (filaL2 hp y) hs1 (by positivity) hM
    (fun x => (hk.2.1 x y).trans (by linarith))
  unfold parD
  rw [← inner_sub_left]
  exact extremoD ht h₀ ha (by positivity) hM hy hdy l

/-- Cualquier brecha de energía disponible en el formato Piso admite un paso
estrictamente contractivo con 1-θ < ρ < 1. El uso de la cota cuadrática no
requiere diagonalizar el operador de las secciones. -/
theorem pasoConBrecha {P : Perfil} (hp : Fisico P) {K θ δ : ℝ}
    (hk : ControlH P K) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hd : Piso P δ)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hc : θ*(1+6*K)^2 ≤ δ) :
    1-θ < 1-θ*δ/2 ∧ 1-θ*δ/2 < 1 ∧ ‖pasoD hp (1-θ) θ‖ ≤ 1-θ*δ/2 := by
  have h1 : 1-θ < 1-θ*δ/2 := by nlinarith
  have hρ : 0 ≤ 1-θ*δ/2 := by linarith
  refine ⟨h1, by nlinarith, ContinuousLinearMap.opNorm_le_bound _ hρ ?_⟩
  intro v
  let w := v + operador hp v
  have hh : δ * ‖v‖^2 ≤ ⟪v,w⟫ := by
    rw [real_inner_comm]
    exact (equivalencia hp δ).mp hd v
  have hw : ‖w‖ ≤ (1+6*K)*‖v‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [(coincide hp).1 v, add_mul,one_mul]
    exact add_le_add le_rfl (cotaAccion hp hk v)
  have hstep : pasoD hp (1-θ) θ v = v - θ • w := by
    simp only [pasoD,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.one_apply,sub_smul,one_smul,w,smul_add]
    abel
  have hcoef : 1 - 2*θ*δ + θ^2*(1+6*K)^2 ≤ (1-θ*δ/2)^2 := by
    nlinarith only [mul_le_mul_of_nonneg_left hc hθ.le,sq_nonneg (θ*δ)]
  apply le_of_sq_le_sq _ (by positivity)
  rw [hstep,norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,abs_of_pos hθ]
  calc
    _ ≤ ‖v‖^2 - 2*(θ*(δ*‖v‖^2)) + (θ*((1+6*K)*‖v‖))^2 := by
      exact add_le_add (sub_le_sub_left (by gcongr) _) (pow_le_pow_left₀
        (by positivity) (mul_le_mul_of_nonneg_left hw hθ.le) 2)
    _ = (1 - 2*θ*δ + θ^2*(1+6*K)^2)*‖v‖^2 := by ring
    _ ≤ (1-θ*δ/2)^2*‖v‖^2 := mul_le_mul_of_nonneg_right hcoef (sq_nonneg _)
    _ = _ := (mul_pow _ _ 2).symm

end


section
open Finset

variable {ι : Type} [DecidableEq ι] [Fintype ι]

def pasoMatD (G : Matrix ι ι ℝ) (θ : ℝ) := 1 - θ • G

/-- El gramo contiene la corrección de calibre. Se retienen los dos extremos
incluso para las entradas sobre la diagonal. -/
def nucleoD (G : Matrix ι ι ℝ) (θ : ℝ) (s : ℕ) :=
  (G-1) * (pasoMatD G θ)^s * (G-1)

theorem nucleoPaso {G : Matrix ι ι ℝ} {θ : ℝ} (s : ℕ) :
    nucleoD G θ (s+1) = pasoMatD G θ * nucleoD G θ s := by
  have comm : (G-1) * pasoMatD G θ = pasoMatD G θ * (G-1) := by
    simp only [pasoMatD,Matrix.sub_mul,Matrix.mul_sub, Matrix.one_mul,Matrix.mul_one,
      Matrix.mul_smul,Matrix.smul_mul,smul_sub]
    abel
  unfold nucleoD
  rw [pow_succ', ← Matrix.mul_assoc,comm]
  simp only [Matrix.mul_assoc]

/-- Los extremos se representan al nivel cero y basta entrelazar un solo paso. -/
structure ColumnasD (G : Matrix ι ι ℝ) (θ m : ℝ) (T : E →L[ℝ] E)
    (x : ι → E) : Prop where
  inicio : ∀ i j, m * ((G-1)*(G-1)) i j = ⟪x i,x j⟫
  sim : SimetricaD T
  paso : ∀ i, T (x i) = ∑ k, pasoMatD G θ i k • x k

variable {G : Matrix ι ι ℝ} {θ m : ℝ} {x : ι → E}

theorem nucleoPar (h : ColumnasD G θ m T x) (i j : ι) (s : ℕ) :
    m * nucleoD G θ s i j = parD T (x i) (x j) s := by
  induction s generalizing i with
  | zero => simpa [nucleoD,parD] using h.inicio i j
  | succ s ih =>
    rw [nucleoPaso, Matrix.mul_apply, Finset.mul_sum]
    unfold parD
    rw [pow_succ',ContinuousLinearMap.mul_apply, ← h.sim, h.paso i, sum_inner]
    refine sum_congr rfl ?_
    intro k _
    rw [real_inner_smul_left, mul_left_comm,ih]
    rfl

theorem nucleoSumable (h : ColumnasD G θ m T x) (hm : 0 < m)
    (ht : ‖T‖ ≤ ρ) (hρ : ρ < 1) (hx : ∀ i, ‖x i‖ ≤ M) (hM : 0 ≤ M)
    (i j : ι) : Summable (fun s => nucleoD G θ s i j) := by
  have h0 := (norm_nonneg T).trans ht
  refine ((summable_geometric_of_lt_one h0 hρ).mul_left (M^2/m)).of_norm_bounded _ ?_
  intro s
  rw [Real.norm_eq_abs, div_mul_eq_mul_div, le_div_iff₀ hm, mul_comm, ← abs_of_pos hm, ← abs_mul]
  rw [nucleoPar h]
  exact precioParD ht hM (hx i) (hx j) s

/-- Suma telescópica, por entrada. Sólo exige sumabilidad de las entradas
con los extremos, sin ninguna hipótesis sobre la norma matricial elegida. -/
theorem inversaPorEntradas (hg : G.det ≠ 0)
    (hs : ∀ i j, Summable (fun s => nucleoD G θ s i j)) (i j : ι) :
    HasSum (fun s => θ * nucleoD G θ s i j) ((G⁻¹ - 1 + (G-1)) i j) := by
  let Z : Matrix ι ι ℝ := Matrix.of fun k l => ∑' s, θ * nucleoD G θ s k l
  have hz : ∀ k l, HasSum (fun s => θ * nucleoD G θ s k l) (Z k l) :=
    fun k l => ((hs k l).mul_left θ).hasSum
  have ht : G * Z = (G-1)*(G-1) := by
    ext k l
    have h1 : HasSum (fun s => ∑ u, G k u * (θ * nucleoD G θ s u l)) ((G*Z) k l) := by
      rw [Matrix.mul_apply]
      exact hasSum_sum (f := fun u s => G k u * (θ * nucleoD G θ s u l))
        (fun u _ => (hz u l).mul_left _)
    have hh := (hs k l).hasSum
    have h2 := hh.sub ((hasSum_nat_add_iff' 1).mpr hh)
    have eq : (fun s => ∑ u, G k u * (θ * nucleoD G θ s u l)) =
        (fun s => nucleoD G θ s k l - nucleoD G θ (s+1) k l) := by
      funext s
      rw [nucleoPaso, pasoMatD, Matrix.sub_mul, Matrix.one_mul, Matrix.sub_apply,
        sub_sub_cancel, Matrix.mul_apply]
      refine sum_congr rfl ?_
      intro u _
      rw [Matrix.smul_apply, smul_eq_mul]
      ring
    rw [eq] at h1
    simpa only [sum_range_one,sub_sub_cancel,nucleoD,pow_zero,Matrix.mul_one] using h1.unique h2
  have hh := Matrix.nonsing_inv_mul G (isUnit_iff_ne_zero.mpr hg)
  have hh' : Z = G⁻¹ - 1 + (G-1) := by
    have hp := congrArg (fun H => G⁻¹ * H) ht
    dsimp only at hp
    have hq : G⁻¹ * (G-1) = 1-G⁻¹ := by rw [Matrix.mul_sub,hh,Matrix.mul_one]
    rw [← Matrix.mul_assoc, hh,Matrix.one_mul, ← Matrix.mul_assoc,hq,
      Matrix.sub_mul, Matrix.one_mul, hq] at hp
    rw [hp]
    abel
  rw [← hh']
  exact hz i j


/-- Criterio paso a paso para construir ColumnasD en una copia escalonada.
Con la medida 1/m en cada intervalo, b_i es m veces su indicador. -/
def columnaEsc (G : Matrix ι ι ℝ) (b : ι → E) (i : ι) :=
  ∑ k, (G-1) i k • b k

theorem columnasEscalonadas {b : ι → E}
    (hs : ∀ i j, (G-1) i j = (G-1) j i)
    (hb : ∀ i j, ⟪b i, b j⟫ = if i = j then m else 0)
    (ht : SimetricaD T)
    (hstep : ∀ i, T (b i) = ∑ k, pasoMatD G θ i k • b k) :
    ColumnasD G θ m T (columnaEsc G b) := by
  refine ⟨?_,ht,?_⟩
  · intro i j
    have hcol : ∀ k, ⟪b k, columnaEsc G b j⟫ = (G-1) k j * m := by
      intro k
      unfold columnaEsc
      rw [inner_sum]
      simp only [real_inner_smul_right,hb,mul_ite,mul_zero,Finset.sum_ite_eq,
        Finset.mem_univ,if_true]
      rw [hs j k]
    conv_rhs => rw [columnaEsc, sum_inner]
    rw [Matrix.mul_apply,Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    rw [real_inner_smul_left, hcol]
    ring
  · intro i
    have comm : (G-1) * pasoMatD G θ = pasoMatD G θ * (G-1) := by
      simp only [pasoMatD,Matrix.sub_mul,Matrix.mul_sub, Matrix.one_mul,Matrix.mul_one,
        Matrix.mul_smul,Matrix.smul_mul,smul_sub]
      abel
    unfold columnaEsc
    simp only [map_sum,map_smul,hstep,Finset.smul_sum,smul_smul]
    rw [Finset.sum_comm, Finset.sum_comm (f:=fun k j =>
      (pasoMatD G θ i k * (G-1) k j) • b j)]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [← Finset.sum_smul,← Finset.sum_smul]
    change ((G-1)*pasoMatD G θ) i j • b j = (pasoMatD G θ*(G-1)) i j • b j
    rw [comm]

theorem cotaColumnaEscalonada {i : ι} (h : ColumnasD G θ m T x)
    (hM : 0 ≤ M) (hb : m * ((G-1)*(G-1)) i i ≤ M^2) : ‖x i‖ ≤ M := by
  rw [h.inicio i i,real_inner_self_eq_norm_sq] at hb
  exact le_of_sq_le_sq hb hM

end


section
open Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasTramo ReinasTasas
open scoped Classical

/-- Parte de sumaPares sin la cadena que lleva el factor n. El segundo
orden conserva sus dos términos de pares y sólo requiere convergencia. -/
def localD (n : ℕ) :=
  let d := dFija n (vM n) (wM n)
  let a := ∑ i, pesoCalibre n i * (-diagonalUno n i i)
  let b := ∑ i, pesoCalibre n i * (2*(diagonalUno n i i)^2 - diagonalDos n i i)
  (n:ℝ)*mediaFija polUno n + mediaFija polDos n + d.uno/4 + d.dos/(12*(n:ℝ)) +
    (n:ℝ)*(a - pares n (gramCero n - 1) (kUno n))/2 +
    (b + pares n (restoGram n) (kDos n) - pares n (normalUno n) (normalUno n))/4

def terminoD (θ : ℝ) (n s : ℕ) :=
  ((n:ℝ)/2) * pares n (θ • nucleoD (gramCero n) θ s) (kUno n)

theorem expandeD {n : ℕ} {θ : ℝ} (hg : (gramCero n).det ≠ 0)
    (hs : ∀ i j, Summable (fun s => nucleoD (gramCero n) θ s i j)) :
    HasSum (terminoD θ n) (sumaPares n - localD n) := by
  let Y := fun s => θ • nucleoD (gramCero n) θ s
  let L := restoGram n + (gramCero n - 1)
  have h : ∀ i j, HasSum (fun s => Y s i j * kUno n j i) (L i j * kUno n j i) :=
    fun i j => (inversaPorEntradas hg hs i j).mul_right _
  have hh : HasSum (fun s => pares n (Y s) (kUno n)) (pares n L (kUno n)) := by
    unfold pares
    apply hasSum_sum (f := fun i s => ∑ j, Y s i j * kUno n j i)
    intro i _
    exact hasSum_sum (f := fun j s => Y s i j * kUno n j i) (fun j _ => h i j)
  have madd : pares n L (kUno n) = pares n (restoGram n) (kUno n) +
      pares n (gramCero n - 1) (kUno n) := by
    simp only [L,pares,Matrix.add_apply,add_mul,Finset.sum_add_distrib]
  rw [show sumaPares n - localD n = ((n:ℝ)/2) * pares n L (kUno n) by
    rw [madd]; unfold sumaPares localD; dsimp only; ring]
  exact hh.mul_left _

/-- Una sola malla de tamaño positivo basta para deducir la sumabilidad de la
pendiente de los términos. -/
theorem pendienteSumable {n : ℕ} {p F B : ℕ → ℝ} (hn : 0 < n)
    (hf : Summable F) (hB : Summable B) (hd : ∀ s, |F s - (n:ℝ)*p s| ≤ B s) :
    Summable p := by
  have hg : Summable (fun s => F s - (n:ℝ)*p s) :=
    hB.of_norm_bounded _ (by simpa only [Real.norm_eq_abs] using hd)
  have hn' : (n:ℝ) ≠ 0 := by positivity
  exact ((hf.sub hg).mul_left ((n:ℝ)⁻¹)).congr (by
    intro i
    rw [sub_sub_cancel, ← mul_assoc, inv_mul_cancel₀ hn',one_mul])

abbrev LineasD (n : ℕ) := Fin (raiz n).card

/-- Versión en el espacio común, todavía con el peso discreto. -/
def seccionesD (θ : ℝ) (n : ℕ) (U : E →L[ℝ] E) (x : LineasD n → E) (s : ℕ) :=
  θ/2 * ∑ i, ∑ j, parD U (x i) (x j) s * kUno n j i

theorem representaTermino {θ : ℝ} {n : ℕ} {x : LineasD n → E}
    (h : ColumnasD (gramCero n) θ n T x) (s : ℕ) :
    terminoD θ n s = seccionesD θ n T x s := by
  unfold terminoD seccionesD pares
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  refine Finset.sum_congr rfl ?_
  intro j _
  rw [← nucleoPar h,Matrix.smul_apply,smul_eq_mul]
  ring


/-- Hipótesis a nivel de columnas y de un paso. No contienen ninguna
desigualdad para un exponente arbitrario de la inversa. -/
structure ComparacionD (n : ℕ) (θ a ρ M C K : ℝ) (T U : E →L[ℝ] E)
    (y x : LineasD n → E) : Prop where
  escala : ColumnasD (gramCero n) θ n T y
  corto : ‖T‖ ≤ ρ
  continuo : ‖U‖ ≤ ρ
  sim : SimetricaD U
  cambio : ‖T-U‖ ≤ (C/n)*ρ
  col : ∀ i, ‖y i‖ ≤ M
  lim : ∀ i, ‖x i‖ ≤ M
  izq : ∀ i j, ExtremoD T a M (C/n) (y i-x i) (y j)
  der : ∀ i j, ExtremoD U a M (C/n) (y j-x j) (x i)
  carga : (∑ i, ∑ j, |kUno n j i|) ≤ K*n

/-- Precio de restituir todas las secciones, incluidos los pares sobre la diagonal. -/
theorem precioDePares {θ K : ℝ} {n : ℕ} {x y : LineasD n → E}
    (hn : 0 < n) (hθ : 0 ≤ θ) (h₀ : 0 ≤ a) (ha : a < ρ) (hM : 0 ≤ M)
    (hC : 0 ≤ C) (h : ComparacionD n θ a ρ M C K T U y x) (s : ℕ) :
    |terminoD θ n s - seccionesD θ n U x s| ≤
      θ/2 * K * cobroMalla (2*precioD a M ρ*C) (M^2*C) ρ s := by
  let L := cobroMalla (2*precioD a M ρ*C) (M^2*C) ρ s
  have hρ := h₀.trans ha.le
  have hr := sub_pos.mpr ha
  have hL : 0 ≤ L := by unfold L cobroMalla precioD; positivity
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hc : ∀ i j, |parD T (y i) (y j) s - parD U (x i) (x j) s| ≤ L/n := by
    intro i j
    rw [le_div_iff₀ hn',mul_comm,← abs_of_pos hn',← abs_mul]
    exact saltoEscalado hn hC h.corto h.continuo h.cambio h.sim h₀ ha hM (h.lim i)
      (h.col j) (h.izq i j) (h.der i j) s
  rw [representaTermino h.escala]
  unfold seccionesD
  rw [← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ θ/2 by positivity),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ L/n * ∑ i, ∑ j, |kUno n j i| := by
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum ?_
      intro i _
      rw [← Finset.sum_sub_distrib,Finset.mul_sum]
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      refine Finset.sum_le_sum ?_
      intro j _
      rw [← sub_mul,abs_mul]
      exact mul_le_mul_of_nonneg_right (hc i j) (abs_nonneg _)
    _ ≤ L/n*(K*n) := mul_le_mul_of_nonneg_left h.carga (by positivity)
    _ = K*L := by field_simp; ring

/-- Reducción de D1. Para las potencias se pide el límite para cada
exponente fijo de la cadena discreta y una estimación uniforme de
cuadratura para las secciones continuas. -/
theorem mallaDesdeColumnas
    {nodos liso : ℕ → E →L[ℝ] E}
    {y x : ∀ n, LineasD n → E} {θ K A B v w : ℝ} {p b : ℕ → ℝ}
    (hθ : 0 ≤ θ) (h₀ : 0 ≤ a) (ha : a < ρ) (h₁ : ρ < 1) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (h : ∀ᶠ n in atTop, ComparacionD n θ a ρ M C K (nodos n) (liso n) (y n) (x n))
    (hq : ∀ᶠ n in atTop, ∀ s, |seccionesD θ n (liso n) (x n) s - (n:ℝ)*p s| ≤
      cobroMalla A B ρ s)
    (hp : ∀ s, Tendsto (fun n => terminoD θ n s - (n:ℝ)*p s) atTop (𝓝 (b s)))
    (hl : Tendsto (fun n => localD n - (n:ℝ)*v) atTop (𝓝 w)) :
    MallaPares := by
  let A' := θ/2*K*(2*precioD a M ρ*C) + A
  let B' := θ/2*K*(M^2*C) + B
  have hR : 0 ≤ ρ := h₀.trans ha.le
  have he : ∀ᶠ n in atTop, HasSum (terminoD θ n) (sumaPares n - localD n) := by
    filter_upwards [h, eventually_gt_atTop 0,detFisPos] with n hn hn' hg
    exact expandeD (gramRegular hg)
      (nucleoSumable hn.escala (by exact_mod_cast hn') hn.corto h₁ hn.col hM)
  have hd : ∀ᶠ n in atTop, ∀ s, |terminoD θ n s - (n:ℝ)*p s| ≤ cobroMalla A' B' ρ s := by
    filter_upwards [h,hq,eventually_gt_atTop 0] with n hn hq' hn'
    intro s
    refine (abs_sub_le _ (seccionesD θ n (liso n) (x n) s) _).trans ?_
    exact (add_le_add (precioDePares hn' hθ h₀ ha hM hC hn s) (hq' s)).trans_eq
      (by unfold A' B' cobroMalla; ring)
  obtain ⟨n,⟨he',hd'⟩,hn⟩ := ((he.and hd).and (eventually_gt_atTop 0)).exists
  have hs := pendienteSumable hn he'.summable (cobroSumable hR h₁ A' B') hd'
  refine mallaPorSerie hR h₁ hs hp hd hl ?_
  filter_upwards [he] with k hk
  rw [hk.tsum_eq]
  ring

end


section
open ReinasL2 ReinasOperador ReinasGanancia ReinasTaylor

/-- La cuadratura se ensaya con núcleos simétricos, acotados y Lipschitz
en una coordenada por hoja. La simetría da la misma cota en la otra. -/
def PruebaD (f : Linea → Linea → ℝ) (D L : ℝ) : Prop :=
  (∀ x y, f x y = f y x) ∧ (∀ x y, |f x y| ≤ D) ∧
  ∀ (i : Fin 6) (s t : ℝ), Dom i s → Dom i t → ∀ y,
    |f (i,t) y - f (i,s) y| ≤ L * |t-s|

def muestreaD (θ : ℝ) (n : ℕ) (z : LineasD n → Linea) (f : Linea → Linea → ℝ) :=
  θ/2 * ∑ i, ∑ j, f (z i) (z j) * kUno n j i

def continuoD {P : Perfil} (hp : Fisico P) (a θ : ℝ) (l : ℕ) (x y : Linea) :=
  parD (pasoD hp a θ) (columnas P x) (columnas P y) l

theorem pruebaContinua {P : Perfil} (hp : Fisico P) {K θ : ℝ}
    (hk : ControlH P K) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h₀ : 0 ≤ a) (ha : a < ρ)
    (ht : ‖pasoD hp a θ‖ ≤ ρ) (l : ℕ) :
    PruebaD (continuoD hp a θ l) ((3*K)^2 * ρ^l)
      (precioD a (3*K) ρ * (390*K) * ρ^l) := by
  have hK := hk.1
  have hcol : ∀ x, ‖columnas P x‖ ≤ 3*K := by
    intro x
    apply le_of_sq_le_sq _ (by positivity)
    exact (cotaColumna hp hk x).trans (by nlinarith [sq_nonneg K])
  refine ⟨?_,?_,?_⟩
  · intro x y
    unfold continuoD parD
    rw [real_inner_comm,simetriaPotencia (simetricaFisica hp θ) l]
  · intro x y
    exact precioParD ht (by positivity) (hcol x) (hcol y) l
  · intro i s t hs hu y
    exact (variacionPorPotencia hp hk hθ hθ1 h₀ ha ht i hs hu y l).trans_eq (by ring)

/-- Una cota de cuadratura por dualidad Lipschitz sin exponente s basta para
la segunda entrada de mallaDesdeColumnas, con coeficiente B = 0. -/
theorem cuadraturaContinua {P : Perfil} (hp : Fisico P) {K θ D : ℝ}
    (hk : ControlH P K) (hθ : 0 ≤ θ) (hθ1 : θ ≤ 1) (h₀ : 0 ≤ a) (ha : a < ρ)
    (ht : ‖pasoD hp a θ‖ ≤ ρ)
    (z : ∀ n, LineasD n → Linea) (L : (Linea → Linea → ℝ) → ℝ)
    (hq : ∀ᶠ n in atTop, ∀ f u v, PruebaD f u v →
      |muestreaD θ n (z n) f - (n:ℝ)*L f| ≤ D*(u+v)) :
    ∀ᶠ n in atTop, ∀ l, |seccionesD θ n (pasoD hp a θ) (fun i => columnas P (z n i)) l -
      (n:ℝ)*L (continuoD hp a θ l)| ≤
      cobroMalla (D*((3*K)^2+precioD a (3*K) ρ * (390*K))) 0 ρ l := by
  filter_upwards [hq] with n hn
  intro l
  exact (hn _ _ _ (pruebaContinua hp hk hθ hθ1 h₀ ha ht l)).trans_eq
    (by unfold cobroMalla; ring)
end

end
end ReinasRecorte
