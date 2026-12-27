import ReinasMetas.ExteriorBorde
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Corrección del calibre de las líneas. El argumento trabaja
en la norma del supremo, con las coordenadas inactivas a cero.
Las constantes no dependen del tamaño de la máscara. -/
namespace ReinasDoble.Equilibrio
open Finset Filter Topology ReinasMetas.Exterior ReinasCorrespondencia ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasDiscos
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 1650


abbrev Vector := ℕ → ℂ

def acotado (R : ℝ) (v : Vector) : Prop := ∀ i, ‖v i‖ ≤ R

def itera (F : ℂ → Vector → Vector) : ℕ → ℂ → Vector
  | 0 => fun _ _ => 0
  | m+1 => fun z => F z (itera F m z)

/-- Una contracción uniforme da una función holomorfa por suma de
los incrementos sucesivos. No se elige una rama por cada punto. -/
theorem fijo {D : Set ℂ} (hD : IsOpen D) {R : ℝ} (hR : 0 ≤ R)
    (F : ℂ → Vector → Vector)
    (hc : ∀ z ∈ D, Continuous (F z))
    (ha : ∀ v : ℂ → Vector, (∀ i, DifferentiableOn ℂ (fun z => v z i) D) →
      ∀ i, DifferentiableOn ℂ (fun z => F z (v z) i) D)
    (h₀ : ∀ z ∈ D, acotado (R/2) (F z 0))
    (hL : ∀ z ∈ D, ∀ u v, acotado R u → acotado R v →
      ∀ d : ℝ, 0 ≤ d → (∀ i, ‖u i - v i‖ ≤ d) →
        ∀ i, ‖F z u i - F z v i‖ ≤ d/2) :
    ∃ v : ℂ → Vector, (∀ i, DifferentiableOn ℂ (fun z => v z i) D) ∧
      ∀ z ∈ D, acotado R (v z) ∧ F z (v z) = v z := by
  have hn (m : ℕ) (z) (hz : z ∈ D) : acotado R (itera F m z) := by
    induction m with
    | zero => intro i; simpa [itera] using hR
    | succ m ih =>
      intro i
      have ht := hL z hz _ 0 ih (fun _ => by simpa using hR) R hR
        (fun i => by simpa using ih i) i
      rw [itera]
      have hh := norm_add_le (F z (itera F m z) i - F z 0 i) (F z 0 i)
      rw [sub_add_cancel] at hh
      exact hh.trans ((add_le_add ht (h₀ z hz i)).trans_eq (by ring))
  have hd (m : ℕ) : ∀ i, DifferentiableOn ℂ (fun z => itera F m z i) D := by
    induction m with
    | zero => exact fun _ => differentiableOn_const _
    | succ m ih => exact ha (itera F m) ih
  let a := fun i m z => itera F (m+1) z i - itera F m z i
  have hb (i m) (z) (hz : z ∈ D) : ‖a i m z‖ ≤ (1/2:ℝ)^m * R := by
    induction m generalizing i with
    | zero => simpa [a,itera] using hn 1 z hz i
    | succ m ih =>
      have he := hL z hz _ _ (hn (m+1) z hz) (hn m z hz) ((1/2:ℝ)^m * R) (by positivity) ih i
      exact he.trans_eq (by rw [pow_succ]; ring)
  have hs : Summable (fun m : ℕ => (1/2:ℝ)^m * R) :=
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_right _
  let v := fun z i => ∑' m, a i m z
  refine ⟨v,fun i => Complex.differentiableOn_tsum_of_summable_norm (F:=a i)
    hs (fun m => (hd (m+1) i).sub (hd m i)) hD (hb i),?_⟩
  intro z hz
  have ht (i) : Tendsto (fun m => itera F m z i) atTop (𝓝 (v z i)) := by
    have hsum : Summable (fun m => a i m z) :=
      Summable.of_norm_bounded _ hs (fun m => hb i m z hz)
    have eq (m) : (∑ k ∈ range m, a i k z) = itera F m z i := by
      rw [show (∑ k ∈ range m, a i k z) = itera F m z i - itera F 0 z i from
        sum_range_sub (fun l => itera F l z i) m]
      simp [itera]
    exact (hsum.hasSum.tendsto_sum_nat.congr' (Eventually.of_forall eq))
  have hv : Tendsto (fun m => itera F m z) atTop (𝓝 (v z)) := tendsto_pi_nhds.mpr ht
  refine ⟨fun i => le_of_tendsto (ht i).norm (Eventually.of_forall fun m => hn m z hz i),?_⟩
  have hf := (hc z hz).continuousAt.tendsto.comp hv
  exact tendsto_nhds_unique hf (hv.comp (tendsto_add_atTop_nat 1))

theorem restaExp {x y : ℂ} {R : ℝ} (hR : 8*R ≤ 1)
    (hx : ‖x‖ ≤ 4*R) (hy : ‖y‖ ≤ 4*R) :
    ‖(Complex.exp x - x) - (Complex.exp y - y)‖ ≤ (24*R)*‖x-y‖ := by
  have hu : ‖x-y‖ ≤ 8*R := (norm_sub_le _ _).trans (by linarith)
  have ha := Complex.norm_exp_sub_one_le (show ‖y‖ ≤ 1 by linarith)
  have hb := Complex.norm_exp_sub_one_sub_id_le (hu.trans hR)
  have hc : ‖Complex.exp y‖ ≤ 2 := by
    have ht := norm_add_le (Complex.exp y - 1) 1
    rw [sub_add_cancel,norm_one] at ht
    linarith
  have e : (Complex.exp x - x) - (Complex.exp y - y) =
      Complex.exp y * (Complex.exp (x-y) - 1 - (x-y)) + (Complex.exp y - 1) * (x-y) := by
    have h : Complex.exp y * Complex.exp (x-y) = Complex.exp x := by
      rw [← Complex.exp_add,add_sub_cancel]
    rw [mul_sub,mul_sub,h]
    ring
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul]
  have hh : ‖x-y‖^2 ≤ 8*R*‖x-y‖ := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right hu (norm_nonneg _)
  refine (add_le_add (mul_le_mul hc (hb.trans hh) (norm_nonneg _) (by norm_num))
    (mul_le_mul_of_nonneg_right ha (norm_nonneg _))).trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hy (norm_nonneg (x-y))]

variable {U : Atomos} {L : Finset ℕ} {R K M : ℝ}
  {w : Finset ℕ → ℂ → ℂ} {A : ℂ → ℕ → ℕ → ℂ}

def lee (v : Vector) (a : Finset ℕ) := ∑ i ∈ a, v i

def resto (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ)
    (z : ℂ) (v : Vector) (i : ℕ) :=
  1 - ∑ a ∈ ramaFila U L i, w a z * (Complex.exp (lee v a) - lee v a)

def aplica (L : Finset ℕ) (A : ℕ → ℕ → ℂ) (u : Vector) (i : ℕ) :=
  ∑ k ∈ L, A i k * u k

def paso (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ)
    (A : ℂ → ℕ → ℕ → ℂ) (z : ℂ) (v : Vector) :=
  aplica L (A z) (resto U L w z v)

theorem cotaLee {d : ℝ} (hd : 0 ≤ d) {v : Vector} (hv : acotado d v)
    {a : Finset ℕ} (ha : a.card ≤ 4) : ‖lee v a‖ ≤ 4*d := by
  refine (norm_sum_le _ _).trans ((sum_le_sum fun i _ => hv i).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast ha) hd

theorem cotaAplica {A : ℕ → ℕ → ℂ} {d : ℝ} (hd : 0 ≤ d)
    (hk : ∀ i, ∑ k ∈ L, ‖A i k‖ ≤ K)
    (v : Vector) (hv : ∀ i ∈ L, ‖v i‖ ≤ d) : acotado (K*d) (aplica L A v) := by
  intro i
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ (∑ k ∈ L, ‖A i k‖)*d := by
      rw [sum_mul]
      refine sum_le_sum fun k hk => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hv k hk) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (hk i) hd

theorem contraeResto {z : ℂ} (hR : 0 ≤ R) (hr : 8*R ≤ 1)
    (hm : ∀ i ∈ L, ∑ a ∈ ramaFila U L i, ‖w a z‖ ≤ M)
    (ha : ∀ a ∈ fibrasFila U L, a.card ≤ 4) {u v : Vector} (hu : acotado R u) (hv : acotado R v)
    {d : ℝ} (hd : 0 ≤ d) (hh : ∀ i, ‖u i - v i‖ ≤ d) (i : ℕ) (hi : i ∈ L) :
    ‖resto U L w z u i - resto U L w z v i‖ ≤ M*(96*R*d) := by
  rw [resto,resto,sub_sub_sub_cancel_left,norm_sub_rev,← sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hm i hi) (by positivity : 0 ≤ 96*R*d))
  rw [sum_mul]
  refine sum_le_sum fun a he => ?_
  have hc := ha a (mem_filter.mp he).1
  have hl : ‖lee u a - lee v a‖ ≤ 4*d := by
    unfold lee
    rw [← sum_sub_distrib]
    exact cotaLee hd (v:=fun i => u i - v i) hh hc
  rw [← mul_sub,norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  exact ((restaExp hr (cotaLee hR hu hc) (cotaLee hR hv hc)).trans
    (mul_le_mul_of_nonneg_left hl (by positivity))).trans_eq (by ring)

variable {D : Set ℂ}

theorem pasoContinuo (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ)
    (A : ℂ → ℕ → ℕ → ℂ) (z : ℂ) : Continuous (paso U L w A z) := by
  apply continuous_pi
  intro i
  unfold paso aplica resto lee
  fun_prop

theorem pasoRegular (hw : ∀ a ∈ fibrasFila U L, DifferentiableOn ℂ (w a) D)
    (hA : ∀ i, ∀ k ∈ L, DifferentiableOn ℂ (fun z => A z i k) D)
    (v : ℂ → Vector) (hv : ∀ i, DifferentiableOn ℂ (fun z => v z i) D)
    (i : ℕ) : DifferentiableOn ℂ (fun z => paso U L w A z (v z) i) D := by
  unfold paso aplica resto lee
  apply DifferentiableOn.sum
  intro k hk
  apply (hA i k hk).mul
  apply (differentiableOn_const _).sub
  apply DifferentiableOn.sum
  intro a ha
  have hl : DifferentiableOn ℂ (fun z => ∑ j ∈ a, v z j) D :=
    DifferentiableOn.sum fun j _ => hv j
  exact (hw a (mem_filter.mp ha).1).mul (hl.cexp.sub hl)

theorem iteraCalibre {ε : ℝ} (hD : IsOpen D) (he : 0 ≤ ε)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (h₀ : K*ε ≤ R/2) (hr : 8*R ≤ 1) (ht : K*(M*(96*R)) ≤ 1/2)
    (ha : ∀ a ∈ fibrasFila U L, a.card ≤ 4)
    (hw : ∀ a ∈ fibrasFila U L, DifferentiableOn ℂ (w a) D)
    (hA : ∀ i, ∀ k ∈ L, DifferentiableOn ℂ (fun z => A z i k) D)
    (hk : ∀ z ∈ D, ∀ i, ∑ k ∈ L, ‖A z i k‖ ≤ K)
    (hm : ∀ z ∈ D, ∀ i ∈ L, ∑ a ∈ ramaFila U L i, ‖w a z‖ ≤ M)
    (hε : ∀ z ∈ D, ∀ i ∈ L, ‖(∑ a ∈ ramaFila U L i, w a z) - 1‖ ≤ ε) :
    ∃ v : ℂ → Vector, (∀ i, DifferentiableOn ℂ (fun z => v z i) D) ∧
      ∀ z ∈ D, acotado R (v z) ∧ paso U L w A z (v z) = v z := by
  refine fijo hD hR _ (fun z _ => pasoContinuo _ _ _ _ z) (pasoRegular hw hA) ?_ ?_
  · intro z hz i
    refine le_trans (cotaAplica he (hk z hz) (resto U L w z 0) ?_ i) h₀
    intro j hj
    rw [resto,norm_sub_rev]
    simpa [lee] using hε z hz j hj
  · intro z hz u v hu hv d hd hh i
    let e := fun j => resto U L w z u j - resto U L w z v j
    have heq : paso U L w A z u i - paso U L w A z v i = aplica L (A z) e i := by
      simp only [paso,aplica,e,← sum_sub_distrib,mul_sub]
    rw [heq]
    have hc := cotaAplica (show 0 ≤ M*(96*R*d) by positivity) (hk z hz) e
      (contraeResto hR hr (hm z hz) ha hu hv hd hh) i
    exact hc.trans (by nlinarith only [mul_le_mul_of_nonneg_right ht hd])

def signo (R C : Finset ℕ) (i : ℕ) : ℂ :=
  (if i ∈ R then 1 else 0) - (if i ∈ C then 1 else 0)

theorem sumaSigno {P Q T : Finset ℕ} (hp : P ⊆ T) (hq : Q ⊆ T)
    (h : P.card = Q.card) : ∑ i ∈ T, signo P Q i = 0 := by
  have e (B : Finset ℕ) (hb : B ⊆ T) : T.filter (fun i => i ∈ B) = B := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun hi => hb hi)
  simp only [signo,sum_sub_distrib,← sum_filter,e P hp,e Q hq,sum_const,h,sub_self]

theorem anulaAtomo {P Q : Finset ℕ} {s : ℕ} (H : FondoAxial U L P Q s)
    {a : Finset ℕ} (ha : a ∈ fibrasFila U L) :
    ∑ i ∈ a, signo P Q i = 0 := by
  have e (B : Finset ℕ) : a.filter (fun i => i ∈ B) = a ∩ B := by
    ext i
    exact mem_filter.trans mem_inter.symm
  simp only [signo,sum_sub_distrib,← sum_filter,e,sum_const,(H.ejes a ha).1,sub_self]

variable {P Q : Finset ℕ} {s : ℕ}

theorem anulaMargen (H : FondoAxial U L P Q s) (f : Finset ℕ → ℂ) :
    (∑ i ∈ L, signo P Q i * ∑ a ∈ ramaFila U L i, f a) = 0 := by
  simp only [ramaFila,sum_filter,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  apply sum_eq_zero
  intro a ha
  have hi : L.filter (fun i => i ∈ a) = a := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp ha).2 h)
  rw [← sum_filter,hi,← sum_mul,anulaAtomo H ha,zero_mul]

theorem anulaResto (H : FondoAxial U L P Q s) (w : Finset ℕ → ℂ → ℂ)
    (z : ℂ) (v : Vector) : ∑ i ∈ L, signo P Q i * resto U L w z v i = 0 := by
  simp only [resto,mul_sub,mul_one,sum_sub_distrib]
  rw [sumaSigno H.filas H.cols (H.nr.trans H.nc.symm),anulaMargen H,anulaMargen H,sub_zero,sub_zero]

theorem longitud (H : FondoAxial U L P Q s) :
    ∑ i ∈ L, signo P Q i * signo P Q i = 2*(s:ℂ) := by
  have he (i) : signo P Q i * signo P Q i =
      (if i ∈ P then 1 else 0) + (if i ∈ Q then 1 else 0) := by
    by_cases hi : i ∈ P
    · simp [signo,hi,show i ∉ Q from disjoint_left.mp H.separa hi]
    · by_cases hi' : i ∈ Q <;> simp [signo,hi,hi']
  have hf (B : Finset ℕ) (hb : B ⊆ L) : L.filter (fun i => i ∈ B) = B := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun h => hb h)
  simp only [he,sum_add_distrib,← sum_filter,hf P H.filas,hf Q H.cols,
    sum_const,H.nr,H.nc,nsmul_eq_mul,mul_one,two_mul]

def gauge (L P Q : Finset ℕ) (s : ℕ) (v : Vector) :=
  (∑ i ∈ L, signo P Q i * v i) / (2*(s:ℂ))

def jacobiano (U : Atomos) (L P Q : Finset ℕ) (s : ℕ)
    (w : Finset ℕ → ℂ → ℂ) (z : ℂ) (v : Vector) (i : ℕ) :=
  (∑ a ∈ ramaFila U L i, w a z * lee v a) + signo P Q i * gauge L P Q s v

def corrige (w : Finset ℕ → ℂ → ℂ) (v : ℂ → Vector) (a : Finset ℕ) (z : ℂ) :=
  w a z * Complex.exp (lee (v z) a)

theorem exacta (H : FondoAxial U L P Q s) (hs : 0 < s)
    {v : ℂ → Vector} {z : ℂ}
    (he : ∀ i ∈ L, jacobiano U L P Q s w z (v z) i = resto U L w z (v z) i) :
    gauge L P Q s (v z) = 0 ∧ Margen U L (corrige w v) z := by
  have hg : gauge L P Q s (v z) = 0 := by
    have h : ∑ i ∈ L, signo P Q i * jacobiano U L P Q s w z (v z) i = 0 :=
      (sum_congr rfl (fun i hi => congrArg (signo P Q i * ·) (he i hi))).trans
        (anulaResto H w z (v z))
    simp only [jacobiano,mul_add,sum_add_distrib] at h
    rw [anulaMargen H,zero_add] at h
    simp only [← mul_assoc,← sum_mul,longitud H] at h
    exact (mul_eq_zero.mp h).resolve_left
      (mul_ne_zero (by norm_num) (Nat.cast_ne_zero.mpr hs.ne'))
  refine ⟨hg,?_⟩
  intro i hi
  have h := he i hi
  simp only [jacobiano,hg,mul_zero,add_zero,resto,mul_sub,sum_sub_distrib] at h
  unfold corrige
  linear_combination h

theorem equilibrio {ε : ℝ} (H : FondoAxial U L P Q s) (hs : 0 < s)
    (hD : IsOpen D) (he : 0 ≤ ε)
    (hM : 0 ≤ M) (hR : 0 ≤ R)
    (h₀ : K*ε ≤ R/2) (hr : 8*R ≤ 1) (ht : K*(M*(96*R)) ≤ 1/2)
    (ha : ∀ a ∈ fibrasFila U L, a.card ≤ 4)
    (hw : ∀ a ∈ fibrasFila U L, DifferentiableOn ℂ (w a) D)
    (hA : ∀ i, ∀ k ∈ L, DifferentiableOn ℂ (fun z => A z i k) D)
    (hk : ∀ z ∈ D, ∀ i, ∑ k ∈ L, ‖A z i k‖ ≤ K)
    (hm : ∀ z ∈ D, ∀ i ∈ L, ∑ a ∈ ramaFila U L i, ‖w a z‖ ≤ M)
    (hε : ∀ z ∈ D, ∀ i ∈ L, ‖(∑ a ∈ ramaFila U L i, w a z) - 1‖ ≤ ε)
    (hinv : ∀ z ∈ D, ∀ y : Vector, ∀ i ∈ L,
      jacobiano U L P Q s w z (aplica L (A z) y) i = y i) :
    ∃ v : ℂ → Vector, (∀ i, DifferentiableOn ℂ (fun z => v z i) D) ∧
      Calibre U L w (corrige w v) (fun i z => v z i) ∧
      ∀ z ∈ D, acotado R (v z) ∧ gauge L P Q s (v z) = 0 ∧ Margen U L (corrige w v) z := by
  obtain ⟨v,hv,hf⟩ := iteraCalibre hD he hM hR h₀ hr ht ha hw hA hk hm hε
  refine ⟨v,hv,fun _ _ _ => rfl,fun z hz => ⟨(hf z hz).1,exacta H hs ?_⟩⟩
  intro i hi
  have h := hinv z hz (resto U L w z (v z)) i hi
  change jacobiano U L P Q s w z (paso U L w A z (v z)) i = _ at h
  rwa [(hf z hz).2] at h

open ReinasMascara (cardCuatro)
open ReinasTrayecto (memAtomo)

variable {T d : Finset ℕ} {n j : ℕ} {B : ℝ}

theorem tamanio (hc : U ⊆ catalogo n T) {a : Finset ℕ} (ha : a ∈ U) : a.card ≤ 4 := by
  rcases enCatalogo.mp (hc ha) with h|⟨_,_,_,_,rfl⟩
  · rcases (memAtomo.mp h).2 with ⟨u,v,rfl⟩|⟨_,_,_,rfl⟩
    · rw [cardCuatro]
    · simp
  · exact (card_insert_le _ _).trans (by simp)

theorem restriccion (U : Atomos) (L d : Finset ℕ) :
    fibrasFila U (L \ d) ⊆ fibrasFila U L :=
  fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans sdiff_subset⟩

theorem cotasFisicas {Y : Atomos} {q : Finset ℕ → ℝ}
    (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hb : 1 ≤ B) (hf : ∀ a ∈ Y, 1 < a.card → q a ≤ B/s)
    (hm : ∀ z, Margen U L (recorrido Y P Q s q) z) {z : ℂ} (hz : ‖z‖ ≤ 2) :
    let x := recorrido Y P Q s q
    (∀ a ∈ fibrasFila U L, 1 < a.card → ‖x a z‖ ≤ (5*B)/s) ∧
    (∀ i ∈ L, ∑ a ∈ ramaFila U L i, ‖x a z‖ ≤ 5) := by
  intro x
  let p := precioOrigen P Q s
  let f := fun a => if a ∈ Y then q a else 0
  have hp (a) : 0 ≤ p a := by
    unfold p precioOrigen
    split_ifs <;> positivity
  have hg (a) : 0 ≤ f a := by
    by_cases hy : a ∈ Y
    · simpa [f,hy] using hq a hy
    · simp [f,hy]
  have he (a) : ‖x a z‖ ≤ 3*p a + 2*f a := by
    have hu : x a z = (1-z)*(p a : ℂ) + z*(f a : ℂ) := by
      by_cases hy : a ∈ Y <;> simp [x,p,f,recorrido,hy]
    rw [hu]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
      Real.norm_eq_abs,abs_of_nonneg (hp a),abs_of_nonneg (hg a)]
    exact add_le_add (mul_le_mul_of_nonneg_right ((norm_sub_le _ _).trans
      (by rw [norm_one]; linarith)) (hp a)) (mul_le_mul_of_nonneg_right hz (hg a))
  constructor
  · intro a _ hcard
    have hv : ¬vacOrigen P Q a := by
      rintro ⟨k,_,_,rfl⟩
      simp at hcard
    have hp' : p a ≤ B/s := by
      unfold p precioOrigen
      rw [if_neg hv]
      split
      · rw [← one_div]
        exact div_le_div_of_nonneg_right hb (by positivity)
      · have : 0 ≤ B := by linarith
        positivity
    have hf' : f a ≤ B/s := by
      unfold f
      split
      · exact hf a (by assumption) hcard
      · have : 0 ≤ B := by linarith
        positivity
    refine (he a).trans ?_
    rw [mul_div_assoc]
    linarith
  · intro i hi
    have h₀ := congrArg Complex.re (hm 0 i hi)
    have h₁ := congrArg Complex.re (hm 1 i hi)
    have e₀ : ∑ a ∈ ramaFila U L i, p a = 1 := by
      simpa [Complex.re_sum,p,recorrido] using h₀
    have e₁ : ∑ a ∈ ramaFila U L i, f a = 1 := by
      simpa [Complex.re_sum,f,recorrido,apply_ite Complex.re] using h₁
    refine (sum_le_sum fun a _ => he a).trans ?_
    rw [sum_add_distrib,← mul_sum,← mul_sum,e₀,e₁]
    norm_num

/-- Una única condición de tamaño, independiente de la rama y de J. -/
theorem umbralHija (hs : 1 < s) (hb : 1 ≤ B) (hk : 1 ≤ K)
    (ht : 76800*K^2*B ≤ s) :
    8*(80*K*B/s) ≤ 1 ∧ K*(5*(96*(80*K*B/s))) ≤ 1/2 := by
  have hs' : (0:ℝ) < s := by exact_mod_cast (show 0 < s by omega)
  have hk' : 0 ≤ K := by linarith
  have hb' : 0 ≤ B := by linarith
  constructor
  · rw [← mul_div_assoc,div_le_iff₀ hs']
    nlinarith only [ht,mul_le_mul_of_nonneg_right
      (show K ≤ K^2 by nlinarith) hb',mul_nonneg hk' hb']
  · rw [← mul_div_assoc,← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hs']
    nlinarith only [ht]

/-- Reequilibrado simultáneo en cualquier abierto del tubo contenido
en el disco de radio 2. El único dato adicional de la hija es la
inversa del Jacobiano con el término axial, evaluado ANTES del ajuste. -/
theorem equilibraHija {Y : Atomos} {q : Finset ℕ → ℝ}
    (H : FondoAxial U L P Q s) (hc : U ⊆ catalogo n T)
    (hy : Y ⊆ fibrasFila U L) (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hm : ∀ i ∈ L, ∑ a ∈ Y with i ∈ a, q a = 1)
    (hb : 1 ≤ B) (hf : ∀ a ∈ Y, 1 < a.card → q a ≤ B/s)
    (hj : j ∈ P) (hd : d ∈ ramaFila U L j) (hs : 1 < s)
    (hD : IsOpen D) (hz : ∀ z ∈ D, ‖z‖ ≤ 2) (hK : 1 ≤ K)
    (ht : 76800*K^2*B ≤ s)
    (hA : ∀ i, ∀ k ∈ L \ d, DifferentiableOn ℂ (fun z => A z i k) D)
    (hk : ∀ z ∈ D, ∀ i, ∑ k ∈ L \ d, ‖A z i k‖ ≤ K)
    (hinv : ∀ z ∈ D, ∀ y : Vector, ∀ i ∈ L \ d,
      jacobiano U (L \ d) (P ∩ (L \ d)) (Q ∩ (L \ d)) (s-1)
        (recorrido Y P Q s q) z (aplica (L \ d) (A z) y) i = y i) :
    let x := recorrido Y P Q s q
    ∃ v : ℂ → Vector, (∀ i, DifferentiableOn ℂ (fun z => v z i) D) ∧
      Calibre U (L \ d) x (corrige x v) (fun i z => v z i) ∧
      ∀ z ∈ D, acotado (80*K*B/s) (v z) ∧
        gauge (L \ d) (P ∩ (L \ d)) (Q ∩ (L \ d)) (s-1) (v z) = 0 ∧
        Margen U (L \ d) (corrige x v) z := by
  intro x
  have hm' : ∀ z, Margen U L x z := (equilibrioPadre H hy hq hm hb hf).2.2.1
  have hb' : 0 ≤ B := zero_le_one.trans hb
  have hk' : 0 ≤ K := zero_le_one.trans hK
  have hc' := umbralHija hs hb hK ht
  refine equilibrio (ε:=8*(5*B)/s) (M:=5) (fondoHija H hj hd) (by omega) hD
    (by positivity) (by norm_num) (by positivity) (le_of_eq (by ring)) hc'.1 hc'.2
    (fun _ ha => tamanio hc (mem_filter.mp ha).1) ?_ hA hk ?_ ?_ hinv
  · intro a _ z _
    exact (analiticoRecorrido Y P Q s q a z).differentiableAt.differentiableWithinAt
  · intro z h i hi
    refine le_trans ?_ ((cotasFisicas hq hb hf hm' (hz z h)).2 i (mem_sdiff.mp hi).1)
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact mem_filter.mpr ⟨restriccion U L d (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
    · exact fun _ _ _ => norm_nonneg _
  · intro z h i hi
    exact perdidaHija hc hd hi (hm' z) (by positivity) (cotasFisicas hq hb hf hm' (hz z h)).1

end
end ReinasDoble.Equilibrio
