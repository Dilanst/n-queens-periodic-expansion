import FisicaR6A

/-! Física, segunda parte: de los átomos a los puertos (con los márgenes desaparece la parte lineal) y de los
jets a las series en z. -/
namespace FilasR6.Fis
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasMarca
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

/-! ## Desarrollo de un producto de factores 1 + y -/

section Abstracto
variable {R ι : Type} [CommRing R] [DecidableEq ι]

/-- Los términos de tres o más líneas del producto. -/
def altos (y : ι → R) (e : Finset ι) : R := ∑ T ∈ e.powerset.filter (3 ≤ ·.card), ∏ i ∈ T, y i

theorem dobles (y : ι → R) (e : Finset ι) : (∑ i ∈ e, ∑ j ∈ e, if i = j then 0 else y i * y j) =
    2 * ∑ T ∈ powersetCard 2 e, ∏ i ∈ T, y i := by
  induction e using Finset.induction_on with
  | empty => simp [powersetCard_eq_empty.mpr (show (∅ : Finset ι).card < 2 by simp)]
  | @insert a e ha ih =>
    have hd : Disjoint (powersetCard 2 e) ((powersetCard 1 e).image (insert a)) := by
      refine Finset.disjoint_left.mpr fun T h h' => ?_
      obtain ⟨S,_,rfl⟩ := mem_image.mp h'
      exact ha ((mem_powersetCard.mp h).1 (mem_insert_self _ _))
    have hi : ∀ S ∈ powersetCard 1 e, ∀ T ∈ powersetCard 1 e, insert a S = insert a T → S = T := by
      intro S hS T hT h
      have h1 := fun q => ha ((mem_powersetCard.mp hS).1 q)
      have h2 := fun q => ha ((mem_powersetCard.mp hT).1 q)
      rw [← erase_insert h1,h,erase_insert h2]
    rw [powersetCard_succ_insert ha,sum_union hd,sum_image hi,powersetCard_one,sum_map]
    have h1 : ∀ i ∈ e, (∏ k ∈ insert a ({i} : Finset ι), y k) = y a * y i := fun i hi => by
      have hn : a ∉ ({i} : Finset ι) := fun q => ha (by rwa [mem_singleton.mp q])
      rw [prod_insert hn,prod_singleton]
    have h2 : (∑ j ∈ e, if a = j then 0 else y a * y j) = ∑ i ∈ e, y a * y i :=
      sum_congr rfl fun j hj => if_neg fun q : a = j => ha (by rwa [q])
    have h3 : (∑ i ∈ e, if i = a then 0 else y i * y a) = ∑ i ∈ e, y a * y i :=
      sum_congr rfl fun j hj => (if_neg fun q : j = a => ha (by rwa [← q])).trans (mul_comm _ _)
    simp only [Function.Embedding.coeFn_mk]
    rw [sum_congr rfl h1,sum_insert ha,sum_insert ha,if_pos rfl,h2]
    simp_rw [sum_insert ha]
    rw [sum_add_distrib,h3,ih]
    ring

theorem desarrollo {h : R} (h2 : 2*h = 1) (y : ι → R) (e : Finset ι) :
    ∏ i ∈ e, (1 + y i) - 1 = ∑ i ∈ e, y i +
      h * (∑ i ∈ e, ∑ j ∈ e, if i = j then 0 else y i * y j) + altos y e := by
  have e1 : (∑ T ∈ e.powerset.filter (fun T => ¬ 3 ≤ T.card), ∏ i ∈ T, y i) =
      ∑ j ∈ range 3, ∑ T ∈ powersetCard j e, ∏ i ∈ T, y i := by
    rw [← sum_fiberwise_of_maps_to (g:=card) (t:=range 3)
      (fun T hT => mem_range.mpr (not_le.mp (mem_filter.mp hT).2))]
    refine sum_congr rfl fun j hj => sum_congr ?_ fun _ _ => rfl
    ext T
    have := mem_range.mp hj
    simp only [mem_filter,mem_powerset,mem_powersetCard]
    constructor
    · rintro ⟨⟨h,_⟩,h'⟩; exact ⟨h,h'⟩
    · rintro ⟨h,h'⟩; exact ⟨⟨h,by omega⟩,h'⟩
  rw [prod_one_add,← sum_filter_add_sum_filter_not e.powerset (3 ≤ ·.card),e1,dobles]
  simp only [sum_range_succ,range_zero,sum_empty,powersetCard_zero,sum_singleton,prod_empty,powersetCard_one,
    sum_map,Function.Embedding.coeFn_mk,prod_singleton,altos]
  linear_combination (-(∑ T ∈ powersetCard 2 e, ∏ i ∈ T, y i)) * h2

omit [DecidableEq ι] in
theorem altosImagen {κ : Type} [DecidableEq κ] (y : κ → R) (e : Finset ι) (f : ι → κ) (hf : Set.InjOn f e) :
    altos y (e.image f) = altos (fun i => y (f i)) e := by
  unfold altos
  have hi : ∀ S ∈ e.powerset, ∀ T ∈ e.powerset, S.image f = T.image f → S = T := by
    intro S hS T hT h
    have hs := mem_powerset.mp hS
    have ht := mem_powerset.mp hT
    ext i
    constructor <;> intro hi
    · obtain ⟨j,hj,q⟩ := mem_image.mp (h ▸ mem_image_of_mem f hi)
      exact hf (ht hj) (hs hi) q ▸ hj
    · obtain ⟨j,hj,q⟩ := mem_image.mp (h.symm ▸ mem_image_of_mem f hi)
      exact hf (hs hj) (ht hi) q ▸ hj
  have hp : (e.image f).powerset = e.powerset.image (image f) := by
    ext T
    simp only [mem_powerset,subset_image_iff,mem_image]
  rw [sum_filter,sum_filter,hp,sum_image hi]
  refine sum_congr rfl fun T hT => ?_
  have hT' : Set.InjOn f T := hf.mono (mem_powerset.mp hT)
  rw [card_image_of_injOn hT',prod_image hT']

/-- Los márgenes anulan la parte lineal; los pares forman la entrada cuadrática. -/
theorem junta {h : R} (h2 : 2*h = 1) (I : Finset (Finset ι)) (L : Finset ι) (hI : ∀ e ∈ I, e ⊆ L)
    (m : Finset ι → R) (y : ι → R) (hm : ∀ i ∈ L, ∑ e ∈ I.filter (i ∈ ·), m e = 0) :
    (∑ i ∈ L, ∑ j ∈ L, h * (if i = j then 0 else ∑ e ∈ I.filter (fun e => i ∈ e ∧ j ∈ e), m e) *
      (y i * y j)) + ∑ e ∈ I, m e * altos y e = ∑ e ∈ I, m e * (∏ i ∈ e, (1 + y i) - 1) := by
  have h1 : ∑ e ∈ I, m e * ∑ i ∈ e, y i = 0 := by
    have q : ∀ e ∈ I, m e * ∑ i ∈ e, y i = ∑ i ∈ L, if i ∈ e then m e * y i else 0 := fun e he => by
      rw [mul_sum,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (hI e he)]
    rw [sum_congr rfl q,sum_comm]
    refine sum_eq_zero fun i hi => ?_
    rw [← sum_filter,← sum_mul,hm i hi,zero_mul]
  have h3 : (∑ i ∈ L, ∑ j ∈ L, h * (if i = j then 0 else ∑ e ∈ I.filter (fun e => i ∈ e ∧ j ∈ e), m e) *
      (y i * y j)) = ∑ e ∈ I, m e * (h * ∑ i ∈ e, ∑ j ∈ e, if i = j then 0 else y i * y j) := by
    have q : ∀ e ∈ I, m e * (h * ∑ i ∈ e, ∑ j ∈ e, if i = j then 0 else y i * y j) =
        ∑ i ∈ L, ∑ j ∈ L, if i ∈ e ∧ j ∈ e then m e * (h * if i = j then 0 else y i * y j) else 0 := by
      intro e he
      have ie : L.filter (· ∈ e) = e := by
        rw [filter_mem_eq_inter,inter_eq_right.mpr (hI e he)]
      simp only [mul_sum]
      have q1 : ∀ F : ι → R, ∑ i ∈ e, F i = ∑ i ∈ L, if i ∈ e then F i else 0 := fun F => by
        rw [← sum_filter,ie]
      rw [q1]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ e
      · simp only [hi,true_and,if_true]
        exact q1 _
      · simp [hi]
    rw [sum_congr rfl q,sum_comm (s:=I)]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_comm (s:=I)]
    refine sum_congr rfl fun j _ => ?_
    rw [← sum_filter,← sum_mul]
    split <;> ring
  have q : ∀ e ∈ I, m e * (∏ i ∈ e, (1 + y i) - 1) = m e * ∑ i ∈ e, y i +
      (m e * (h * ∑ i ∈ e, ∑ j ∈ e, if i = j then 0 else y i * y j) + m e * altos y e) := fun e _ => by
    rw [desarrollo h2]; ring
  rw [h3,sum_congr rfl q,sum_add_distrib,h1,zero_add,sum_add_distrib]

/-- Sólo los átomos de tres o más líneas tienen vértice ordinario, y uno solo. -/
theorem sitiosPorAtomo {P : Type} [Fintype P] (I : Finset (Finset ι)) (c : P → Finset ι)
    (hc : ∀ p q, c p ∈ I → c p = c q → p = q) (hs : ∀ e ∈ I, 2 < e.card → ∃ p, c p = e)
    (m : Finset ι → R) (y : ι → R) :
    (∑ p, if c p ∈ I then m (c p) * altos y (c p) else 0) = ∑ e ∈ I, m e * altos y e := by
  rw [← sum_filter,← sum_image (s:=univ.filter (fun p => c p ∈ I)) (g:=c) (f:=fun e => m e * altos y e)
    (fun p hp q _ h => hc p q (mem_filter.mp hp).2 h)]
  refine sum_subset (fun e he => ?_) fun e he hn => ?_
  · obtain ⟨p,hp,rfl⟩ := mem_image.mp he
    exact (mem_filter.mp hp).2
  · by_cases h : 2 < e.card
    · obtain ⟨p,rfl⟩ := hs e he h
      exact absurd (mem_image_of_mem c (mem_filter.mpr ⟨mem_univ _,he⟩)) hn
    · unfold altos
      rw [sum_eq_zero,mul_zero]
      intro T hT
      obtain ⟨h1,h2⟩ := mem_filter.mp hT
      have := card_le_card (mem_powerset.mp h1)
      omega
end Abstracto

/-! ## Series en z con coeficientes escalares -/

abbrev Sz := PowerSeries ℂ
/-- Una serie en z vista con coeficientes de Laurent. -/
def zeta : Sz →+* DosL := PowerSeries.map HahnSeries.C

theorem leeZeta (X : Sz) {c : ℤ} {Y : DosL} (hY : Y ∈ fijas c) (a : ℕ) (g : ℤ) :
    leeL (zeta X * Y) a g = PowerSeries.coeff ℂ a X * leeL Y 0 g := by
  obtain ⟨y,rfl⟩ := hY
  unfold leeL zeta
  rw [PowerSeries.coeff_mul_C,PowerSeries.coeff_map,PowerSeries.coeff_C,if_pos rfl]
  rw [HahnSeries.C_mul_eq_smul,HahnSeries.coeff_smul,smul_eq_mul]

theorem subeSerie {ι : Type} (S : Finset ι) (c : ι → ℂ) (k : ι → ℕ) :
    sube (∑ b ∈ S, fija (c b) * (PowerSeries.X:Dos)^(k b)) =
      zeta (∑ b ∈ S, PowerSeries.C ℂ (c b) * PowerSeries.X^(k b)) := by
  rw [map_sum,map_sum]
  refine sum_congr rfl fun b _ => ?_
  rw [map_mul,map_mul,map_pow,map_pow,show sube (PowerSeries.X:Dos) = PowerSeries.X from PowerSeries.map_X _,
    show zeta (PowerSeries.X:Sz) = PowerSeries.X from PowerSeries.map_X _,
    show sube (fija (c b)) = num (c b) from rfl,numC,show zeta (PowerSeries.C ℂ (c b)) =
      PowerSeries.C Lau (HahnSeries.C (c b)) from PowerSeries.map_C _ _]
  rfl

/-- Desarrollo de Taylor en el origen, con la escala ρ. -/
def ser (ρ : ℝ) (f : ℂ → ℂ) : Sz := PowerSeries.mk fun k => (ρ:ℂ)^k * jet f k

variable {ρ : ℝ} {f h : ℂ → ℂ}

theorem serPor (hf : AnalyticAt ℂ f 0) (hh : AnalyticAt ℂ h 0) :
    ser ρ (fun z => f z * h z) = ser ρ f * ser ρ h := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp only [ser,PowerSeries.coeff_mk]
  rw [jetProducto hf hh,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [show (ρ:ℂ)^k = (ρ:ℂ)^i * (ρ:ℂ)^(k-i) by
    rw [← pow_add]; congr 1; have := mem_range.mp hi; omega]
  ring

theorem serUno : ser ρ (fun _ => 1) = 1 := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero => simp [ser,ReinasExtraccion.jetCero]
  | succ k => simp [ser,jetConstante,PowerSeries.coeff_one]

theorem serSuma {ι : Type} (S : Finset ι) (F : ι → ℂ → ℂ) (hF : ∀ i ∈ S, AnalyticAt ℂ (F i) 0) :
    ser ρ (fun z => ∑ i ∈ S, F i z) = ∑ i ∈ S, ser ρ (F i) := by
  apply PowerSeries.ext
  intro k
  rw [map_sum]
  simp only [ser,PowerSeries.coeff_mk]
  rw [jetFinito S F hF,mul_sum]

theorem serProducto {ι : Type} (S : Finset ι) (F : ι → ℂ → ℂ) (hF : ∀ i ∈ S, AnalyticAt ℂ (F i) 0) :
    ser ρ (fun z => ∏ i ∈ S, F i z) = ∏ i ∈ S, ser ρ (F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using serUno
  | @insert i S hi ih =>
    have ht : ∀ j ∈ S, AnalyticAt ℂ (F j) 0 := fun j hj => hF j (mem_insert_of_mem hj)
    simp_rw [prod_insert hi]
    rw [serPor (hF i (mem_insert_self _ _)) (Finset.analyticAt_prod (f:=F) S ht),ih ht]

/-- Exponencial truncada de una serie sin término constante. -/
def expo (B : ℕ) (X : Sz) : Sz := ∑ n ∈ range (B+1), PowerSeries.C ℂ ((n.factorial:ℂ)⁻¹) * X^n

theorem derivaSer (hf : AnalyticAt ℂ f 0) : PowerSeries.derivative ℂ (ser ρ f) =
    PowerSeries.C ℂ (ρ:ℂ) * ser ρ (deriv f) := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_derivative,PowerSeries.coeff_C_mul]
  simp only [ser,PowerSeries.coeff_mk]
  rw [jetDeriv hf]
  ring

theorem derivaExpo (B : ℕ) (X : Sz) : PowerSeries.derivative ℂ (expo (B+1) X) =
    PowerSeries.derivative ℂ X * expo B X := by
  unfold expo
  rw [sum_range_succ',map_add,map_sum,mul_sum]
  have e : PowerSeries.derivative ℂ (PowerSeries.C ℂ (((0:ℕ).factorial:ℂ)⁻¹) * X^0) = 0 := by
    rw [pow_zero,mul_one]; exact PowerSeries.derivativeFun_C _
  rw [e,add_zero]
  refine sum_congr rfl fun n _ => ?_
  rw [← PowerSeries.smul_eq_C_mul,(PowerSeries.derivative ℂ).map_smul,Derivation.leibniz_pow,
    ← PowerSeries.smul_eq_C_mul]
  have hn : ((n+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [Nat.add_sub_cancel,smul_eq_mul,Nat.factorial_succ,← Nat.cast_smul_eq_nsmul ℂ,smul_smul,
    Nat.cast_mul,mul_inv_rev,mul_assoc,inv_mul_cancel₀ hn,mul_one,mul_smul_comm,mul_comm (X^n)]

/-- La serie de exp f es la exponencial de la serie, por la ecuación diferencial. -/
theorem serExp (hf : AnalyticAt ℂ f 0) (h0 : f 0 = 0) (B : ℕ) : ∀ a ≤ B,
    PowerSeries.coeff ℂ a (ser ρ (fun z => Complex.exp (f z))) =
      PowerSeries.coeff ℂ a (expo B (ser ρ f)) := by
  have he : AnalyticAt ℂ (fun z => Complex.exp (f z)) 0 := hf.cexp
  have hd : PowerSeries.derivative ℂ (ser ρ (fun z => Complex.exp (f z))) =
      PowerSeries.derivative ℂ (ser ρ f) * ser ρ (fun z => Complex.exp (f z)) := by
    have e : deriv (fun z => Complex.exp (f z)) =ᶠ[nhds 0] fun z => deriv f z * Complex.exp (f z) := by
      filter_upwards [hf.eventually_analyticAt] with z hz
      exact hz.differentiableAt.hasDerivAt.cexp.deriv.trans (mul_comm _ _)
    rw [derivaSer he,derivaSer hf,mul_assoc,← serPor hf.deriv he]
    congr 1
    apply PowerSeries.ext
    intro k
    simp only [ser,PowerSeries.coeff_mk]
    rw [jetCongr e]
  have hz : PowerSeries.constantCoeff ℂ (ser ρ f) = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
    simp [ser,ReinasExtraccion.jetCero,h0]
  have h1 (B : ℕ) : PowerSeries.coeff ℂ 0 (ser ρ (fun z => Complex.exp (f z))) =
      PowerSeries.coeff ℂ 0 (expo B (ser ρ f)) := by
    unfold expo
    rw [sum_range_succ',map_add,map_sum,sum_eq_zero fun n _ => by simp [hz]]
    simp [ser,ReinasExtraccion.jetCero,h0]
  induction B with
  | zero =>
    intro a ha
    rw [Nat.le_zero.mp ha]
    exact h1 0
  | succ B ih =>
    intro a ha
    cases a with
    | zero => exact h1 _
    | succ b =>
      have e1 := congrArg (PowerSeries.coeff ℂ b) hd
      have e2 := congrArg (PowerSeries.coeff ℂ b) (derivaExpo B (ser ρ f))
      rw [PowerSeries.coeff_derivative,PowerSeries.coeff_mul] at e1 e2
      have hb : ((b:ℂ)+1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero b
      apply mul_right_cancel₀ hb
      rw [e1,e2]
      refine sum_congr rfl fun p hp => ?_
      rw [ih p.2 (by have := mem_antidiagonal.mp hp; omega)]

/-! ## La masa de los átomos y su pieza -/

/-- La parte creciente del peso de un átomo, en la escala del motor y hasta el orden N. -/
def mu (r : ℝ) (N : ℕ) (x : Finset ℕ → ℂ → ℂ) (e : Finset ℕ) : Sz :=
  ∑ k ∈ range N, PowerSeries.C ℂ (escalon (2*r) (x e) k) * PowerSeries.X^(k+1)

section Atomos
variable {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {r : ℝ} {N : ℕ} {s : ℕ}

theorem muCero (e : Finset ℕ) : PowerSeries.coeff ℂ 0 (mu r N x e) = 0 := by
  unfold mu
  rw [map_sum]
  exact sum_eq_zero fun k _ => by rw [PowerSeries.coeff_C_mul_X_pow,if_neg (by omega)]

theorem muSig (e : Finset ℕ) (j : ℕ) : PowerSeries.coeff ℂ (j+1) (mu r N x e) =
    if j < N then escalon (2*r) (x e) j else 0 := by
  unfold mu
  rw [map_sum]
  simp only [PowerSeries.coeff_C_mul_X_pow,Nat.add_right_cancel_iff,sum_ite_eq,mem_range]

theorem muDivide (e : Finset ℕ) : (PowerSeries.X:Sz) ∣ mu r N x e := by
  rw [PowerSeries.X_dvd_iff,← PowerSeries.coeff_zero_eq_constantCoeff_apply,muCero]

/-- Con los márgenes, la suma de los átomos que pasan por una línea no crece. -/
theorem muMargen (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0)
    (hm : ∀ᶠ z in nhds (0:ℂ), ReinasMetas.Exterior.Margen U L x z) {i : ℕ} (hi : i ∈ L) :
    ∑ e ∈ (fibrasFila U L).filter (i ∈ ·), mu r N x e = 0 := by
  apply PowerSeries.ext
  intro k
  rw [map_sum,map_zero]
  cases k with
  | zero => exact sum_eq_zero fun e _ => muCero e
  | succ j =>
    simp only [muSig]
    split
    · unfold escalon
      have h := jetFinito ((fibrasFila U L).filter (i ∈ ·)) x
        (fun e he => hx e (mem_filter.mp (mem_filter.mp he).1).1) (j+1)
      rw [← mul_sum,← h,jetCongr (g:=fun _ => 1),jetConstante,mul_zero]
      filter_upwards [hm] with z hz
      exact hz i hi
    · exact sum_const_zero

theorem serCentro {e : Finset ℕ} (he : AnalyticAt ℂ (x e) 0) {a : ℕ} (ha : a ≤ N) :
    (PowerSeries.X:Sz)^(a+1) ∣ ser (2*r) (fun z => x e z - x e 0) - mu r N x e := by
  refine PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_
  rw [map_sub]
  cases k with
  | zero => simp [muCero,ser,ReinasExtraccion.jetCero]
  | succ j =>
    rw [muSig,if_pos (by omega),escalon]
    simp only [ser,PowerSeries.coeff_mk]
    rw [jetCentrado he,sub_self]

theorem expoPor {Q : Type} [CommRing Q] (q : Sz →+* Q) (B : ℕ) {X Y : Sz} (h : q X = q Y) :
    q (expo B X) = q (expo B Y) := by
  unfold expo
  simp only [map_sum,map_mul,map_pow,h]

/-- La pieza de un soporte es un coeficiente de productos de átomos por la exponencial de la acción. -/
theorem piezaMu (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (hf : ∀ e ∈ U, ¬ e ⊆ L → x e = fun _ => 0)
    {Y : Atomos} (hY : Y ⊆ fibrasFila U L) {a B : ℕ} (ha : a ≤ N) (hb : a ≤ B) :
    ((2*r)^a) • jet (pieza (accion U x) x Y) a = PowerSeries.coeff ℂ a
      ((∏ e ∈ Y, mu r N x e) * expo B (-∑ e ∈ fibrasFila U L, mu r N x e)) := by
  let q := Ideal.Quotient.mk (Ideal.span {(PowerSeries.X:Sz)^(a+1)})
  have hq {X Z : Sz} : q X = q Z ↔ (PowerSeries.X:Sz)^(a+1) ∣ X - Z := by
    rw [Ideal.Quotient.eq,Ideal.mem_span_singleton]
  have lee {X Z : Sz} (h : q X = q Z) : PowerSeries.coeff ℂ a X = PowerSeries.coeff ℂ a Z := by
    have := PowerSeries.X_pow_dvd_iff.mp (hq.mp h) a (Nat.lt_succ_self a)
    rwa [map_sub,sub_eq_zero] at this
  have hI : ∀ e ∈ fibrasFila U L, AnalyticAt ℂ (x e) 0 := fun e he => hx e (mem_filter.mp he).1
  have hD : ∀ e ∈ fibrasFila U L, AnalyticAt ℂ (fun z => x e z - x e 0) 0 :=
    fun e he => (hI e he).sub analyticAt_const
  have hc : ∀ e ∈ fibrasFila U L, q (ser (2*r) (fun z => x e z - x e 0)) = q (mu r N x e) :=
    fun e he => hq.mpr (serCentro (hI e he) ha)
  let F : ℂ → ℂ := fun z => accion U x 0 - accion U x z
  have eF : F = fun z => ∑ e ∈ fibrasFila U L, (-1) * (x e z - x e 0) := by
    funext z
    have e1 (z : ℂ) : accion U x z = ∑ e ∈ fibrasFila U L, x e z := by
      refine (sum_subset (filter_subset _ _) fun e he hn => ?_).symm
      rw [hf e he fun h => hn (mem_filter.mpr ⟨he,h⟩)]
    simp only [F]
    rw [e1,e1,← sum_sub_distrib]
    exact sum_congr rfl fun e _ => by ring
  have aF : AnalyticAt ℂ F 0 := by
    rw [eF]; exact Finset.analyticAt_sum (f:=fun e z => (-1) * (x e z - x e 0)) _
      fun e he => analyticAt_const.mul (hD e he)
  have sF : q (ser (2*r) F) = q (-∑ e ∈ fibrasFila U L, mu r N x e) := by
    rw [eF,serSuma _ (fun e z => (-1) * (x e z - x e 0)) fun e he => analyticAt_const.mul (hD e he),
      map_sum,map_neg,map_sum,← sum_neg_distrib]
    refine sum_congr rfl fun e he => ?_
    rw [← hc e he,← map_neg]
    apply congrArg
    apply PowerSeries.ext
    intro k
    simp only [ser,PowerSeries.coeff_mk,map_neg]
    rw [jetEscala _ (hD e he)]
    ring
  have hP : AnalyticAt ℂ (cambio x Y) 0 := cambioAnalitico fun e he => hI e (hY he)
  have e0 : ((2*r)^a) • jet (pieza (accion U x) x Y) a =
      PowerSeries.coeff ℂ a (ser (2*r) (pieza (accion U x) x Y)) := by
    simp only [ser,PowerSeries.coeff_mk,Complex.real_smul]
    push_cast; rfl
  have e1 : ser (2*r) (pieza (accion U x) x Y) =
      (∏ e ∈ Y, ser (2*r) (fun z => x e z - x e 0)) * ser (2*r) (fun z => Complex.exp (F z)) := by
    rw [← serProducto Y (fun e z => x e z - x e 0) fun e he => hD e (hY he)]
    exact serPor hP aF.cexp
  rw [e0,e1]
  apply lee
  rw [map_mul,map_mul,map_prod,map_prod]
  refine congrArg₂ (·*·) (prod_congr rfl fun e he => hc e (hY he)) ?_
  rw [← expoPor q B sF]
  refine hq.mpr (PowerSeries.X_pow_dvd_iff.mpr fun k hk => ?_)
  rw [map_sub,serExp aF (by simp [F]) B k (by omega),sub_self]

/-- La masa física, con marca o sin ella, como suma sobre los soportes. -/
theorem masaSuma (H : FondoAxial U L R C s) (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (m : Bool)
    (a g : ℕ) : ReinasC2Pesos.Formula.masa (ReinasC2Pesos.Comun.tabla U L R x r) m a g =
      ∑ Y ∈ (fibrasFila U L).powerset, (if cabe U L Y then
        ReinasC2Pesos.Formula.escalar m (cuentaFila R Y) g else 0) *
          (((2*r)^a) • jet (pieza (accion U x) x Y) a) := by
  have hp : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hx
  unfold ReinasC2Pesos.Formula.masa ReinasC2Pesos.Comun.tabla bruta
  simp only [mul_sum]
  rw [sum_comm (s:=range (a+1))]
  have hsub : (fibrasFila U L).powerset ⊆ U.powerset := powerset_mono.mpr (filter_subset _ _)
  symm
  refine Eq.trans ?_ (sum_subset hsub ?_)
  · refine sum_congr rfl fun Y hy => ?_
    by_cases hc : cabe U L Y
    · rw [if_pos hc]
      by_cases hk : cuentaFila R Y ≤ a
      · rw [sum_eq_single_of_mem (cuentaFila R Y) (mem_range.mpr (Nat.lt_succ_of_le hk)),
          if_pos ⟨hc,rfl⟩]
        intro j _ hj
        rw [if_neg (fun h => hj h.2.symm),mul_zero]
      · have hlt := (lt_of_not_ge hk).trans_le (cuentaPar H (seleccionCabe hc)).2
        rw [anulaPieza hp (fun e he => hx e (mem_powerset.mp (hsub hy) he)) a hlt]
        simp
    · simp [hc]
  · intro Y _ hY
    have he : ¬cabe U L Y := fun h => hY (mem_powerset.mpr (seleccionCabe h).1)
    simp [he]
end Atomos

end
end FilasR6.Fis
