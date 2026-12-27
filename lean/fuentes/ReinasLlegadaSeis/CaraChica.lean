import ReinasLlegadaSeis.CaraChicaC

/-!
# L5 · Caras pequeñas

`ccLey : LeyCaraChica`. Con γ₁ = (1−σ)/2, K = `ccCte C σ`, ε = γ₁/(256 K²) y η = ε/(3C), todo estado
alcanzable con |Y| ≤ ηs tiene masas equilibradas a distancia O(ε) de la masa de partida. Constantes de la ley:
B = 2C y γ = (1−σ)/4.
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasC2Fisica
open ReinasRefina (ejesF ejesC)
open Cara (celda oblicuas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

/-- Forma cuadrática de un Gram con una corrección de rango uno. -/
theorem ccCuad {ι κ : Type} [Fintype ι] (I : Finset κ) (q : κ → ℝ) (c : κ → ι → ℝ) (τ y : ι → ℝ) (d : ℝ) :
    ∑ j, (∑ i, y i*(∑ a ∈ I, q a*(c a i*c a j) + τ i*τ j/d))*y j =
      ∑ a ∈ I, q a*(∑ i, c a i*y i)^2 + (∑ i, τ i*y i)^2/d := by
  have h1 : ∀ i j, y i*(∑ a ∈ I, q a*(c a i*c a j) + τ i*τ j/d)*y j =
      ∑ a ∈ I, q a*((c a i*y i)*(c a j*y j)) + (τ i*y i)*(τ j*y j)/d := by
    intro i j
    rw [mul_add,add_mul,mul_sum,sum_mul]
    congr 1
    · exact sum_congr rfl fun a _ => by ring
    · ring
  simp only [sum_mul,h1,sum_add_distrib]
  congr 1
  · rw [sum_congr rfl fun j _ => sum_comm,sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sq,sum_mul_sum,mul_sum,sum_comm]
    exact sum_congr rfl fun i _ => by rw [mul_sum]
  · rw [sq,sum_mul_sum,sum_div,sum_comm]
    exact sum_congr rfl fun i _ => by rw [sum_div]

section Estado
variable {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {Y : Finset (Fin s)}
  {D : Finset ℕ} {T : Finset (Fin n)} {C σ ε : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}

/-- Desplazamiento de equilibrio de un estado. -/
theorem ccDesplaza (hR : Function.Injective R) (hG : Function.Injective G) (hσ : σ < 1)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (h : Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) D T)
    (hm : 0 < talla n D) (hε0 : 0 ≤ ε) (hε : 3*Y.card*(C/s) ≤ ε) (h1 : 2*ε ≤ (1-σ)/2)
    (h2 : 8*ccK₂ C σ*ε ≤ 1/2) (h3 : ε ≤ 1/2) (hK : 1 ≤ ccCte C σ) (h4 : 128*(ccCte C σ)^2*ε ≤ 1/2) :
    ∃ x : D → ℝ, ‖x‖ ≤ 2*ccCte C σ*ε ∧ ∀ k : D, ∑ a ∈ fibrasFila (catalogoCara R G) D,
      ccP R G A Y u v a * (if k.1 ∈ a then 1 else 0) *
        Real.exp (∑ l : D, (if l.1 ∈ a then 1 else 0) * x l) + ccProy n D x k = 1 := by
  have hI := ccPartida hR hG he h hε
  obtain ⟨hD,_⟩ := ccTallas hR hG h
  have hfuera : ∀ a, a ∉ Cara.atomos R G A Y → ccP R G A Y u v a = 0 := fun a => ccPFuera
  refine ccNewton (fibrasFila (catalogoCara R G) D) (fun a (k : D) => if k.1 ∈ a then 1 else 0)
    (ccP R G A Y u v) (ccProy n D) hK hε0 h4 (fun a _ => ccPos a) (fun a k => ?_) (fun a ha => ?_)
    (fun k => ?_) (ccInversa hR hG hσ he h hm hε0 hε h1 h2 h3)
  · simp only
    split_ifs <;> norm_num
  · have e1 : ∑ k : D, (if k.1 ∈ a then (1:ℝ) else 0) = ((D.filter (· ∈ a)).card : ℝ) := by
      rw [sum_coe_sort D fun k => if k ∈ a then (1:ℝ) else 0,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    rw [e1]
    have e2 : (D.filter (· ∈ a)).card ≤ a.card := card_le_card fun k hk => (mem_filter.mp hk).2
    exact_mod_cast e2.trans (ReinasDoble.Equilibrio.tamanio (Subset.refl _) (mem_filter.mp ha).1)
  · have e1 : ∑ a ∈ fibrasFila (catalogoCara R G) D, ccP R G A Y u v a * (if k.1 ∈ a then 1 else 0) =
        ∑ a ∈ fibrasFila (catalogoCara R G) D, ccP R G A Y u v a * ((if k.1 ∈ a then 1 else 0) * 1) := by
      simp only [mul_one]
    rw [e1]
    rcases ccCasos hD k with ⟨i,hi,hk⟩|⟨j,hj,hk⟩|hk
    · rw [hk,ccFila hR hG _ (fun _ => 1) hfuera]
      simp only [mul_one]
      rw [abs_le]
      constructor <;> linarith [hI.fila i hi,hI.fila' i]
    · rw [hk,ccColumna hR hG _ (fun _ => 1) hfuera]
      simp only [mul_one]
      rw [abs_le]
      constructor <;> linarith [hI.col j hj,hI.col' j]
    · rw [ccOblicua hR hG _ (fun _ => 1) hfuera hk,ccPUno (ccEnO.mp hk).1]
      simp only [mul_one,add_sub_cancel_left]
      rw [abs_of_nonneg]
      · exact hI.carga k
      · refine sum_nonneg fun i _ => sum_nonneg fun j _ => ?_
        split_ifs
        exacts [(hI.valor i j).1,le_rfl]

/-- Masas del estado con desplazamiento φ. -/
def ccQ (R G : Fin s → Fin n) (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) (u v : Fin s → ℝ)
    (D : Finset ℕ) (φ : ℕ → ℝ) (a : Finset ℕ) : ℝ :=
  if a ∈ fibrasFila (catalogoCara R G) D then ccP R G A Y u v a * Real.exp (∑ k ∈ a, φ k) else 0

theorem ccQFuera {φ : ℕ → ℝ} {a : Finset ℕ} (h : a ∉ Cara.atomos R G A Y) : ccQ R G A Y u v D φ a = 0 := by
  unfold ccQ
  split_ifs
  · rw [ccPFuera h,zero_mul]
  · rfl

theorem ccQN (φ : ℕ → ℝ) (i j : Fin s) : ccN R G A Y D (ccQ R G A Y u v D φ) i j =
    ccN R G A Y D (ccP R G A Y u v) i j * Real.exp (ccX R φ i + ccW G φ j + ccOm R G Y φ i j) := by
  unfold ccN
  split_ifs with h
  · have hm : celda R G Y i j ∈ fibrasFila (catalogoCara R G) D :=
      mem_filter.mpr ⟨incluye ((Cara.enAtomo _).mpr (.inl ⟨i,j,h.1,rfl⟩)),h.2⟩
    rw [ccQ,if_pos hm,ccLee]
    rfl
  · rw [zero_mul]

/-- Los márgenes son exactos y el modo axial se anula. -/
theorem ccMargenes (hR : Function.Injective R) (hG : Function.Injective G)
    (h : Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) D T)
    (hm : 0 < talla n D) {x : D → ℝ}
    (hx : ∀ k : D, ∑ a ∈ fibrasFila (catalogoCara R G) D, ccP R G A Y u v a * (if k.1 ∈ a then 1 else 0) *
      Real.exp (∑ l : D, (if l.1 ∈ a then 1 else 0) * x l) + ccProy n D x k = 1) :
    let q := ccQ R G A Y u v D (ccExt D x)
    let N := ccN R G A Y D q
    (∀ i ∈ ccF R D, ∑ j, N i j = 1) ∧ (∀ j ∈ ccE G D, ∑ i, N i j = 1) ∧
      (∀ k ∈ ccO n D, q {k} + ∑ i, ∑ j, (if k ∈ ccK R G Y i j then N i j else 0) = 1) ∧
      ∀ k ∈ D, ∑ a ∈ ramaFila (catalogoCara R G) D k, q a = 1 := by
  intro q N
  obtain ⟨hD,hF,hE,_⟩ := ccTallas hR hG h
  let δ := ccDelta (talla n D) (ccX R (ccExt D x)) (ccW G (ccExt D x))
  have hq : ∀ a, a ∉ Cara.atomos R G A Y → q a = 0 := fun a => ccQFuera
  have key (k : ℕ) (hk : k ∈ D) : ∑ a ∈ fibrasFila (catalogoCara R G) D, q a * ((if k ∈ a then 1 else 0) * 1) +
      ccSigno n D k * δ = 1 := by
    refine Eq.trans ?_ (hx ⟨k,hk⟩)
    rw [ccProyLee hR hG hD]
    congr 1
    refine sum_congr rfl fun a ha => ?_
    rw [ccExtSuma x (mem_filter.mp ha).2]
    simp only [q,ccQ,if_pos ha]
    ring
  have kF (i) (hi : i ∈ ccF R D) : ∑ j, N i j + δ = 1 := by
    have := key _ (ccEnF.mp hi)
    rw [ccFila hR hG _ (fun _ => 1) hq,ccSignoFila (ccEnF.mp hi)] at this
    simpa only [mul_one,one_mul] using this
  have kE (j) (hj : j ∈ ccE G D) : ∑ i, N i j - δ = 1 := by
    have := key _ (ccEnE.mp hj)
    rw [ccColumna hR hG _ (fun _ => 1) hq,ccSignoCol (ccEnE.mp hj)] at this
    simpa only [mul_one,neg_one_mul,← sub_eq_add_neg] using this
  have hNF (i) (hi : i ∉ ccF R D) (j) : N i j = 0 := if_neg fun hv => hi (ccEnF.mpr
    (hv.2 (by rw [ccCelda]; exact mem_insert_self _ _)))
  have hNE (j) (hj : j ∉ ccE G D) (i) : N i j = 0 := if_neg fun hv => hj (ccEnE.mpr
    (hv.2 (by rw [ccCelda]; exact mem_insert_of_mem (mem_insert_self _ _))))
  have hδ : δ = 0 := by
    have s1 : ∑ i, ∑ j, N i j + talla n D*δ = talla n D := by
      have e1 : ∑ i, ∑ j, N i j = ∑ i ∈ ccF R D, ∑ j, N i j :=
        (sum_subset (subset_univ _) fun i _ hi => sum_eq_zero fun j _ => hNF i hi j).symm
      have e2 := sum_congr (rfl : ccF R D = ccF R D) kF
      rw [sum_add_distrib,sum_const,sum_const,hF,nsmul_eq_mul,nsmul_eq_mul,mul_one] at e2
      rw [e1,e2]
    have s2 : ∑ i, ∑ j, N i j - talla n D*δ = talla n D := by
      have e1 : ∑ i, ∑ j, N i j = ∑ j ∈ ccE G D, ∑ i, N i j := by
        rw [sum_comm]
        exact (sum_subset (subset_univ _) fun j _ hj => sum_eq_zero fun i _ => hNE j hj i).symm
      have e2 := sum_congr (rfl : ccE G D = ccE G D) kE
      rw [sum_sub_distrib,sum_const,sum_const,hE,nsmul_eq_mul,nsmul_eq_mul,mul_one] at e2
      rw [e1,e2]
    have hm' : (0:ℝ) < talla n D := by exact_mod_cast hm
    have : (talla n D:ℝ)*δ = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left hm'.ne'
  refine ⟨fun i hi => by have := kF i hi; rwa [hδ,add_zero] at this,
    fun j hj => by have := kE j hj; rwa [hδ,sub_zero] at this,fun k hk => ?_,fun k hk => ?_⟩
  · have := key k (ccEnO.mp hk).2
    rw [hδ,mul_zero,add_zero,ccOblicua hR hG _ (fun _ => 1) hq hk] at this
    simpa only [mul_one] using this
  · have := key k hk
    rw [hδ,mul_zero,add_zero] at this
    rw [← this,ramaFila,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    split_ifs <;> simp

/-- Forma cuadrática real del Gram de un estado, leída en las casillas. -/
theorem ccGram (hR : Function.Injective R) (hG : Function.Injective G) (hD : D ⊆ Cara.lineas R G)
    {q : Finset ℕ → ℝ} (hq : ∀ a, a ∉ Cara.atomos R G A Y → q a = 0) {γ : ℝ}
    (hg : ∀ ψ : ℕ → ℝ, (∀ k, k ∉ D → ψ k = 0) →
      γ*(∑ i, ccX R ψ i^2 + ∑ j, ccW G ψ j^2 + ∑ k ∈ ccO n D, ψ k^2) ≤
        ∑ i, ∑ j, ccN R G A Y D q i j*(ccX R ψ i+ccW G ψ j+∑ k ∈ ccK R G Y i j, ψ k)^2 +
          ∑ k ∈ ccO n D, q {k}*ψ k^2 + (∑ i, ccX R ψ i - ∑ j, ccW G ψ j)^2/(2*talla n D)) :
    ReinasFirmada.Coerciva (ReinasDoble.Equilibrio.gramAxial (catalogoCara R G) D (ejesF n D) (ejesC n D)
      (talla n D) (fun a _ => (q a : ℂ)) 0) γ := by
  let c := fun (a : Finset ℕ) (k : D) => if k.1 ∈ a then (1:ℝ) else 0
  refine ReinasFirmada.coercivaReal (Matrix.of fun k l : D => ∑ a ∈ fibrasFila (catalogoCara R G) D,
    q a*(c a k*c a l) + ccSigno n D k*ccSigno n D l/(2*talla n D)) ?_ ?_
  · intro k l
    have hs (k : ℕ) : ReinasDoble.Equilibrio.signo (ejesF n D) (ejesC n D) k = (ccSigno n D k : ℂ) := by
      unfold ReinasDoble.Equilibrio.signo ccSigno
      split_ifs <;> simp
    simp only [ReinasDoble.Equilibrio.gramAxial,ReinasDoble.Equilibrio.entrada,Matrix.of_apply,hs]
    push_cast
    congr 1
    rw [ramaFila,sum_filter]
    refine sum_congr rfl fun a _ => ?_
    simp only [c]
    split_ifs <;> simp
  · intro y
    let ψ := ccExt D y
    have hψ : ∀ k, k ∉ D → ψ k = 0 := fun k h => ccExtFuera y h
    have h1 : ∑ j, (y j)^2 = ∑ i, ccX R ψ i^2 + ∑ j, ccW G ψ j^2 + ∑ k ∈ ccO n D, ψ k^2 := by
      have e1 : ∑ j, (y j)^2 = ∑ k ∈ D, ψ k^2 := by
        rw [← sum_coe_sort D]
        refine sum_congr rfl fun k _ => ?_
        change (y k)^2 = (ccExt D y k.1)^2
        rw [ccExtDentro]
      rw [e1,ccLineas hR hG hD]
      congr 2
      · exact sum_subset (subset_univ _) fun i _ hi => by
          rw [hψ _ fun h => hi (ccEnF.mpr h)]; norm_num
      · exact sum_subset (subset_univ _) fun j _ hj => by
          rw [hψ _ fun h => hj (ccEnE.mpr h)]; norm_num
    have h2 : ∑ k : D, ccSigno n D k*y k = ∑ i, ccX R ψ i - ∑ j, ccW G ψ j := by
      rw [← ccSignoSuma hR hG hD hψ,← sum_coe_sort D]
      exact sum_congr rfl fun k _ => by rw [show ψ k.1 = y k from ccExtDentro y k]
    have h3 : ∑ a ∈ fibrasFila (catalogoCara R G) D, q a*(∑ k : D, c a k*y k)^2 =
        ∑ i, ∑ j, ccN R G A Y D q i j*(ccX R ψ i+ccW G ψ j+∑ k ∈ ccK R G Y i j, ψ k)^2 +
          ∑ k ∈ ccO n D, q {k}*ψ k^2 := by
      have e1 : ∑ a ∈ fibrasFila (catalogoCara R G) D, q a*(∑ k : D, c a k*y k)^2 =
          ∑ a ∈ fibrasFila (catalogoCara R G) D, q a*(∑ k ∈ a, ψ k)^2 :=
        sum_congr rfl fun a ha => by rw [ccExtSuma y (mem_filter.mp ha).2]
      rw [e1,ccSuma hR hG q (fun a => (∑ k ∈ a, ψ k)^2) hq]
      simp only [ccLee,sum_singleton]
      rfl
    have h4 := ccCuad (fibrasFila (catalogoCara R G) D) q c (fun k : D => ccSigno n D k) y (2*talla n D)
    rw [h2,h3] at h4
    rw [h1]
    refine (hg ψ hψ).trans (le_of_eq (h4.symm.trans ?_))
    rfl

theorem ccEstado (hR : Function.Injective R) (hG : Function.Injective G) (hσ : σ < 1)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (h : Alcance (Cara.atomos R G A Y) (fun _ => 1) (Cara.lineas R G) (Y.image R) D T)
    (hm : 0 < talla n D) (hε0 : 0 ≤ ε) (hε : 3*Y.card*(C/s) ≤ ε) (hK : 1 ≤ ccCte C σ)
    (h1 : 17*(ccCte C σ*ε) ≤ (1-σ)/2) (h4 : 128*(ccCte C σ)^2*ε ≤ 1/2) (h5 : 0 ≤ σ) :
    ∃ q, Masas (catalogoCara R G) (pesoCara R G A Y) D q ∧
      CotasMasas n (catalogoCara R G) D (2*C) ((1-σ)/4) q := by
  let K := ccCte C σ
  have hKε : ε ≤ K*ε := le_mul_of_one_le_left hε0 hK
  have hK₂ : ccK₂ C σ ≤ K := by change ccK₂ C σ ≤ 6*ccK₂ C σ; change 1 ≤ 6*ccK₂ C σ at hK; linarith
  have hr0 : 0 ≤ K*ε := by positivity
  have hrq : K*ε ≤ 1/256 := by
    have : K*ε ≤ K^2*ε := mul_le_mul_of_nonneg_right (by nlinarith) hε0
    linarith
  obtain ⟨x,hx,hex⟩ := ccDesplaza hR hG hσ he h hm hε0 hε (by linarith)
    (by nlinarith [mul_le_mul_of_nonneg_right hK₂ hε0]) (by linarith) hK h4
  obtain ⟨mF,mE,mO,mD⟩ := ccMargenes hR hG h hm hex
  let φ := ccExt D x
  let q := ccQ R G A Y u v D φ
  let N := ccN R G A Y D q
  let N₀ := ccN R G A Y D (ccP R G A Y u v)
  obtain ⟨hD,hF,hE,_,hms,_⟩ := ccTallas hR hG h
  have hI := ccPartida hR hG he h hε
  have hDat := ReinasFisica.Fisico.deClase he hσ
  have hs : (0:ℝ) < s := by exact_mod_cast he.1.tam
  have hC0 := zero_le_one.trans he.1.uno
  have hCs : 0 ≤ C/s := div_nonneg hC0 hs.le
  have hq : ∀ a, a ∉ Cara.atomos R G A Y → q a = 0 := fun a => ccQFuera
  have hsum (i j) : |ccX R φ i + ccW G φ j + ccOm R G Y φ i j| ≤ 8*(K*ε) := by
    have a1 := abs_add_three (ccX R φ i) (ccW G φ j) (ccOm R G Y φ i j)
    have a2 : |ccX R φ i| ≤ ‖x‖ := ccExtCota x _
    have a3 : |ccW G φ j| ≤ ‖x‖ := ccExtCota x _
    have a4 : |ccOm R G Y φ i j| ≤ 2*‖x‖ := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun k _ => ccExtCota x k).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast ccDos i j) (norm_nonneg _)
    change ‖x‖ ≤ 2*K*ε at hx
    linarith
  have hexp (i j) : |Real.exp (ccX R φ i + ccW G φ j + ccOm R G Y φ i j) - 1| ≤ 16*(K*ε) := by
    have a1 := hsum i j
    have a2 := Real.abs_exp_sub_one_le (a1.trans (by linarith))
    linarith
  have hNq (i j) : N i j = N₀ i j * Real.exp (ccX R φ i + ccW G φ j + ccOm R G Y φ i j) := ccQN φ i j
  have hN (i j) : 0 ≤ N i j ∧ N i j ≤ 2*(C/s) := by
    obtain ⟨b1,b2⟩ := hI.valor i j
    have a1 := (abs_le.mp (hexp i j)).2
    have a2 := Real.exp_pos (ccX R φ i + ccW G φ j + ccOm R G Y φ i j)
    rw [hNq]
    refine ⟨mul_nonneg b1 a2.le,?_⟩
    calc _ ≤ C/s*2 := mul_le_mul b2 (by linarith) a2.le hCs
      _ = _ := mul_comm _ _
  have hdif (i j) : |N i j - M i j| ≤ N₀ i j*(16*(K*ε)) + |N₀ i j - M i j| := by
    have e1 : N i j - M i j = N₀ i j*(Real.exp (ccX R φ i + ccW G φ j + ccOm R G Y φ i j) - 1) +
        (N₀ i j - M i j) := by rw [hNq]; ring
    rw [e1]
    refine (abs_add _ _).trans (add_le_add ?_ le_rfl)
    rw [abs_mul,abs_of_nonneg (hI.valor i j).1]
    exact mul_le_mul_of_nonneg_left (hexp i j) (hI.valor i j).1
  have cF : ∀ i ∈ ccF R D, ∑ j ∈ ccE G D, |N i j - M i j| ≤ 17*(K*ε) := by
    intro i hi
    refine (sum_le_sum fun j _ => hdif i j).trans ?_
    rw [sum_add_distrib,← sum_mul]
    have a1 : ∑ j ∈ ccE G D, N₀ i j ≤ 1 :=
      (sum_le_univ_sum_of_nonneg fun j => (hI.valor i j).1).trans (hI.fila' i)
    have a2 := hI.cercaF i hi
    have a3 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ 16*(K*ε))
    change (∑ j ∈ ccE G D, N₀ i j)*(16*(K*ε)) + ∑ j ∈ ccE G D, |N₀ i j - M i j| ≤ _
    change ∑ j ∈ ccE G D, |N₀ i j - M i j| ≤ ε at a2
    linarith
  have cE : ∀ j ∈ ccE G D, ∑ i ∈ ccF R D, |N i j - M i j| ≤ 17*(K*ε) := by
    intro j hj
    refine (sum_le_sum fun i _ => hdif i j).trans ?_
    rw [sum_add_distrib,← sum_mul]
    have a1 : ∑ i ∈ ccF R D, N₀ i j ≤ 1 :=
      (sum_le_univ_sum_of_nonneg fun i => (hI.valor i j).1).trans (hI.col' j)
    have a2 := hI.cercaE j hj
    have a3 := mul_le_mul_of_nonneg_right a1 (by positivity : 0 ≤ 16*(K*ε))
    change (∑ i ∈ ccF R D, N₀ i j)*(16*(K*ε)) + ∑ i ∈ ccF R D, |N₀ i j - M i j| ≤ _
    change ∑ i ∈ ccF R D, |N₀ i j - M i j| ≤ ε at a2
    linarith
  refine ⟨q,⟨fun a ha => if_neg ha,⟨fun k => ccPot R G u v k + φ k,fun a ha => ?_⟩,mD⟩,?_,?_⟩
  · simp only [q,ccQ,if_pos ha,ccP]
    rw [sum_add_distrib,Real.exp_add,mul_assoc]
  · intro a ha hcard
    have hm' : (0:ℝ) < talla n D := by exact_mod_cast hm
    have hms' : (talla n D:ℝ) ≤ s := by exact_mod_cast hms
    by_cases hat : a ∈ Cara.atomos R G A Y
    · rcases (Cara.enAtomo a).mp hat with ⟨i,j,hA,rfl⟩|⟨k,_,rfl⟩
      · have e1 : N i j = q (celda R G Y i j) := if_pos ⟨hA,(mem_filter.mp ha).2⟩
        rw [← e1]
        refine (hN i j).2.trans ?_
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_left (by positivity) hm' hms'
      · simp at hcard
    · rw [hq a hat]
      positivity
  · refine ccGram hR hG hD hq fun ψ hψ => ?_
    have hX : ∀ i, i ∉ ccF R D → ccX R ψ i = 0 := fun i hi => hψ _ fun h => hi (ccEnF.mpr h)
    have hW : ∀ j, j ∉ ccE G D → ccW G ψ j = 0 := fun j hj => hψ _ fun h => hj (ccEnE.mpr h)
    have g1 := ccEje (ε:=0) hDat hm hms hX hW cF cE (fun i hi => by rw [sub_zero]; exact (mF i hi).ge)
      (fun j hj => by rw [sub_zero]; exact (mE j hj).ge)
    have g2 : (1-σ)/2*(∑ i, ccX R ψ i^2 + ∑ j, ccW G ψ j^2) ≤
        ∑ i, ∑ j, N i j*(ccX R ψ i+ccW G ψ j)^2 + (∑ i, ccX R ψ i - ∑ j, ccW G ψ j)^2/(2*talla n D) := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ (by positivity)) g1
      linarith
    refine ccForma (ccO n D) (ccK R G Y) ψ (fun k => q {k}) (by linarith) (by linarith) (fun i j => (hN i j).1)
      (fun i j => ccDos i j) (fun i j h0 => ?_) mO (fun k hk => ?_) g2
    · by_contra hno
      exact h0 (if_neg fun hv => hno (ccKViva hv))
    · have a1 := mO k hk
      have a2 := ccCarga (R:=R) (G:=G) (Y:=Y) hG (by positivity : 0 ≤ 2*(C/s)) hN k
      change q {k} + ∑ i, ∑ j, (if k ∈ ccK R G Y i j then N i j else 0) = 1 at a1
      have a3 : 0 ≤ (Y.card:ℝ)*(C/s) := by positivity
      change 3/4 ≤ q {k}
      linarith

end Estado

theorem ccLey : LeyCaraChica := by
  intro C σ hC hσ
  by_cases h0 : 0 ≤ σ
  swap
  · refine ⟨1/4,1,1,by norm_num,le_rfl,le_rfl,one_pos,le_rfl,?_⟩
    intro n s R G A Y M u v D T _ _ he
    exact (h0 (by linarith [(ReinasFisica.Fisico.deClase he hσ).g1])).elim
  let g := (1-σ)/2
  have hg : 0 < g := by change 0 < (1-σ)/2; linarith
  have hg1 : g ≤ 1/2 := by change (1-σ)/2 ≤ 1/2; linarith
  let K := ccCte C σ
  have hK : 12 ≤ K := by
    have : 0 ≤ (2*C+1)/((1-σ)/2) := by positivity
    change 12 ≤ 6*(2*(1+(2*C+1)/((1-σ)/2)))
    linarith
  have hK0 : 0 < K := by linarith
  let ε := g/(256*K^2)
  have hε : 0 < ε := by positivity
  have e1 : 256*K^2*ε = g := by
    change 256*K^2*(g/(256*K^2)) = g
    field_simp
  have e2 : 12*(K*ε) ≤ K^2*ε := by
    have := mul_le_mul_of_nonneg_right hK (by positivity : 0 ≤ K*ε)
    calc _ ≤ K*(K*ε) := this
      _ = _ := by ring
  have e3 : 12*ε ≤ K*ε := mul_le_mul_of_nonneg_right hK hε.le
  let η := ε/(3*C)
  have hη : 0 < η := by positivity
  have hη1 : η ≤ 1/4 := by
    have : η ≤ ε := div_le_self hε.le (by linarith)
    linarith
  refine ⟨η,2*C,(1-σ)/4,hη,hη1,by linarith,by linarith,by linarith,?_⟩
  intro n s R G A Y M u v D T hR hG he hY h
  have hs : (0:ℝ) < s := by exact_mod_cast he.1.tam
  obtain ⟨_,_,_,h1,_,_⟩ := ccTallas hR hG h
  have hm : 0 < talla n D := by
    have a1 : (Y.card:ℝ) < s := by nlinarith
    have a2 : Y.card < s := by exact_mod_cast a1
    omega
  refine ccEstado (ε:=ε) hR hG hσ he h hm hε.le ?_ (by change 1 ≤ K; linarith) ?_ ?_ h0
  · have a1 : 3*(Y.card:ℝ)*(C/s) ≤ 3*(η*s)*(C/s) := by gcongr
    refine a1.trans (le_of_eq ?_)
    change 3*(ε/(3*C)*s)*(C/s) = ε
    field_simp
    ring
  · change 17*(K*ε) ≤ g
    linarith
  · change 128*K^2*ε ≤ 1/2
    linarith

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.ccLey
