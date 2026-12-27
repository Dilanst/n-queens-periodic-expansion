import ReinasFirmada.Coercion
import ReinasRefina.FilasMotor

/-! El extremo real de la trayectoria axial es exactamente la matriz del
punto de Poisson después de enumerar las líneas. La brecha uniforme se
obtiene antes de elegir el orden del potencial. -/
namespace ReinasFirmada
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior
open ReinasDoble.Equilibrio ReinasRefina
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}



variable {γ : ℝ}

def fisica (n s : ℕ) (L : Finset ℕ) :=
  gramAxial (catalogo n L) L (ejesF n L) (ejesC n L) s (via n s L)

theorem signoEnumerado (n : ℕ) (L : Finset ℕ) (i : Fin L.card) :
    signo (ejesF n L) (ejesC n L) (enumera L i) = (polar n L i : ℂ) := by
  simp only [ReinasDoble.Equilibrio.signo,ejesF,ejesC,enFilas,enColumnas,enum_mem L i,true_and,polar]
  by_cases h : enumera L i < n
  · simp [h,not_le.mpr h]
  by_cases h' : enumera L i < 2*n <;> simp [h,h',Nat.le_of_not_gt h]

theorem cruceEnumerado (n s : ℕ) (L : Finset ℕ) (i j : Fin L.card) :
    (∑ a ∈ ramaFila (catalogo n L) L (enumera L i),
      if enumera L j ∈ a then via n s L a 1 else 0) =
      (ReinasMascara.cruce (inc n L) univ (puntoEscala n L 0) i j : ℂ) := by
  let Y := atomos n L
  let D := (fibrasFila (catalogo n L) L).filter (fun a => enumera L i ∈ a ∧ enumera L j ∈ a)
  have he : ∑ a ∈ D, via n s L a 1 =
      ∑ a ∈ Y with enumera L i ∈ a ∧ enumera L j ∈ a, (masaPoisson n L a : ℂ) := by
    have hf : D.filter (fun a => a ∈ atomos n L) =
        Y.filter (fun a => enumera L i ∈ a ∧ enumera L j ∈ a) := by
      ext a
      simp only [D,mem_filter]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨soportePadre n L h.1,h.2⟩,h.1⟩⟩
    simp only [via,ReinasCorrespondencia.recorrido,sub_self,zero_mul,one_mul,zero_add]
    rw [← sum_filter,hf]
  rw [← sum_filter,ramaFila,filter_filter]
  refine he.trans ?_
  rw [← enum_filtro Y (fun a => enumera L i ∈ a ∧ enumera L j ∈ a),
    sum_image (enum_iny Y).injOn,ReinasMascara.cruce,Complex.ofReal_sum]
  simp only [Y,masaPoisson,fp_pesoEnumera,reduce_mem]

theorem extremoEnumerado (h : ∑ k, (polar n L k)^2 = 2*(s:ℝ)) (i j : Fin L.card) :
    fisica n s L 1 (L.equivFin.symm i) (L.equivFin.symm j) = (wPaso n L i j : ℂ) := by
  change ReinasDoble.Equilibrio.entrada (catalogo n L) L (ejesF n L) (ejesC n L) s (via n s L) 1
    (enumera L i) (enumera L j) = _
  simp only [ReinasDoble.Equilibrio.entrada,cruceEnumerado,signoEnumerado,wPaso,Matrix.of_apply,
    corregida,h,Complex.ofReal_add,Complex.ofReal_div,Complex.ofReal_mul,
    Complex.ofReal_natCast,Complex.ofReal_ofNat]

theorem transportaCoerciva {ι κ : Type} [Fintype ι] [Fintype κ]
    (e : κ ≃ ι) {A : Matrix ι ι ℂ} (h : Coerciva (A.submatrix e e) γ) :
    Coerciva A γ := by
  intro v
  have he (j : κ) : (A.submatrix e e).vecMul (v ∘ e) j = A.vecMul v (e j) :=
    e.sum_comp (fun i => v i * A i (e j))
  have hv := h (v ∘ e)
  simp only [he,Function.comp_apply] at hv
  rw [e.sum_comp (fun j => ‖v j‖^2),e.sum_comp (fun j => (A.vecMul v j *
    (starRingEnd ℂ) (v j)).re)] at hv
  exact hv

def LlegaConBrecha (n s : ℕ) (L : Finset ℕ) (γ : ℝ) := Coerciva (fisica n s L 1) γ

theorem brechaPoisson (hs : 0 < s) (hγ : 0 < γ)
    (h : ∑ k, (polar n L k)^2 = 2*(s:ℝ))
    (he : ReinasMascara.brecha (inc n L) univ univ (puntoEscala n L 0) (polar n L) γ) :
    LlegaConBrecha n s L (min γ 1) := by
  have hp : 0 < ∑ k, (polar n L k)^2 := by rw [h]; positivity
  unfold LlegaConBrecha
  apply transportaCoerciva L.equivFin.symm
  refine coercivaReal (wPaso n L) (extremoEnumerado h) ?_
  intro v
  have hv := coercivaBrecha hγ (fq_nula n L) hp.ne' he v
  simp only [Matrix.vecMul,dotProduct,sum_mul]
  rw [sum_comm]
  exact hv

theorem brechaFisica :
    ∃ g : ℝ, 0 < g ∧ g ≤ 1 ∧ ∀ b : ℝ, 0 < b → b < 1 →
    ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r → ∃ a : ℕ, ∀ m ≥ a, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ), t < parada b n → ∀ z, ParcialLegal π t z →
    totalTC (Dfis m n) π t z < ρ → LlegaConBrecha n (n-t) (vivas π t z) g := by
  obtain ⟨M,c,γ,hM,hc,hγ,hγ',h⟩ := reconstruccionFisica
  let g := ReinasMascara.pleno c γ / 2
  have hg : 0 < g := by unfold g ReinasMascara.pleno; positivity
  refine ⟨min g 1,lt_min hg one_pos,min_le_right _ _,?_⟩
  intro b hb hb'
  obtain ⟨r,hr,h⟩ := h b hb hb'
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb'
  obtain ⟨ε,N₁,_,hN₁⟩ := ReinasMascara.epsilonUniforme hM hb hc hγ hγ'
  refine ⟨r,hr,fun ρ hp hp' => ?_⟩
  obtain ⟨a,h⟩ := h ρ hp hp'
  refine ⟨a,fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := h m hm
  refine ⟨N+N₀+N₁,?_⟩
  intro n hn h0 π t ht z hz hd
  obtain ⟨_,htn,hbₙ⟩ := hN₀ n (by omega) h0
  have ht' := ht.trans htn
  have hR := hN n (by omega) h0 π t ht.le z hz (by linarith only [hd,hp])
  have hpre := padreReal ht'.le hz (hbₙ t ht.le) (reconstruyeTC hR)
  have hreg := ReinasMascara.puente h0 hM hb hγ hγ' hpre
  have hδ : 0 ≤ (M/b)/(n:ℝ) := by positivity
  have hband := ReinasMascara.bandaPadre hδ hc hγ hreg
  obtain ⟨_,hε,hctrl⟩ := hN₁ n (by omega) h0
  obtain ⟨_,_,hB⟩ := comparaPoisson hδ hε hreg.pos hband ((hctrl (seis π t z) hpre).1)
  exact brechaPoisson (Nat.sub_pos_of_lt ht') hg (fq_polarCuad ht'.le hz) hB.gap

theorem gramAfin (n s : ℕ) (L : Finset ℕ) (t : ℝ) (i j : L) :
    fisica n s L t i j =
      ((1-t:ℝ):ℂ) * fisica n s L 0 i j + (t:ℂ) * fisica n s L 1 i j := by
  have he (a : Finset ℕ) :
      (if j.val ∈ a then via n s L a t else 0) =
      ((1-t:ℝ):ℂ) * (if j.val ∈ a then via n s L a 0 else 0) +
        (t:ℂ) * (if j.val ∈ a then via n s L a 1 else 0) := by
    by_cases h : j.val ∈ a <;> simp [h,via,ReinasCorrespondencia.recorrido]
  simp only [fisica,gramAxial,ReinasDoble.Equilibrio.entrada,he,sum_add_distrib,← mul_sum,Complex.ofReal_sub,
    Complex.ofReal_one]
  ring

def costeTubo (B K γ : ℝ) := 2 + K * (11*B) / γ

theorem costeMinimo (hB : 1 ≤ B) (hk : 0 ≤ K) (hg : 0 < γ) : 2 ≤ costeTubo B K γ := by
  have hp := zero_le_one.trans hB
  exact le_add_of_nonneg_right (by positivity)

theorem tramoReal
    (H : FondoAxial (catalogo n L) L (ejesF n L) (ejesC n L) s)
    (hw : PesosFila n s L B) (hB : 1 ≤ B) (hs : 0 < s) (ht : (L.card:ℝ) ≤ K*s)
    (hg : 0 < γ) (hg' : γ ≤ 1) (ha : LlegaConBrecha n s L γ)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    (fisica n s L u).det ≠ 0 ∧ filasC (fisica n s L u)⁻¹ (costeTubo B K γ) := by
  have hb := zero_le_one.trans hB
  have hm : ∀ z, Margen (catalogo n L) L (via n s L) z :=
    (equilibrioPadre H (soportePadre n L) hw.pos hw.eq hB hw.dif).2.2.1
  have h₀ : Coerciva (fisica n s L 0) γ := by
    unfold fisica via
    rw [gramPadre H (origenRecorrido _ _ _ _ _ _ _)]
    apply coercivaOrigen hg' (by positivity)
    intro i
    simp [ejePadre,apply_ite (starRingEnd ℂ)]
  have hh : Coerciva (fisica n s L u) γ :=
    coercivaTramo h₀ ha hu.1 hu.2 (gramAfin n s L u)
  have hu' : ‖(u:ℂ)‖ ≤ 2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu.1]
    exact hu.2.trans (by norm_num)
  have h₁ := (cotasFisicas hw.pos hB hw.dif hm hu').1
  have h₂ := onceEntradas (ejesF n L) (ejesC n L) (Subset.refl (catalogo n L))
    (hm u) hB h₁
  refine ⟨detCoerciva hg hh,fun i => (filasCoerciva hg hh (by positivity) h₂ i).trans ?_⟩
  rw [Fintype.card_coe]
  refine add_le_add (by norm_num : (1:ℝ) ≤ 2) (div_le_div_of_nonneg_right ?_ hg.le)
  exact (mul_le_mul_of_nonneg_right ht (by positivity : 0 ≤ 11*B/s)).trans_eq
    (by field_simp; ring)

def entorno (A : ℝ) : Set ℂ :=
  Metric.ball (0:ℂ) (1/32) ∪ ⋃ t ∈ Set.Icc (0:ℝ) 1, Metric.ball (t:ℂ) (1/(16*A))

theorem entornoAbierto (A : ℝ) : IsOpen (entorno A) :=
  Metric.isOpen_ball.union (isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball)

theorem entornoInicio (A : ℝ) : Metric.closedBall (0:ℂ) (1/64) ⊆ entorno A :=
  fun _ h => Or.inl (Metric.closedBall_subset_ball (by norm_num) h)

theorem entornoDiscos {A : ℝ} (hr : 4*r ≤ 1/(32*A)) (hA : 0 < A)
    (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1) :
    Metric.closedBall (u:ℂ) (4*r) ⊆ entorno A := by
  have he : 4*r < 1/(16*A) :=
    hr.trans_lt (one_div_lt_one_div_of_lt (by positivity) (by linarith))
  exact fun z hz => Or.inr (Set.mem_iUnion₂.mpr ⟨u,hu,Metric.closedBall_subset_ball he hz⟩)

theorem entornoAcotado {A : ℝ} (hA : 2 ≤ A) (z : ℂ) (hz : z ∈ entorno A) : ‖z‖ ≤ 2 := by
  rcases hz with hz|hz
  · have h := Metric.mem_ball.mp hz
    rw [dist_zero_right] at h
    linarith
  obtain ⟨t,ht,h⟩ := Set.mem_iUnion₂.mp hz
  have h₁ := Metric.mem_ball.mp h
  rw [dist_eq_norm] at h₁
  have h₂ : 1/(16*A) ≤ 1 := (div_le_iff₀ (by linarith)).mpr (by linarith)
  have h₃ : ‖(t:ℂ)‖ ≤ 1 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact ht.2
  have h₄ := norm_add_le (z-(t:ℂ)) (t:ℂ)
  rw [sub_add_cancel] at h₄
  linarith

theorem tramoComplejo
    (H : FondoAxial (catalogo n L) L (ejesF n L) (ejesC n L) s)
    (hw : PesosFila n s L B) (hB : 1 ≤ B) (hs : 0 < s) (hk : 0 ≤ K) (ht : (L.card:ℝ) ≤ K*s)
    (hg : 0 < γ) (hg' : γ ≤ 1) (ha : LlegaConBrecha n s L γ) :
    let A := costeTubo B K γ
    ∀ z ∈ entorno A, (fisica n s L z).det ≠ 0 ∧ filasC (fisica n s L z)⁻¹ (2*A) := by
  intro A z hz
  have hA : 2 ≤ A := costeMinimo hB hk hg
  have hm : ∀ z, Margen (catalogo n L) L (via n s L) z :=
    (equilibrioPadre H (soportePadre n L) hw.pos hw.eq hB hw.dif).2.2.1
  have hc := Subset.refl (catalogo n L)
  rcases hz with hz|hz
  · have h₀ := arranque H hs (origenRecorrido (atomos n L) (catalogo n L) L (ejesF n L) (ejesC n L) s (masaPoisson n L))
    have ht' : ‖z-0‖ ≤ 1/(16*(2:ℝ)) := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hz).le.trans (by norm_num)
    obtain ⟨hd,hu⟩ := mueve (by norm_num : (0:ℝ)<2) hc hw.pos hm z 0 ht' h₀.1 h₀.2
    exact ⟨hd,fun i => (hu i).trans (by linarith only [hA])⟩
  obtain ⟨t,ht',h⟩ := Set.mem_iUnion₂.mp hz
  have he := Metric.mem_ball.mp h
  rw [dist_eq_norm] at he
  obtain ⟨hd,hu⟩ := tramoReal H hw hB hs ht hg hg' ha t ht'
  exact mueve (by linarith : 0 < A) hc hw.pos hm z t he.le hd hu

/-- La corrección de los pesos no pierde la invertibilidad. El residuo
de comparar ambas matrices se controla con el mismo umbral de tamaño
que da la existencia del calibre holomorfo. -/
theorem inversaCorregida {z : ℂ} {v : ℂ → ReinasDoble.Equilibrio.Vector} {a : ℝ}
    (hc : U ⊆ catalogo n D) (hm : ∀ i ∈ L, ∑ e ∈ ramaFila U L i, ‖w e z‖ ≤ 5)
    (hk : 1 ≤ K) (hv : acotado a (v z)) (ha : 8*a ≤ 1)
    (ht : K*(5*(96*a)) ≤ 1/2) :
    let G := gramAxial U L R C s w z
    let H := gramAxial U L R C s (corrige w v) z
    G.det ≠ 0 → filasC G⁻¹ K → H.det ≠ 0 ∧ filasC H⁻¹ (2*K) := by
  intro G H hd hG
  have hp := (norm_nonneg _).trans (hv 0)
  have hk' := zero_le_one.trans hk
  have hh : filasC (G-H) (5*(96*a)) := by
    intro i
    let I := ramaFila U L i
    let f := fun e => w e z - corrige w v e z
    have hi : I ⊆ U := fun _ he => (mem_filter.mp (mem_filter.mp he).1).1
    have he (k : L) : (G-H) i k = ReinasDoble.Equilibrio.bruto I f k := by
      change (ReinasDoble.Equilibrio.entrada U L R C s w z i k - ReinasDoble.Equilibrio.entrada U L R C s (corrige w v) z i k) = _
      unfold ReinasDoble.Equilibrio.entrada ReinasDoble.Equilibrio.bruto
      rw [add_sub_add_right_eq_sub,← sum_sub_distrib]
      apply sum_congr rfl
      intro e _
      by_cases h : (k:ℕ) ∈ e <;> simp [h,f]
    have h₁ (e) (h : e ∈ I) : ‖f e‖ ≤ ‖w e z‖ * (8*a) := by
      have he' := cotaLee hp hv (tamanio hc (hi h))
      have hu := Complex.norm_exp_sub_one_le
        (show ‖ReinasDoble.Equilibrio.lee (v z) e‖ ≤ 1 by linarith)
      unfold f corrige
      rw [norm_sub_rev,← mul_sub_one,norm_mul]
      exact mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    simp only [he]
    rw [← sumaL L (fun k => ‖ReinasDoble.Equilibrio.bruto I f k‖)]
    refine (masaBruta hc hi L f).trans ?_
    have hh := sum_le_sum h₁
    rw [← sum_mul] at hh
    have hh' := hh.trans (mul_le_mul_of_nonneg_right (hm i i.property) (by positivity))
    linarith only [hh',hp]
  refine inversaPorResiduo (N:=G⁻¹) (by positivity : 0 ≤ 2*K) ?_ ?_
  · exact fun i => (hG i).trans_eq (by ring)
  have he : 1-G⁻¹*H = G⁻¹*(G-H) := by
    rw [mul_sub,Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
  rw [he]
  exact fun i => (filasProducto hG hh (by positivity) i).trans ht

def RegularEn (n s : ℕ) (D L R C : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (u : ℕ → ℂ → ℂ) (A B : ℝ) (s₀ : ℕ) : Prop :=
  (∀ i, DifferentiableOn ℂ (u i) (entorno A)) ∧
  (∀ e, DifferentiableOn ℂ (x e) (entorno A)) ∧
  (∀ z ∈ entorno A,
    Margen (catalogo n D) L x z ∧
    (∀ i, ‖u i z‖ ≤ 80*(2*(2*A))*B/s₀) ∧
    (gramAxial (catalogo n D) L R C s x z).det ≠ 0 ∧
    filasC (gramAxial (catalogo n D) L R C s x z)⁻¹ (2*(2*(2*A))))

/-- Las mismas matrices y los mismos pesos del germen quedan controlados
en todo el abierto alrededor del segmento, incluso tras el reequilibrado. -/
theorem tramoHija {d : Finset ℕ}
    (H : FondoAxial (catalogo n L) L (ejesF n L) (ejesC n L) s)
    (hw : PesosFila n s L B) (hB : 1 ≤ B) (hs : 1 < s) (hj : j ∈ ejesF n L)
    (hd : d ∈ opciones n L j) (hk : 0 ≤ K) (ht : (L.card:ℝ) ≤ K*s)
    (hg : 0 < γ) (hg' : γ ≤ 1) (ha : LlegaConBrecha n s L γ)
    (hu : 76800*(2*(2*costeTubo B K γ))^2*B ≤ s) :
    let A := costeTubo B K γ
    let M := L \ d
    let P := ejesF n L ∩ M
    let Q := ejesC n L ∩ M
    ∃ (v : ℕ → ℂ → ℂ) (y : Finset ℕ → ℂ → ℂ),
      OrigenPlano (catalogo n L) M P Q (s-1) y ∧
      (∀ i ∈ M, AnalyticAt ℂ (v i) 0) ∧ Calibre (catalogo n L) M (via n s L) y v ∧
      (∀ᶠ z in 𝓝 (0:ℂ), Margen (catalogo n L) M y z) ∧
      Borde (catalogo n L) M y (s-1) (1/64) (20*B) ∧ (∀ i, ‖v i 0‖ ≤ 1/8) ∧
      RegularEn n (s-1) L M P Q y v A B s := by
  intro A M P Q
  let x := via n s L
  let G := gramAxial (catalogo n L) M P Q (s-1) x
  have hA : 2 ≤ A := costeMinimo hB hk hg
  have hK : 1 ≤ 2*(2*A) := by linarith
  have hD := entornoAbierto A
  have hZ := entornoAcotado hA
  have h₀ : (0:ℂ) ∈ entorno A :=
    entornoInicio A (Metric.mem_closedBall_self (by norm_num))
  have hc := Subset.refl (catalogo n L)
  have hy := soportePadre n L
  have hm : ∀ z, Margen (catalogo n L) L x z :=
    (equilibrioPadre H hy hw.pos hw.eq hB hw.dif).2.2.1
  have he (z) (hz : z ∈ entorno A) : (G z).det ≠ 0 ∧ filasC (G z)⁻¹ (2*(2*A)) := by
    obtain ⟨h₁,h₂⟩ := tramoComplejo H hw hB (by omega) hk ht hg hg' ha z hz
    obtain ⟨h₃,h₄⟩ := cotasFisicas hw.pos hB hw.dif hm (hZ z hz)
    exact comprimeHija hc hd hs hB (show 1 ≤ 2*A by linarith) hu h₁ h₂
      (onceEntradas _ _ hc (hm z) hB h₃) (veintiuno H (by omega) hc h₄)
      (diferenciaGram H hc hj hd hs hB h₃)
  obtain ⟨v,hv,hcal,hv'⟩ := equilibrioGram H hc hy hw.pos hw.eq hB hw.dif hj hd hs
    hD hZ hK hu (fun z hz => (he z hz).1) (fun z hz => (he z hz).2)
  obtain ⟨h₁,h₂⟩ := umbralHija hs hB hK hu
  refine ⟨fun i z => v z i,corrige x v,?_,fun i _ => (hv i).analyticAt (hD.mem_nhds h₀),
    hcal,?_,?_,?_,hv,?_,?_⟩
  · exact origenReducido (origenHija H hj hd (origenRecorrido _ _ _ _ _ _ _) (hv' 0 h₀).2.2)
  · exact (eventually_mem_set.mpr (hD.mem_nhds h₀)).mono (fun z h => (hv' z h).2.2)
  · exact bordeHija (d:=d) hc hw.pos hB hw.dif hm hs hK hu hZ (by norm_num)
      (entornoInicio A) hv (fun z h => (hv' z h).1)
  · intro i
    exact ((hv' 0 h₀).1 i).trans (by linarith only [h₁])
  · intro e
    have hv₁ : DifferentiableOn ℂ (fun z => ReinasDoble.Equilibrio.lee (v z) e) (entorno A) :=
      DifferentiableOn.sum fun i _ => hv i
    have hx : DifferentiableOn ℂ (x e) (entorno A) := fun z _ =>
      (analiticoRecorrido (atomos n L) (ejesF n L) (ejesC n L) s (masaPoisson n L) e z).differentiableAt.differentiableWithinAt
    exact hx.mul hv₁.cexp
  intro z hz
  have hw' : ∀ i ∈ M, ∑ a ∈ ramaFila (catalogo n L) M i, ‖x a z‖ ≤ 5 := by
    intro i hi
    have h₃ : ramaFila (catalogo n L) M i ⊆ ramaFila (catalogo n L) L i :=
      fun _ h => mem_filter.mpr ⟨restriccion _ L d (mem_filter.mp h).1,(mem_filter.mp h).2⟩
    exact (sum_le_sum_of_subset_of_nonneg h₃ (fun _ _ _ => norm_nonneg _)).trans
      ((cotasFisicas hw.pos hB hw.dif hm (hZ z hz)).2 i (mem_sdiff.mp hi).1)
  refine ⟨(hv' z hz).2.2,(hv' z hz).1,?_⟩
  exact inversaCorregida (R:=P) (C:=Q) (s:=s-1) hc hw' hK (hv' z hz).1 h₁ h₂
    (he z hz).1 (he z hz).2

end
end ReinasFirmada
