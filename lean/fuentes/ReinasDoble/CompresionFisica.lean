import ReinasDoble.Compresion

/-! Coste del borrado en la Gram axial antes del ajuste. -/
namespace ReinasDoble.Equilibrio
open Finset Filter Topology ReinasMetas.Exterior ReinasCorrespondencia ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasDiscos
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 1650

variable {U I : Atomos} {L P Q T d : Finset ℕ} {n s i k : ℕ} {B K : ℝ}
    {w : Finset ℕ → ℂ → ℂ} {z : ℂ} {D : Set ℂ}

theorem signoUno (P Q : Finset ℕ) (i : ℕ) : ‖signo P Q i‖ ≤ 1 := by
  unfold signo
  split_ifs <;> simp

theorem masaSigno (H : FondoAxial U L P Q s) :
    (∑ i ∈ L, ‖signo P Q i‖) = 2*(s:ℝ) := by
  have he (i) : ‖signo P Q i‖ =
      (if i ∈ P then (1:ℝ) else 0) + (if i ∈ Q then 1 else 0) := by
    by_cases hi : i ∈ P
    · simp [signo,hi,show i ∉ Q from disjoint_left.mp H.separa hi]
    · by_cases hi' : i ∈ Q <;> simp [signo,hi,hi']
  have hf (V : Finset ℕ) (hv : V ⊆ L) : L.filter (fun i => i ∈ V) = V := by
    ext i
    exact mem_filter.trans (and_iff_right_of_imp fun h => hv h)
  simp only [he,sum_add_distrib,← sum_filter,hf P H.filas,hf Q H.cols,
    sum_const,H.nr,H.nc,nsmul_eq_mul,mul_one,two_mul]

def axial (P Q : Finset ℕ) (s i k : ℕ) := signo P Q i * signo P Q k / (2*(s:ℂ))

def bruto (I : Atomos) (f : Finset ℕ → ℂ) (k : ℕ) :=
  ∑ a ∈ I, if k ∈ a then f a else 0

theorem axialUno (H : FondoAxial U L P Q s) (hs : 0 < s) (i : ℕ) :
    ∑ k ∈ L, ‖axial P Q s i k‖ ≤ 1 := by
  simp only [axial,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_ofNat,
    ← sum_div,← mul_sum,masaSigno H]
  rw [mul_div_cancel_right₀ _ (by positivity : 2*(s:ℝ) ≠ 0)]
  exact signoUno _ _ _

theorem masaBruta (hc : U ⊆ catalogo n T) (hi : I ⊆ U)
    (M : Finset ℕ) (f : Finset ℕ → ℂ) :
    ∑ k ∈ M, ‖bruto I f k‖ ≤ 4*∑ a ∈ I, ‖f a‖ := by
  unfold bruto
  refine (sum_le_sum fun _ _ => norm_sum_le _ _).trans ?_
  rw [sum_comm,mul_sum]
  refine sum_le_sum fun a ha => ?_
  have he (k) : ‖if k ∈ a then f a else 0‖ = if k ∈ a then ‖f a‖ else 0 := by
    split <;> simp
  have h : M.filter (fun k => k ∈ a) ⊆ a := fun _ h => (mem_filter.mp h).2
  simp only [he,← sum_filter,sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right
    (by exact_mod_cast (card_le_card h).trans (tamanio hc (hi ha))) (norm_nonneg _)

theorem masaPar (hc : U ⊆ catalogo n T) (hi : I ⊆ ramaFila U L i) (hne : i ≠ k)
    (hb : 0 ≤ B) (hf : ∀ a ∈ fibrasFila U L, 1 < a.card → ‖w a z‖ ≤ B/s) :
    ∑ a ∈ I with k ∈ a, ‖w a z‖ ≤ 2*B/s := by
  let J := I.filter (fun a => k ∈ a)
  have hn : nombre n i ≠ nombre n k := fun h => hne (inyectivo n h)
  have hu : J ⊆ paresEn U n (nombre n i) (nombre n k) := by
    intro a ha
    obtain ⟨ha,hk⟩ := mem_filter.mp ha
    obtain ⟨ha,hi⟩ := mem_filter.mp (hi ha)
    exact mem_filter.mpr ⟨(mem_filter.mp ha).1,(pertenece _ _ _).mpr hi,(pertenece _ _ _).mpr hk⟩
  have hj := (card_le_card hu).trans (pocas hc hn)
  calc
    _ ≤ ∑ _a ∈ J, B/s := by
      apply sum_le_sum
      intro a ha
      have hp := (mem_filter.mp (hu ha)).2
      have hm := comun (n:=n) (a:=a) (b:=a) hn hp hp
      rw [inter_self] at hm
      exact hf a (mem_filter.mp (hi (mem_filter.mp ha).1)).1 hm
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,← mul_div_assoc]
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by exact_mod_cast hj) hb) (by positivity)

theorem masaBorrada (hc : U ⊆ catalogo n T) (hi : i ∈ L \ d) (h₄ : d.card ≤ 4)
    (hb : 0 ≤ B) (hf : ∀ a ∈ fibrasFila U L, 1 < a.card → ‖w a z‖ ≤ B/s) :
    ∑ a ∈ ramaFila U L i with ¬ Disjoint a d, ‖w a z‖ ≤ 8*B/s := by
  let I := (ramaFila U L i).filter (fun a => ¬ Disjoint a d)
  let g := fun (k : ℕ) (a : Finset ℕ) => if k ∈ a then ‖w a z‖ else 0
  have hg (k a) : 0 ≤ g k a := by unfold g; split <;> simp
  calc
    _ ≤ ∑ a ∈ I, ∑ k ∈ d, g k a := by
      refine sum_le_sum fun a ha => ?_
      obtain ⟨k,hk,hd⟩ := Finset.not_disjoint_iff.mp (mem_filter.mp ha).2
      have h := single_le_sum (f:=fun k => g k a) (fun k _ => hg k a) hd
      simpa [g,hk] using h
    _ ≤ ∑ _k ∈ d, 2*B/s := by
      rw [sum_comm]
      refine sum_le_sum fun k hk => ?_
      have hn : i ≠ k := fun e => (mem_sdiff.mp hi).2 (e.symm ▸ hk)
      unfold g
      rw [← sum_filter]
      exact masaPar (I:=I) (L:=L) hc (filter_subset _ _) hn hb hf
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast h₄ : (d.card:ℝ) ≤ 4)
        (by positivity : 0 ≤ 2*B/s)).trans_eq (by ring)

theorem veintiuno (H : FondoAxial U L P Q s) (hs : 0 < s) (hc : U ⊆ catalogo n T)
    (hm : ∀ i ∈ L, ∑ a ∈ ramaFila U L i, ‖w a z‖ ≤ 5) :
    filasC (gramAxial U L P Q s w z) 21 := by
  intro i
  let I := ramaFila U L i
  let f := fun a => w a z
  change (∑ k : L, ‖bruto I f k + axial P Q s i k‖) ≤ 21
  rw [← sumaL L (fun k => ‖bruto I f k + axial P Q s i k‖)]
  refine (sum_le_sum fun k _ => norm_add_le _ _).trans ?_
  rw [sum_add_distrib]
  have hu : I ⊆ U := fun _ ha => (mem_filter.mp (mem_filter.mp ha).1).1
  exact (add_le_add ((masaBruta hc hu L f).trans
    (mul_le_mul_of_nonneg_left (hm i i.property) (by norm_num))) (axialUno H hs i)).trans
      (by norm_num)

theorem onceEntradas (P Q : Finset ℕ) (hc : U ⊆ catalogo n T)
    (hm : Margen U L w z) (hb : 1 ≤ B)
    (hf : ∀ a ∈ fibrasFila U L, 1 < a.card → ‖w a z‖ ≤ 5*B/s)
    (i k : L) : ‖(1-gramAxial U L P Q s w z) i k‖ ≤ 11*B/s := by
  have hb' := zero_le_one.trans hb
  have hp : ‖axial P Q s i k‖ ≤ B/s := by
    simp only [axial,norm_div,norm_mul,Complex.norm_natCast,Complex.norm_ofNat]
    have h := mul_le_mul (signoUno P Q i) (signoUno P Q k) (norm_nonneg _) zero_le_one
    rw [show ‖signo P Q i‖ * ‖signo P Q k‖ / (2*(s:ℝ)) =
      (‖signo P Q i‖ * ‖signo P Q k‖ / 2) / s by ring]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rw [Matrix.sub_apply,Matrix.one_apply]
  let I := ramaFila U L i
  let f := fun a => w a z
  change ‖(if i = k then (1:ℂ) else 0) - (bruto I f k + axial P Q s i k)‖ ≤ _
  by_cases hi : i = k
  · subst k
    have he : bruto I f i = 1 := by
      refine Eq.trans (sum_congr rfl ?_) (hm i i.property)
      exact fun _ ha => if_pos (mem_filter.mp ha).2
    rw [if_pos rfl,he,← sub_sub,sub_self,zero_sub,norm_neg]
    exact hp.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  rw [if_neg hi,zero_sub,norm_neg]
  have ht : ‖bruto I f k‖ ≤ 2*(5*B)/s := by
    unfold bruto f
    rw [← sum_filter]
    exact (norm_sum_le _ _).trans (masaPar (i:=i.val) (k:=k.val) hc (Subset.refl I) (fun e => hi (Subtype.ext e))
      (by positivity) hf)
  exact (norm_add_le _ _).trans ((add_le_add ht hp).trans_eq (by ring))

theorem precioAxial {M : Finset ℕ} (H : FondoAxial U M (P ∩ M) (Q ∩ M) (s-1))
    (hs : 1 < s) (hi : i ∈ M) :
    ∑ k ∈ M, ‖axial P Q s i k - axial (P ∩ M) (Q ∩ M) (s-1) i k‖ ≤ 1/(s:ℝ) := by
  have he (l) (hl : l ∈ M) : signo (P ∩ M) (Q ∩ M) l = signo P Q l := by
    simp [signo,hl]
  have ht : 0 < s-1 := by omega
  have h (x a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a = b+1) :
      x/(2*a) - x/(2*b) = -(x/(2*b))/a := by
    subst a
    field_simp <;> ring
  refine le_trans ?_ (div_le_div_of_nonneg_right (axialUno H ht i) (by positivity : (0:ℝ) ≤ s))
  rw [sum_div]
  refine le_of_eq (sum_congr rfl fun k hk => ?_)
  simp only [axial,he i hi,he k hk]
  rw [h _ (s:ℂ) ((s-1:ℕ):ℂ) (Nat.cast_ne_zero.mpr (by omega))
    (Nat.cast_ne_zero.mpr ht.ne') (by rw [Nat.cast_sub (by omega),Nat.cast_one,sub_add_cancel]),
    norm_div,norm_neg,Complex.norm_natCast]

theorem diferenciaGram (H : FondoAxial U L P Q s) (hc : U ⊆ catalogo n T)
    {j : ℕ} (hj : j ∈ P) (hd : d ∈ ramaFila U L j) (hs : 1 < s)
    (hb : 1 ≤ B) (hf : ∀ a ∈ fibrasFila U L, 1 < a.card → ‖w a z‖ ≤ 5*B/s) :
    filasC (corta (conserva L d) (gramAxial U L P Q s w z) -
      gramAxial U (L \ d) (P ∩ (L \ d)) (Q ∩ (L \ d)) (s-1) w z) (161*B/s) := by
  intro i
  let M := L \ d
  let f := fun a => w a z
  let I := (ramaFila U L i).filter (fun a => ¬Disjoint a d)
  let p := fun k => axial P Q s i k - axial (P ∩ M) (Q ∩ M) (s-1) i k
  let g := fun k => entrada U L P Q s w z i k - entrada U M (P ∩ M) (Q ∩ M) (s-1) w z i k
  have h (k) : g k = bruto I f k + p k := by
    change (bruto (ramaFila U L i) f k + axial P Q s i k) -
      (bruto (ramaFila U (L \ d) i) f k + axial (P ∩ M) (Q ∩ M) (s-1) i k) = _
    have h₀ : bruto (ramaFila U (L \ d) i) f k + bruto I f k =
        bruto (ramaFila U L i) f k :=
      perdidaEnHija U L d i (fun a => if k ∈ a then f a else 0)
    rw [← h₀]
    unfold p
    abel
  change (∑ k : M, ‖g k‖) ≤ _
  rw [← sumaL M (fun k => ‖g k‖)]
  simp only [h]
  refine (sum_le_sum fun k _ => norm_add_le _ _).trans ?_
  rw [sum_add_distrib]
  have hu : I ⊆ U := fun _ ha =>
    (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
  have h₄ := tamanio hc (mem_filter.mp (mem_filter.mp hd).1).1
  have hb' := zero_le_one.trans hb
  have h₁ := (masaBruta hc hu M f).trans (mul_le_mul_of_nonneg_left
    (masaBorrada hc i.property h₄ (by positivity) hf) (by norm_num))
  have h₂ := (precioAxial (fondoHija H hj hd) hs i.property).trans
    (div_le_div_of_nonneg_right hb (by positivity))
  exact (add_le_add h₁ h₂).trans_eq (by ring)

/-- Entrada exterior desde el padre. No se presupone ningún dato
analítico ni matricial de las hijas. -/
theorem desdePadre {ρ : ℝ} {Y : Atomos} {q : Finset ℕ → ℝ}
    (H : FondoAxial U L P Q s) (hc : U ⊆ catalogo n T)
    (hy : Y ⊆ fibrasFila U L) (hq : ∀ a ∈ Y, 0 ≤ q a)
    (hm : ∀ i ∈ L, ∑ a ∈ Y with i ∈ a, q a = 1)
    (hb : 1 ≤ B) (hf : ∀ a ∈ Y, 1 < a.card → q a ≤ B/s)
    (hj : j ∈ P) (hd : d ∈ ramaFila U L j) (hs : 1 < s)
    (hD : IsOpen D) (hz : ∀ z ∈ D, ‖z‖ ≤ 2) (hK : 1 ≤ K)
    (ht : 76800*(2*K)^2*B ≤ s)
    (hρ : 0 < ρ) (he : Metric.closedBall 0 ρ ⊆ D)
    (hn : ∀ z ∈ D, (gramAxial U L P Q s (recorrido Y P Q s q) z).det ≠ 0)
    (hk : ∀ z ∈ D, filasC (gramAxial U L P Q s (recorrido Y P Q s q) z)⁻¹ K) :
    let x := recorrido Y P Q s q
    let M := L \ d
    ∃ (v : ℕ → ℂ → ℂ) (y : Finset ℕ → ℂ → ℂ),
      OrigenPlano U M (P ∩ M) (Q ∩ M) (s-1) y ∧
      (∀ i ∈ M, AnalyticAt ℂ (v i) 0) ∧ Calibre U M x y v ∧
      (∀ᶠ z in 𝓝 (0:ℂ), Margen U M y z) ∧ Borde U M y (s-1) ρ (20*B) ∧
      (∀ z ∈ D, Margen U M y z ∧ ∀ i, ‖v i z‖ ≤ 80*(2*K)*B/s) := by
  let x := recorrido Y P Q s q
  let M := L \ d
  let G := gramAxial U M (P ∩ M) (Q ∩ M) (s-1) x
  have hm' : ∀ z, Margen U L x z := (equilibrioPadre H hy hq hm hb hf).2.2.1
  have h (z) (h : z ∈ D) : (G z).det ≠ 0 ∧ filasC (G z)⁻¹ (2*K) := by
    obtain ⟨ha,hu⟩ := cotasFisicas hq hb hf hm' (hz z h)
    exact comprimeHija hc hd hs hb hK ht (hn z h) (hk z h)
      (onceEntradas P Q hc (hm' z) hb ha) (veintiuno H (by omega) hc hu)
      (diferenciaGram H hc hj hd hs hb ha)
  exact datosHija H hc hy hq hm hb hf hj hd hs hD hz (by linarith : 1 ≤ 2*K)
    ht hρ he (fun z hz => (h z hz).1) (fun z hz => (h z hz).2)

end
end ReinasDoble.Equilibrio
