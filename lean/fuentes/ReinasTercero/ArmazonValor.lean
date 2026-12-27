import ReinasTercero.ArmazonAnade

/-! # Armazones, 5: la suma con un hilo más y las sumas pequeñas -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasExistencia (ErrorO)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {R : Red V} {K : ℕ} {g : ℕ → (V → ℤ) → ℝ} {p : Raya V × Raya V}
variable {P : List (Raya V × Raya V)} {B : ℤ → ℤ → V → ℤ} {h : Hilo p.1.fam p.2.fam}

/-- La suma con el hilo como etiquetas nuevas es la suma vieja con el valor del hilo en el peso. -/
theorem ar_valorAnade (hI : ar_Inv R K g (p::P) B) (hb : ar_Buen h) {n : ℕ} (hn : 0 < n)
    (Φ : ℕ → (V → ℤ) → ℝ) :
    (ar_red R p h).suma (max K h.radio) (fun n w => ar_peso g p h n w * Φ n (lleva (ar_vieja h.Y) w)) n =
      R.suma K (fun n x => g n x * h.valor n (co_val p.1.c x) (co_val p.2.c x) * Φ n x) n := by
  let e : (V → ℤ) × (h.Y → ℤ) ↪ (V ⊕ h.Y → ℤ) := (Equiv.sumArrowEquivProdArrow V h.Y ℤ).symm.toEmbedding
  have he (x : V → ℤ) (y : h.Y → ℤ) : e (x,y) = Sum.elim x y := rfl
  have k := co_sumaEn (R := ar_red R p h) (K := max K h.radio)
    (g := fun n w => ar_peso g p h n w * Φ n (lleva (ar_vieja h.Y) w)) (n := n)
    (s := (cajaT V K n ×ˢ cajaT h.Y h.radio n).map e) (fun w hw => ar_caja hI hb n w hn hw) (fun w hw => ?_)
  · rw [k,sum_map,sum_product,Fintype.card_sum,pow_add,mul_assoc,mul_sum]
    unfold Red.suma
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have l1 (y : h.Y → ℤ) : lleva (ar_vieja h.Y) (Sum.elim x y) = x := ar_llevaVieja _
    have l2 (y : h.Y → ℤ) : lleva (ar_nueva p h.Y) (Sum.elim x y) =
        Sum.elim (fun b => if b then co_val p.2.c x else co_val p.1.c x) y := ar_llevaNueva _ _
    simp only [he,ar_redDentro,ar_peso,l1,l2]
    by_cases hx : R.dentro n x
    · simp only [hx,true_and,if_true]
      unfold Hilo.valor
      rw [mul_sum,mul_sum,mul_sum,sum_mul]
      refine sum_congr rfl fun y _ => ?_
      split_ifs
      · ring
      · ring
    · simp only [hx,false_and,if_false,sum_const_zero,mul_zero]
  · refine mem_map.mpr ⟨(fun v => w (.inl v),fun y => w (.inr y)),mem_product.mpr ⟨?_,?_⟩,?_⟩
    · have := hI.caja n _ hn ((ar_redDentro n w).mp hw).1
      rw [ar_llevaVieja] at this
      exact enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp (this v))
    · have := hb.caja n _ hn (ar_dentroHilo hI hn hw)
      rw [ar_llevaNueva] at this
      exact enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp (this (.inr v)))
    · rw [he]; funext v; cases v <;> rfl

/-! ## Sumas pequeñas -/

/-- La caja tiene a lo sumo ((2K+1) n)^|V| puntos. -/
theorem ar_cardCaja (K : ℕ) {n : ℕ} (hn : 0 < n) :
    ((cajaT V K n).card : ℝ) ≤ ((2*(K:ℝ)+1)*n)^Fintype.card V := by
  have h : (cajaT V K n).card = (2*K*n+1)^Fintype.card V := by
    unfold cajaT
    rw [Fintype.card_piFinset,prod_const,card_univ,Int.card_Icc]
    congr 1
    have : (K:ℤ)*n+1 - -((K:ℤ)*n) = ((2*K*n+1 : ℕ):ℤ) := by push_cast; ring
    rw [this,Int.toNat_natCast]
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [h]
  push_cast
  exact pow_le_pow_left₀ (by positivity) (by nlinarith) _

/-- La suma normalizada de un peso acotado por D en la región es a lo sumo una constante por D. -/
theorem ar_cotaSuma {f : ℕ → (V → ℤ) → ℝ} {n : ℕ} {D : ℝ} (hn : 0 < n) (hD : 0 ≤ D)
    (h : ∀ x, R.dentro n x → |f n x| ≤ D) : |R.suma K f n| ≤ (2*(K:ℝ)+1)^Fintype.card V * D := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  unfold Red.suma
  rw [abs_mul,abs_of_nonneg (by positivity)]
  have h1 : |∑ x ∈ cajaT V K n, if R.dentro n x then f n x else 0| ≤ ((2*(K:ℝ)+1)*n)^Fintype.card V * D := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ D fun x _ => ?_).trans ?_)
    · split_ifs with a
      · exact h x a
      · simpa using hD
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (ar_cardCaja K hn) hD
  calc _ ≤ (1/(n:ℝ))^Fintype.card V * (((2*(K:ℝ)+1)*n)^Fintype.card V * D) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = _ := by rw [mul_pow,one_div,inv_pow]; field_simp; ring

/-- Un peso O(1/n³) en la región da una suma O(1/n³). -/
theorem ar_errorSuma {f : ℕ → (V → ℤ) → ℝ} {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : ∀ n ≥ N, 0 < n → ∀ x, R.dentro n x → |f n x| ≤ C/(n:ℝ)^3) : ErrorO 3 (R.suma K f) := by
  refine ⟨(2*(K:ℝ)+1)^Fintype.card V * C,N,by positivity,fun n hn hp => ?_⟩
  rw [mul_div_assoc]
  exact ar_cotaSuma hp (by positivity) (h n hn hp)

/-! ## El producto de los enlaces pendientes -/

/-- n veces el campo entre dos rayas, menos su cruce directo. -/
def ar_resto (n : ℕ) (x : V → ℤ) (p : Raya V × Raya V) : ℝ := campoN n x p - directoN n x p

/-- El producto de los enlaces pendientes. -/
def ar_prod (n : ℕ) (x : V → ℤ) (P : List (Raya V × Raya V)) : ℝ := (P.map (ar_resto n x)).prod

theorem ar_prodPend {Y : Type} [Fintype Y] (P : List (Raya V × Raya V)) (n : ℕ) (w : V ⊕ Y → ℤ) :
    ar_prod n w (ar_pend Y P) = ar_prod n (lleva (ar_vieja Y) w) P := by
  have e (r : Raya V) : (ar_raya Y r).en w = r.en (lleva (ar_vieja Y) w) :=
    Prod.ext rfl (ar_rayaVal r w)
  unfold ar_prod ar_pend
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun q _ => ?_
  simp only [Function.comp_apply,ar_resto,campoN,directoN,e]

/-- Si cada enlace pendiente está acotado por D, el producto lo está por una potencia de D. -/
theorem ar_cotaProd {n : ℕ} {x : V → ℤ} {D : ℝ} (hD : 0 ≤ D) (P : List (Raya V × Raya V))
    (h : ∀ q ∈ P, |ar_resto n x q| ≤ D) : |ar_prod n x P| ≤ D^P.length := by
  unfold ar_prod
  induction P with
  | nil => simp
  | cons q P ih =>
    rw [List.map_cons,List.prod_cons,abs_mul,List.length_cons,pow_succ']
    exact mul_le_mul (h q List.mem_cons_self) (ih fun r hr => h r (List.mem_cons_of_mem _ hr)) (abs_nonneg _) hD

end
end ReinasTercero
