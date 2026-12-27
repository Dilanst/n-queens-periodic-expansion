import ReinasTercero.ParalelosCotas
import ReinasTercero.ParalelosFibras
import ReinasTercero.ParalelosFactor

/-!
# La ley central: desplazamientos paralelos

La suma de la diferencia iterada se separa en la unión de las esquinas malas, que se suma fibra a fibra, y lo
demás, donde los puntos con r formas independientes cerca son O(n^(d-r)) y en cada uno el cambio es O(n^(r-3)).
-/
namespace ReinasTercero
open Finset ReinasMalla ReinasExistencia
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-- Constantes comunes a un número finito de casos. -/
theorem pa_comun {ι : Type} (I : Finset ι) (P : ι → ℝ → ℕ → Prop)
    (hm : ∀ i C C' N N', C ≤ C' → N ≤ N' → P i C N → P i C' N') (h : ∀ i ∈ I, ∃ C N, P i C N) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ i ∈ I, P i C N := by
  induction I using Finset.induction_on with
  | empty => exact ⟨0,0,le_rfl,by simp⟩
  | @insert i I _ ih =>
    obtain ⟨C,N,hC,hI⟩ := ih fun j hj => h j (mem_insert_of_mem hj)
    obtain ⟨C',N',hi⟩ := h i (mem_insert_self i I)
    refine ⟨max C C',max N N',hC.trans (le_max_left _ _),fun j hj => ?_⟩
    rcases mem_insert.mp hj with rfl | hj
    · exact hm _ _ _ _ _ (le_max_right _ _) (le_max_right _ _) hi
    · exact hm _ _ _ _ _ (le_max_left _ _) (le_max_left _ _) (hI j hj)

theorem pa_difPos {u w : ℕ → ℝ} (h : ∀ n, 0 < n → u n = w n) (K : ℕ) :
    ∀ n, 0 < n → dif2^[K] u n = dif2^[K] w n := by
  induction K with
  | zero => exact h
  | succ K ih =>
    intro n hn
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',dif2,dif2,ih n hn,ih (n+2) (by omega)]

variable {V : Type} [Fintype V] {R : Red V} {g : ℕ → (V → ℤ) → ℝ} {K : ℕ}

/-- Lo que suman los puntos que no están en una esquina mala. -/
theorem pa_buenos {D : (V → ℤ) → ℝ} {L : List (Cara V)} {C₀ : ℤ} {C : ℝ} {n K' : ℕ} {c : ℕ → ℝ}
    {Z : (V → ℤ) → Prop} (hn : 0 < n) (hC : 0 ≤ C) (hc : ∀ r, (#{x ∈ cajaT V K' n | pa_T r L C₀ n x} : ℝ) ≤
      c r*((n:ℝ)^Fintype.card V/(n:ℝ)^r))
    (h : ∀ x, ¬ Z x → ∃ r ≤ 3, pa_T r L C₀ n x ∧ |D x| ≤ C/(n:ℝ)^(3-r)) :
    |∑ x ∈ cajaT V K' n, if Z x then 0 else D x| ≤
      (∑ r ∈ range 4, C*c r)*((n:ℝ)^Fintype.card V/(n:ℝ)^3) := by
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have h1 (x : V → ℤ) : |if Z x then 0 else D x| ≤
      ∑ r ∈ range 4, if pa_T r L C₀ n x then C/(n:ℝ)^(3-r) else 0 := by
    have pos : ∀ r ∈ range 4, 0 ≤ if pa_T r L C₀ n x then C/(n:ℝ)^(3-r) else 0 := fun r _ => by
      split_ifs <;> positivity
    by_cases hZ : Z x
    · rw [if_pos hZ,abs_zero]; exact sum_nonneg pos
    · obtain ⟨r,hr,hT,hD⟩ := h x hZ
      rw [if_neg hZ]
      refine hD.trans ?_
      have := single_le_sum pos (mem_range.mpr (by omega : r < 4))
      rwa [if_pos hT] at this
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun x _ => h1 x).trans ?_)
  rw [sum_comm,sum_mul]
  refine sum_le_sum fun r hr => ?_
  have hr' : r ≤ 3 := by have := mem_range.mp hr; omega
  rw [← sum_filter,sum_const,nsmul_eq_mul]
  calc _ ≤ c r*((n:ℝ)^Fintype.card V/(n:ℝ)^r)*(C/(n:ℝ)^(3-r)) :=
        mul_le_mul_of_nonneg_right (hc r) (by positivity)
    _ = C*c r*((n:ℝ)^Fintype.card V/((n:ℝ)^r*(n:ℝ)^(3-r))) := by field_simp; ring
    _ = _ := by rw [← pow_add,Nat.add_sub_cancel' hr']

theorem pa_todasCaras {H : Cara V} (h : H ∈ R.caras) : H ∈ pa_todas R :=
  List.mem_append_left _ (List.mem_append_left _ h)

/-- Parejas de caras sin paso paralelo común. -/
def pa_parejas (R : Red V) : Finset (Cara V × Cara V) := (R.caras.toFinset ×ˢ R.caras.toFinset).filter fun p =>
  Libres p.1 p.2 ∧ ¬ ∃ s, R.licito s ∧ p.1.sube s = 0 ∧ p.2.sube s = 0

theorem pa_enParejas {p : Cara V × Cara V} : p ∈ pa_parejas R ↔ p.1 ∈ R.caras ∧ p.2 ∈ R.caras ∧
    Libres p.1 p.2 ∧ ¬ ∃ s, R.licito s ∧ p.1.sube s = 0 ∧ p.2.sube s = 0 := by
  simp only [pa_parejas,mem_filter,mem_product,List.mem_toFinset,and_assoc]

/-- Las fibras de las esquinas malas: la pareja y los dos valores. -/
def pa_fibras (R : Red V) (C₀ : ℤ) : Finset ((Cara V × Cara V) × (ℤ × ℤ)) :=
  pa_parejas R ×ˢ (Icc (-C₀) C₀ ×ˢ Icc (-C₀) C₀)

theorem pa_enFibras {C₀ : ℤ} {p : (Cara V × Cara V) × (ℤ × ℤ)} :
    p ∈ pa_fibras R C₀ ↔ p.1 ∈ pa_parejas R ∧ |p.2.1| ≤ C₀ ∧ |p.2.2| ≤ C₀ := by
  simp only [pa_fibras,mem_product,mem_Icc,abs_le]

def pa_enFibra (n : ℕ) (p : (Cara V × Cara V) × (ℤ × ℤ)) (x : V → ℤ) : Prop :=
  p.1.1.en n x = p.2.1 ∧ p.1.2.en n x = p.2.2

/-- Las esquinas malas son la unión de sus fibras. -/
theorem pa_malaIff {C₀ : ℤ} {n : ℕ} (x : V → ℤ) :
    pa_Mala R C₀ n x ↔ ∃ p ∈ pa_fibras R C₀, pa_enFibra n p x := by
  constructor
  · rintro ⟨F,hF,G,hG,hl,hs,cF,cG⟩
    exact ⟨((F,G),(F.en n x,G.en n x)),pa_enFibras.mpr ⟨pa_enParejas.mpr ⟨hF,hG,hl,hs⟩,cF,cG⟩,rfl,rfl⟩
  · rintro ⟨p,hp,e1,e2⟩
    obtain ⟨h1,h2,h3⟩ := pa_enFibras.mp hp
    obtain ⟨a,b,l,s⟩ := pa_enParejas.mp h1
    exact ⟨p.1.1,a,p.1.2,b,l,s,by rw [e1]; exact h2,by rw [e2]; exact h3⟩

/-- Lo que suman las esquinas malas, si cada fibra suma E como mucho y D está acotado. -/
theorem pa_malos {D : (V → ℤ) → ℝ} {C₀ : ℤ} {C E T : ℝ} {n K' : ℕ} (hD : ∀ x, |D x| ≤ C)
    (hC : 0 ≤ C) (hT : (#{x ∈ cajaT V K' n | pa_T 3 (pa_todas R) C₀ n x} : ℝ) ≤ T)
    (h : ∀ p ∈ pa_fibras R C₀, |∑ x ∈ cajaT V K' n, if pa_enFibra n p x then D x else 0| ≤ E) :
    |∑ x ∈ cajaT V K' n, if pa_Mala R C₀ n x then D x else 0| ≤ #(pa_fibras R C₀)*(E+C*T) := by
  rw [sum_congr rfl fun x _ => if_congr (pa_malaIff (R := R) x) rfl rfl]
  refine pa_union _ D (pa_T 3 (pa_todas R) C₀ n) (pa_enFibra n) ?_ _ h fun p hp q hq => ?_
  · rw [← sum_filter]
    calc _ ≤ ∑ x ∈ (cajaT V K' n).filter (pa_T 3 (pa_todas R) C₀ n), C := sum_le_sum fun x _ => hD x
      _ = C*#{x ∈ cajaT V K' n | pa_T 3 (pa_todas R) C₀ n x} := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := mul_le_mul_of_nonneg_left hT hC
  · obtain ⟨p1,p2,p3⟩ := pa_enFibras.mp hp
    obtain ⟨q1,q2,q3⟩ := pa_enFibras.mp hq
    obtain ⟨a,b,l,_⟩ := pa_enParejas.mp p1
    obtain ⟨a',b',_,_⟩ := pa_enParejas.mp q1
    exact pa_dosFibras (pa_todasCaras a) (pa_todasCaras b) (pa_todasCaras a') (pa_todasCaras b') l p2 p3 q2 q3

/-- La suma sin normalizar es O(n^d), y alguna diferencia iterada suya, O(n^(d-3)). -/
theorem pa_sumaBien (hc : ∀ n x, 0 < n → R.dentro n x → EnCaja K n x) (h0 : ∀ W ∈ R.muros ++ R.mallas, W.c ≠ 0)
    (hg : Regular R g) (hF : ∀ F ∈ R.caras, ∃ s, R.licito s ∧ F.sube s = 0)
    (hW : ∀ W ∈ R.muros, ∃ s, R.licito s ∧ W.sube s = 0)
    (hP : ∀ F ∈ R.caras, ∀ G ∈ R.caras, Libres F G →
      (∃ s, R.licito s ∧ F.sube s = 0 ∧ G.sube s = 0) ∨ EsquinaChica R K g F G) :
    ∃ Q, pa_Bien (Fintype.card V) Q fun n => ∑ x ∈ cajaT V K n, pa_f R g n x := by
  obtain ⟨L,C₀,C,N,hC,hcot⟩ := pa_cotas hg h0 hF hW
  obtain ⟨K',hK'⟩ := pa_soporteD (g := g) hc L
  choose c hc0 hcu using fun r => pa_recuento r (pa_todas R) C₀ K'
  obtain ⟨E,N₁,hE,hfib⟩ := pa_comun (pa_parejas R) (fun p C N => ∀ n ≥ N, 0 < n → ∀ u v : ℤ, |u| ≤ C₀.toNat →
      |v| ≤ C₀.toNat → |pa_fib p.1 p.2 u v (pa_D L (pa_f R g)) n| ≤ C*((n:ℝ)^Fintype.card V/(n:ℝ)^3))
    (fun p C C' N N' h1 h2 h n hn hp u v hu hv => (h n (h2.trans hn) hp u v hu hv).trans
      (mul_le_mul_of_nonneg_right h1 (by positivity)))
    (fun p hp => by
      obtain ⟨h1,h2,h3,h4⟩ := pa_enParejas.mp hp
      obtain ⟨C,N,_,h⟩ := pa_fibraD (g := g) h1 h2 h3 ((hP p.1 h1 p.2 h2 h3).resolve_left h4) hc L C₀.toNat
      exact ⟨C,N,h⟩)
  obtain ⟨k,hg⟩ := hg
  obtain ⟨C₁,_,N₂,hC₁,hr⟩ := hg 0
  obtain ⟨q,hq,hcaja⟩ := pa_recuento 0 ([] : List (Cara V)) 0 K
  let U : ℝ := #(pa_fibras R C₀)*(E+C*c 3)+∑ r ∈ range 4, C*c r
  have hU : 0 ≤ U := by
    have := sum_nonneg fun r (_ : r ∈ range 4) => mul_nonneg hC (hc0 r)
    have := hc0 3
    positivity
  refine ⟨L.length,q*C₁+U,max (max N N₁) N₂,by positivity,fun n hn hp => ⟨?_,?_⟩⟩
  · have hx : (0:ℝ) < n := by exact_mod_cast hp
    have h1 := hcaja n hp
    rw [filter_true_of_mem fun x _ => ⟨Fin.elim0,fun i => i.elim0,⟨Fin.elim0,by simp⟩,fun i => i.elim0⟩,
      pow_zero,div_one] at h1
    calc _ ≤ ∑ x ∈ cajaT V K n, C₁ := (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => by
            unfold pa_f
            split_ifs with h
            · exact (hr n (le_of_max_le_right hn) hp x).1 h
            · simpa using hC₁)
      _ = #(cajaT V K n)*C₁ := by rw [sum_const,nsmul_eq_mul]
      _ ≤ q*(n:ℝ)^Fintype.card V*C₁ := mul_le_mul_of_nonneg_right h1 hC₁
      _ = q*C₁*(n:ℝ)^Fintype.card V := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  · have hx : (0:ℝ) < n := by exact_mod_cast hp
    have hn' := le_of_max_le_left hn
    have hcn := hcot n (le_of_max_le_left hn') hp
    let D : (V → ℤ) → ℝ := pa_D L (pa_f R g) n
    have hD : Function.support D ⊆ cajaT V K' n := fun x hx => hK' n hp x hx
    have h1 : dif2^[L.length] (fun n => ∑ x ∈ cajaT V K n, pa_f R g n x) n =
        ∑ x ∈ cajaT V K' n, (if pa_Mala R C₀ n x then D x else 0) +
          ∑ x ∈ cajaT V K' n, if pa_Mala R C₀ n x then 0 else D x := by
      rw [pa_difPos (w := fun n => ∑ᶠ x, pa_f R g n x) (fun n hn => (finsum_eq_sum_of_support_subset _
        fun x hx => pa_soporte hc hn hx).symm) _ n hp,pa_traslada (pa_finF hc) L n hp,
        finsum_eq_sum_of_support_subset _ hD,← sum_add_distrib]
      refine sum_congr rfl fun x _ => ?_
      split_ifs <;> simp [D]
    have h2 := pa_malos (R := R) (D := D) (C₀ := C₀) (K' := K') (E := E*((n:ℝ)^Fintype.card V/(n:ℝ)^3))
      (fun x => (hcn x).1) hC (hcu 3 n hp) fun p hq => by
        obtain ⟨p1,p2,p3⟩ := pa_enFibras.mp hq
        have e : pa_fib p.1.1 p.1.2 p.2.1 p.2.2 (pa_D L (pa_f R g)) n =
            ∑ᶠ x, if pa_enFibra n p x then D x else 0 := finsum_congr fun x => if_congr Iff.rfl rfl rfl
        rw [← finsum_eq_sum_of_support_subset _ fun x hx => hD fun h => hx (by rw [h,ite_self]),← e]
        exact hfib p.1 p1 n (le_of_max_le_right hn') hp p.2.1 p.2.2 (by omega) (by omega)
    have h3 := pa_buenos (D := D) (Z := pa_Mala R C₀ n) hp hC (fun r => hcu r n hp) fun x => (hcn x).2
    rw [h1]
    refine (abs_add_le _ _).trans ((add_le_add h2 h3).trans ?_)
    calc _ = U*((n:ℝ)^Fintype.card V/(n:ℝ)^3) := by simp only [U]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith [mul_nonneg hq hC₁]) (by positivity)

/-- LEY CENTRAL. -/
theorem leyParalelos : LeyParalelos := by
  intro V _ R K g hc h0 hg hF hW hP
  obtain ⟨Q,h⟩ := pa_sumaBien hc h0 hg hF hW hP
  exact pa_factor h

end
end ReinasTercero
#print axioms ReinasTercero.leyParalelos
