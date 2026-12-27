import ReinasRecorte.Costes
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Productos ordenados a coste fijo. La serie guarda los coeficientes
complejos multiplicados ya por ρ^a. El primer eje es a y el segundo g.
Los grados cero se mantienen durante todas las convoluciones. -/
namespace ReinasRecorte
noncomputable section
open Finset ReinasOperador

theorem triangulo (N : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ a b, 0 ≤ f a b) :
    (∑ a ∈ range N, ∑ i ∈ range (a+1), f i (a-i)) ≤
      ∑ i ∈ range N, ∑ k ∈ range N, f i k := by
  let T : Finset (Σ _ : ℕ, ℕ) := (range N).sigma (fun a => range (a+1))
  let u : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 - x.2)
  have hinj : Set.InjOn u T := by
    rintro ⟨a,i⟩ hi ⟨b,j⟩ hj hij
    simp [T, u] at hi hj hij
    have : i = j := hij.1
    have : a = b := by omega
    subst b j
    rfl
  have hsub : T.image u ⊆ (range N) ×ˢ (range N) := by
    intro x hx
    obtain ⟨⟨a,i⟩, hi, rfl⟩ := mem_image.mp hx
    simp [T, u] at hi ⊢
    omega
  rw [sum_sigma' (σ := fun _ => ℕ) (range N) (fun a => range (a+1))
    (fun a i => f i (a-i)), ← sum_product (range N) (range N) (fun x => f x.1 x.2)]
  calc
    _ = ∑ x ∈ T.image u, f x.1 x.2 := by rw [sum_image hinj]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => hf x.1 x.2)

abbrev Serie2 := ℕ → ℕ → ℂ

def masa (N G : ℕ) (X : Serie2) : ℝ :=
  ∑ a ∈ range (N+1), ∑ g ∈ range (G+1), ‖X a g‖

def conv (X Y : Serie2) : Serie2 :=
  fun a g => ∑ i ∈ range (a+1), ∑ k ∈ range (g+1), X i k * Y (a-i) (g-k)

theorem masaNN (N G : ℕ) (X : Serie2) : 0 ≤ masa N G X :=
  sum_nonneg fun _ _ => sum_nonneg fun _ _ => norm_nonneg _

theorem masaConv (N G : ℕ) (X Y : Serie2) :
    masa N G (conv X Y) ≤ masa N G X * masa N G Y := by
  let f : ℕ → ℕ → ℝ := fun i j =>
    ∑ k ∈ range (G+1), ∑ l ∈ range (G+1), ‖X i k‖ * ‖Y j l‖
  have hf : ∀ i j, 0 ≤ f i j := fun _ _ =>
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  calc
    _ ≤ ∑ a ∈ range (N+1), ∑ i ∈ range (a+1), f i (a-i) := by
      apply sum_le_sum
      intro a _
      calc
        _ ≤ ∑ g ∈ range (G+1), ∑ i ∈ range (a+1), ∑ k ∈ range (g+1),
            ‖X i k‖ * ‖Y (a-i) (g-k)‖ := by
          apply sum_le_sum
          intro g _
          unfold conv
          refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
          simpa only [norm_mul] using
            (norm_sum_le (range (g+1)) (fun k => X i k * Y (a-i) (g-k)))
        _ ≤ _ := by
          rw [sum_comm]
          exact sum_le_sum fun i _ => triangulo (G+1)
            (fun k l => ‖X i k‖ * ‖Y (a-i) l‖)
            (fun _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ ≤ ∑ i ∈ range (N+1), ∑ j ∈ range (N+1), f i j := triangulo _ _ hf
    _ = _ := by
      unfold masa f
      rw [sum_mul]
      apply sum_congr rfl
      intro i _
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      rw [sum_mul]
      simp_rw [mul_sum]

def prodMarcas (V : ℕ → Serie2) : List ℕ → Serie2
  | [] => fun a g => if a = 0 ∧ g = 0 then 1 else 0
  | i::l => conv (V i) (prodMarcas V l)

def marca (U V : ℕ → Serie2) (j : ℕ) : Serie2 :=
  fun a g => U j a g + ∑ v ∈ Icc 1 j, ((-1 : ℂ)^(v-1) / (v:ℂ)) *
    ((ReinasCoste.composiciones v j).map fun c => prodMarcas V c a g).sum

theorem masaSuma (N G : ℕ) (X Y : Serie2) :
    masa N G (fun a g => X a g + Y a g) ≤ masa N G X + masa N G Y := by
  unfold masa
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro a _
  rw [← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le _ _

theorem masaFin {ι : Type*} (N G : ℕ) (S : Finset ι) (X : ι → Serie2) :
    masa N G (fun a g => ∑ i ∈ S, X i a g) ≤ ∑ i ∈ S, masa N G (X i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [masa]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (masaSuma N G (X i) (fun a g => ∑ k ∈ S, X k a g)).trans (add_le_add le_rfl ih)

theorem masaLista {ι : Type*} (N G : ℕ) (L : List ι) (X : ι → Serie2) (M : ℝ)
    (h : ∀ i ∈ L, masa N G (X i) ≤ M) :
    masa N G (fun a g => (L.map fun i => X i a g).sum) ≤ (L.length:ℝ) * M := by
  induction L with
  | nil => simp [masa]
  | cons i L ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm _ M]
    exact (masaSuma N G (X i) (fun a g => (L.map fun k => X k a g).sum)).trans
      (add_le_add (h i (by simp)) (ih (fun k hk => h k (by simp [hk]))))

theorem masaEscala (N G : ℕ) (z : ℂ) (h : ‖z‖ ≤ 1) (X : Serie2) :
    masa N G (fun a g => z * X a g) ≤ masa N G X := by
  apply sum_le_sum
  intro a _
  apply sum_le_sum
  intro g _
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) h

theorem masaProducto {N G H : ℕ} {V : ℕ → Serie2} {A s : ℝ}
    (hA : 0 ≤ A) (hs : 0 < s)
    (hV : ∀ i, 0 < i → i ≤ H → masa N G (V i) ≤ mayorante A s i)
    (L : List ℕ) (hp : ∀ i ∈ L, 0 < i) (hL : L.sum ≤ H) :
    masa N G (prodMarcas V L) ≤ mayorante A s L.sum := by
  induction L with
  | nil =>
    unfold masa
    rw [sum_eq_single 0]
    · rw [sum_eq_single 0]
      · simp [prodMarcas, mayorante]
      · intro g _ hg
        simp [prodMarcas, hg]
      · simp
    · intro a _ ha
      simp [prodMarcas, ha]
    · simp
  | cons i L ih =>
    rw [List.sum_cons] at hL ⊢
    rw [prodMarcas]
    have h1 := hV i (hp i (by simp)) (by omega)
    have h2 := ih (fun k hk => hp k (by simp [hk])) (by omega)
    exact (masaConv _ _ _ _).trans
      ((mul_le_mul h1 h2 (masaNN _ _ _) (costeNN hA hs _)).trans (costeProducto hA hs i L.sum))

set_option maxHeartbeats 700000 in
theorem masaMarca {N G H : ℕ} {U V : ℕ → Serie2} {C s : ℝ}
    (hC : 0 ≤ C) (hs : 0 < s)
    (hUV : ∀ i, 0 < i → i ≤ H → masa N G (U i) ≤ bruto C s i ∧ masa N G (V i) ≤ bruto C s i)
    (j : ℕ) (hj : 0 < j) (hH : j ≤ H) :
    masa N G (marca U V j) ≤ mayorante (baseCoste C) s j := by
  let A := baseBruta C
  have hA := baseBruta_nn hC
  let M := mayorante A s j
  have hM : 0 ≤ M := costeNN hA hs j
  let X := fun (v a g : ℕ) => ((-1 : ℂ)^(v-1) / (v:ℂ)) *
    ((ReinasCoste.composiciones v j).map fun c => prodMarcas V c a g).sum
  have hV : ∀ i, 0 < i → i ≤ H → masa N G (V i) ≤ mayorante A s i :=
    fun i hp hi => (hUV i hp hi).2.trans (costeBruto hC hs i)
  have hx : ∀ v ∈ Icc 1 j, masa N G (X v) ≤
      ((ReinasCoste.composiciones v j).length : ℝ) * M := by
    intro v hv
    have hv1 : (1:ℝ) ≤ v := by exact_mod_cast (mem_Icc.mp hv).1
    have hz : ‖(-1 : ℂ) ^ (v-1) / (v:ℂ)‖ ≤ 1 := by
      rw [norm_div, norm_pow, norm_neg, norm_one, one_pow, Complex.norm_natCast]
      exact div_le_one_of_le₀ hv1 (by positivity)
    refine (masaEscala N G _ hz (fun a g =>
      ((ReinasCoste.composiciones v j).map fun c => prodMarcas V c a g).sum)).trans ?_
    apply masaLista N G _ (prodMarcas V)
    intro c hc
    have hcj := ReinasCoste.ct_comp_suma v j c hc
    have hp := masaProducto hA hs hV c (costesPositivos v j c hc) (by rw [hcj]; exact hH)
    rw [hcj] at hp
    exact hp
  have cnt : (1:ℝ) + ∑ v ∈ Icc 1 j, ((ReinasCoste.composiciones v j).length:ℝ) ≤ 2 ^ j := by
    cases j with
    | zero => omega
    | succ k =>
      have hk : (1 : ℕ) + ∑ v ∈ Icc 1 (k+1), (ReinasCoste.composiciones v (k+1)).length
          ≤ 2 ^ (k+1) := by
        rw [longitudCostes, pow_succ]
        have : 0 < (2 : ℕ)^k := by positivity
        omega
      exact_mod_cast hk
  calc
    _ ≤ masa N G (U j) + masa N G (fun a g => ∑ v ∈ Icc 1 j, X v a g) :=
      masaSuma N G (U j) _
    _ ≤ M + ∑ v ∈ Icc 1 j, ((ReinasCoste.composiciones v j).length:ℝ)*M :=
      add_le_add ((hUV j hj hH).1.trans (costeBruto hC hs j))
        ((masaFin N G (Icc 1 j) X).trans (sum_le_sum hx))
    _ = (1 + ∑ v ∈ Icc 1 j, ((ReinasCoste.composiciones v j).length:ℝ))*M := by
      rw [add_mul, one_mul, sum_mul]
    _ ≤ 2 ^ j * M := mul_le_mul_of_nonneg_right cnt hM
    _ = _ := by unfold M A mayorante baseCoste; rw [mul_pow]; ring

/-- Datos de entrada. Las dos cotas se piden sólo para las sumas conexas
U y V antes de formar el logaritmo. -/
def DatosCoste (N J : ℕ) (C s : ℝ) (R : ℕ → ℕ → ℂ) : Prop :=
  ∃ U V : ℕ → Serie2,
    (∀ i, 0 < i → i ≤ costeMax N J →
      masa N (gradoAux N J) (U i) ≤ bruto C s i ∧
      masa N (gradoAux N J) (V i) ≤ bruto C s i) ∧
    ∀ i < costeMax N J - J, ∀ a < N,
      R i a = ∑ g ∈ range (gradoAux N J + 1), marca U V (J+1+i) (a+1) g

theorem cotaDeCostes {N J : ℕ} {C s : ℝ} {R : ℕ → ℕ → ℂ}
    (hC : 0 ≤ C) (hs : 0 < s) (h : DatosCoste N J C s R) :
    ∀ i < costeMax N J - J, (∑ a ∈ range N, ‖R i a‖) ≤
      mayorante (baseCoste C) s (J+1+i) := by
  obtain ⟨U, V, hUV, hR⟩ := h
  intro i hi
  let X := marca U V (J+1+i)
  apply le_trans _ (masaMarca hC hs hUV (J+1+i) (by omega) (by omega))
  change _ ≤ masa N (gradoAux N J) X
  unfold masa
  rw [sum_range_succ']
  apply le_add_of_le_of_nonneg _ (sum_nonneg fun _ _ => norm_nonneg _)
  apply sum_le_sum
  intro a ha
  rw [hR i hi a (mem_range.mp ha)]
  exact norm_sum_le _ _

end
end ReinasRecorte
