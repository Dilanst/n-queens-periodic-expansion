import ReinasMalla.MallaR8Meta
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! # La clase de funciones mansas: operaciones elementales. Todo demostrado, sin la ley de la suma. -/
namespace ReinasMalla
open Finset ReinasCoste
noncomputable section
open scoped Classical

variable {V W : Type} [Fintype V] [Fintype W] {S : ℕ} {f g : ℕ → (V → ℤ) → ℝ}

/-! ## Cotas en una caja -/

def cajaR (V : Type) [Fintype V] (K : ℕ) : Set (ℝ × (V → ℝ)) :=
  Set.Icc 0 1 ×ˢ Set.pi Set.univ fun _ => Set.Icc (-(K:ℝ)) K

theorem puntoCaja {K n : ℕ} (hn : 0 < n) {x : V → ℤ} (hx : EnCaja K n x) : punto n x ∈ cajaR V K := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  refine ⟨⟨by simp [punto],by simpa [punto] using inv_le_one_of_one_le₀ h1⟩,fun v _ => ?_⟩
  have h : |(x v:ℝ)| ≤ K*n := by exact_mod_cast hx v
  rw [abs_le] at h
  constructor
  · simp only [punto,le_div_iff₀ hp]; linarith [h.1]
  · simp only [punto,div_le_iff₀ hp]; linarith [h.2]

theorem cotaPeso (K : ℕ) {G : ℝ × (V → ℝ) → ℝ} (hG : Continuous G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ cajaR V K, |G z| ≤ C := by
  have hc : IsCompact (cajaR V K) := isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn hG.continuousOn
  exact ⟨max C 0,le_max_right _ _,fun z hz => (hC z hz).trans (le_max_left _ _)⟩

theorem uno_sobre {n : ℕ} (hn : 0 < n) : 0 ≤ 1/(n:ℝ) ∧ 1/(n:ℝ) ≤ 1 := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact ⟨by positivity,by simpa using inv_le_one_of_one_le₀ h1⟩

theorem cotaPieza (K : ℕ) {π : Pieza V} (h : π.Lisa S) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, 0 < n → ∀ x, EnCaja K n x → |π.valor n x| ≤ C * (1/(n:ℝ))^π.grado ∧ |π.valor n x| ≤ C := by
  obtain ⟨C,hC,hb⟩ := cotaPeso K h.continuous
  refine ⟨C,hC,fun n hn x hx => ?_⟩
  obtain ⟨h0,h1⟩ := uno_sobre hn
  have h : |π.valor n x| ≤ C * (1/(n:ℝ))^π.grado := by
    unfold Pieza.valor
    split_ifs
    · rw [abs_mul,abs_of_nonneg (pow_nonneg h0 _),mul_comm]
      exact mul_le_mul_of_nonneg_right (hb _ (puntoCaja hn hx)) (pow_nonneg h0 _)
    · simpa using mul_nonneg hC (pow_nonneg h0 _)
  exact ⟨h,h.trans (mul_le_of_le_one_right hC (pow_le_one₀ h0 h1))⟩

theorem cotaLista (K : ℕ) (L : List (Pieza V)) (h : ∀ π ∈ L, π.Lisa S) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ n, 0 < n → ∀ x, EnCaja K n x → |(L.map fun π => π.valor n x).sum| ≤ C := by
  induction L with
  | nil => exact ⟨0,le_rfl,fun n _ x _ => by simp⟩
  | cons π L ih =>
    obtain ⟨C,hC,h1⟩ := cotaPieza K (h π List.mem_cons_self)
    obtain ⟨D,hD,h2⟩ := ih fun σ hσ => h σ (List.mem_cons_of_mem _ hσ)
    refine ⟨C+D,add_nonneg hC hD,fun n hn x hx => ?_⟩
    simp only [List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h1 n hn x hx).2 (h2 n hn x hx))

theorem divPot {n : ℕ} (hn : 0 < n) {C : ℝ} (hC : 0 ≤ C) (S : ℕ) : C/(n:ℝ)^S ≤ C := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  exact div_le_self hC (one_le_pow₀ h1)

theorem MansaS.cota (h : MansaS S f) (K : ℕ) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧
    ∀ n ≥ N, 0 < n → ∀ x, EnCaja K n x → |f n x| ≤ C := by
  obtain ⟨L,C,N,hL,hC,hf⟩ := h K
  obtain ⟨D,hD,hd⟩ := cotaLista K L hL
  refine ⟨C+D,N,add_nonneg hC hD,fun n hn hp x hx => ?_⟩
  have h1 := (hf n hn hp x hx).trans (divPot hp hC S)
  have h2 := hd n hp x hx
  calc |f n x| = |(f n x - (L.map fun π => π.valor n x).sum) + (L.map fun π => π.valor n x).sum| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

/-! ## Igualdad eventual, sumas y productos -/

theorem MansaS.cambia (h : MansaS S f)
    (e : ∀ K, ∃ N, ∀ n ≥ N, 0 < n → ∀ x, EnCaja K n x → g n x = f n x) : MansaS S g := by
  intro K
  obtain ⟨L,C,N,hL,hC,hf⟩ := h K
  obtain ⟨M,hM⟩ := e K
  refine ⟨L,C,max M N,hL,hC,fun n hn hp x hx => ?_⟩
  rw [hM n (le_of_max_le_left hn) hp x hx]
  exact hf n (le_of_max_le_right hn) hp x hx

theorem MansaS.igual (h : MansaS S f) (e : ∀ n, 0 < n → ∀ x, g n x = f n x) : MansaS S g :=
  h.cambia fun _ => ⟨0,fun n _ hp x _ => e n hp x⟩

/-- Basta aproximar por funciones mansas con error O(n^(-S)). -/
theorem MansaS.aprox (h : MansaS S f)
    (e : ∀ K, ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ x, EnCaja K n x → |g n x - f n x| ≤ C/(n:ℝ)^S) :
    MansaS S g := by
  intro K
  obtain ⟨L,C,N,hL,hC,hf⟩ := h K
  obtain ⟨D,M,hD,hM⟩ := e K
  refine ⟨L,D+C,max M N,hL,add_nonneg hD hC,fun n hn hp x hx => ?_⟩
  have h1 := hM n (le_of_max_le_left hn) hp x hx
  have h2 := hf n (le_of_max_le_right hn) hp x hx
  rw [add_div]
  calc _ = |(g n x - f n x) + (f n x - (L.map fun π => π.valor n x).sum)| := by ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add h1 h2)

theorem MansaS.mas (hf : MansaS S f) (hg : MansaS S g) : MansaS S (fun n x => f n x + g n x) := by
  intro K
  obtain ⟨L,C,N,hL,hC,h1⟩ := hf K
  obtain ⟨M,D,R,hM,hD,h2⟩ := hg K
  refine ⟨L++M,C+D,max N R,?_,add_nonneg hC hD,fun n hn hp x hx => ?_⟩
  · intro π hπ
    exact (List.mem_append.mp hπ).elim (hL π) (hM π)
  have a := h1 n (le_of_max_le_left hn) hp x hx
  have b := h2 n (le_of_max_le_right hn) hp x hx
  rw [List.map_append,List.sum_append,add_div]
  calc _ = |(f n x - (L.map fun π => π.valor n x).sum) + (g n x - (M.map fun π => π.valor n x).sum)| := by
        ring_nf
    _ ≤ _ := (abs_add_le _ _).trans (add_le_add a b)

/-- Producto de piezas. -/
def Pieza.por (π σ : Pieza V) : Pieza V := ⟨π.region ++ σ.region,π.grado+σ.grado,fun z => π.peso z * σ.peso z⟩

theorem Pieza.por_valor (π σ : Pieza V) (n : ℕ) (x : V → ℤ) :
    (π.por σ).valor n x = π.valor n x * σ.valor n x := by
  unfold Pieza.valor Pieza.por
  simp only [List.mem_append,or_imp,forall_and]
  by_cases h1 : ∀ a ∈ π.region, a.vale n x
  · by_cases h2 : ∀ a ∈ σ.region, a.vale n x
    · rw [if_pos ⟨h1,h2⟩,if_pos h1,if_pos h2,pow_add]; ring
    · rw [if_neg fun h => h2 h.2,if_neg h2,mul_zero]
  · rw [if_neg fun h => h1 h.1,if_neg h1,zero_mul]

theorem Pieza.Lisa.por {π σ : Pieza V} (h1 : π.Lisa S) (h2 : σ.Lisa S) : (π.por σ).Lisa S := by
  have a : ((S-(π.grado+σ.grado):ℕ):ℕ∞) ≤ ((S-π.grado:ℕ):ℕ∞) := by exact_mod_cast (by omega)
  have b : ((S-(π.grado+σ.grado):ℕ):ℕ∞) ≤ ((S-σ.grado:ℕ):ℕ∞) := by exact_mod_cast (by omega)
  exact (h1.of_le (by exact_mod_cast a)).mul (h2.of_le (by exact_mod_cast b))

theorem sumaProducto (L M : List (Pieza V)) (n : ℕ) (x : V → ℤ) :
    ((L.flatMap fun π => M.map fun σ => π.por σ).map fun π => π.valor n x).sum =
      (L.map fun π => π.valor n x).sum * (M.map fun π => π.valor n x).sum := by
  induction L with
  | nil => simp
  | cons π L ih =>
    rw [List.flatMap_cons,List.map_append,List.sum_append,ih,List.map_cons,List.sum_cons,add_mul]
    congr 1
    rw [List.map_map,← List.sum_map_mul_left]
    exact congrArg List.sum (List.map_congr_left fun σ _ => π.por_valor σ n x)

theorem MansaS.por (hf : MansaS S f) (hg : MansaS S g) : MansaS S (fun n x => f n x * g n x) := by
  intro K
  obtain ⟨L,C,N,hL,hC,h1⟩ := hf K
  obtain ⟨M,D,R,hM,hD,h2⟩ := hg K
  obtain ⟨B,T,hB,hb⟩ := hg.cota K
  obtain ⟨A,hA,ha⟩ := cotaLista K L hL
  refine ⟨L.flatMap fun π => M.map fun σ => π.por σ,C*B+A*D,max T (max N R),?_,by positivity,
    fun n hn hp x hx => ?_⟩
  · intro π hπ
    obtain ⟨σ,hσ,hπ⟩ := List.mem_flatMap.mp hπ
    obtain ⟨τ,hτ,rfl⟩ := List.mem_map.mp hπ
    exact (hL σ hσ).por (hM τ hτ)
  have a := h1 n ((le_max_left _ _).trans (le_of_max_le_right hn)) hp x hx
  have b := h2 n ((le_max_right _ _).trans (le_of_max_le_right hn)) hp x hx
  have c := hb n (le_of_max_le_left hn) hp x hx
  have d := ha n hp x hx
  rw [sumaProducto]
  set u := (L.map fun π => π.valor n x).sum
  set v := (M.map fun π => π.valor n x).sum
  have hq : (0:ℝ) ≤ C/(n:ℝ)^S := by positivity
  calc _ = |(f n x - u)*g n x + u*(g n x - v)| := by ring_nf
    _ ≤ |f n x - u| * |g n x| + |u| * |g n x - v| := by
      rw [← abs_mul,← abs_mul]; exact abs_add_le _ _
    _ ≤ C/(n:ℝ)^S * B + A * (D/(n:ℝ)^S) :=
      add_le_add (mul_le_mul a c (abs_nonneg _) hq) (mul_le_mul d b (abs_nonneg _) hA)
    _ = _ := by ring

/-! ## Piezas sueltas -/

theorem mansaPieza (π : Pieza V) (h : π.Lisa S) : MansaS S (fun n x => π.valor n x) := fun _ =>
  ⟨[π],0,0,by simpa using h,le_rfl,fun n _ _ x _ => by simp⟩

/-- Un peso global sin región. -/
theorem mansaPeso {G : ℝ × (V → ℝ) → ℝ} (h : ContDiff ℝ (S:ℕ∞) G) : MansaS S (fun n x => G (punto n x)) :=
  (mansaPieza ⟨[],0,G⟩ (by simpa [Pieza.Lisa] using h)).igual fun n _ x => by simp [Pieza.valor]

theorem mansaCte (c : ℝ) : MansaS S (fun _ (_ : V → ℤ) => c) := mansaPeso (G := fun _ => c) contDiff_const

theorem mansaPot (k : ℕ) : MansaS S (fun n (_ : V → ℤ) => (1/(n:ℝ))^k) :=
  (mansaPieza ⟨[],k,fun _ => 1⟩ contDiff_const).igual fun n _ x => by simp [Pieza.valor]

theorem mansaRegion (R : List (Atomo V)) :
    MansaS S (fun n x => if ∀ a ∈ R, a.vale n x then 1 else 0) :=
  (mansaPieza ⟨R,0,fun _ => 1⟩ contDiff_const).igual fun n _ x => by simp [Pieza.valor]

theorem MansaS.escala (h : MansaS S f) (c : ℝ) : MansaS S (fun n x => c * f n x) := (mansaCte c).por h

theorem MansaS.menos (hf : MansaS S f) (hg : MansaS S g) : MansaS S (fun n x => f n x - g n x) :=
  (hf.mas (hg.escala (-1))).igual fun n _ x => by ring

theorem MansaS.suma {ι : Type} (s : Finset ι) {u : ι → ℕ → (V → ℤ) → ℝ} (h : ∀ i ∈ s, MansaS S (u i)) :
    MansaS S (fun n x => ∑ i ∈ s, u i n x) := by
  induction s using Finset.induction_on with
  | empty => simpa using mansaCte (V := V) (S := S) 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).mas (ih fun j hj => h j (mem_insert_of_mem hj))

theorem MansaS.producto {ι : Type} (s : Finset ι) {u : ι → ℕ → (V → ℤ) → ℝ} (h : ∀ i ∈ s, MansaS S (u i)) :
    MansaS S (fun n x => ∏ i ∈ s, u i n x) := by
  induction s using Finset.induction_on with
  | empty => simpa using mansaCte (V := V) (S := S) 1
  | @insert i s hi ih =>
    simp only [prod_insert hi]
    exact (h i (mem_insert_self _ _)).por (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Si f es mansa de nivel S' ≥ S, lo es de nivel S. -/
theorem MansaS.baja {T : ℕ} (h : MansaS T f) (hS : S ≤ T) : MansaS S f := by
  intro K
  obtain ⟨L,C,N,hL,hC,hf⟩ := h K
  refine ⟨L,C,N,fun π hπ => (hL π hπ).of_le ?_,hC,fun n hn hp x hx => (hf n hn hp x hx).trans ?_⟩
  · have : S-π.grado ≤ T-π.grado := by omega
    exact_mod_cast this
  · have h1 : (1:ℝ) ≤ n := by exact_mod_cast hp
    exact div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_right₀ h1 hS)

end
end ReinasMalla
