import ReinasTercero.TerceroMeta

/-! # Los pesos regulares se conservan por sumas, productos, errores O(1/n³) y cambios de etiquetas -/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option maxHeartbeats 1000000
set_option linter.unusedSectionVars false

variable {V W : Type} [Fintype V] [Fintype W]
variable {E F G : Type} [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedAddCommGroup G]
variable [NormedSpace ℝ E] [NormedSpace ℝ F] [NormedSpace ℝ G]

/-! ## 1. Diferencias de una sucesión -/

def dif1 (a : ℕ → E) (i : ℕ) : E := a (i+1) - a i

theorem quietoSucesion (g : ℕ → (V → ℤ) → E) (x : V → ℤ) (n k i : ℕ) :
    (avance fun _ => 0)^[k] g (n+2*i) x = dif1^[k] (fun i => g (n+2*i) x) i := by
  induction k generalizing g i with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply,ih]
    refine congrArg (fun h => dif1^[k] h i) (funext fun j => ?_)
    simp only [avance,dif1,add_zero]
    rfl

theorem quietoCero (g : ℕ → (V → ℤ) → E) (x : V → ℤ) (n k : ℕ) :
    (avance fun _ => 0)^[k] g n x = dif1^[k] (fun i => g (n+2*i) x) 0 := quietoSucesion g x n k 0

theorem difCota {a : ℕ → E} {A : ℝ} {K : ℕ} (h : ∀ i ≤ K, ‖a i‖ ≤ A) (k : ℕ) :
    ∀ i, i+k ≤ K → ‖dif1^[k] a i‖ ≤ 2^k*A := by
  induction k generalizing a A K with
  | zero => intro i hi; simpa using h i (by omega)
  | succ k ih =>
    intro i hi
    rw [Function.iterate_succ_apply]
    have h1 : ∀ j ≤ K-1, ‖dif1 a j‖ ≤ 2*A := fun j hj => by
      have := (norm_sub_le (a (j+1)) (a j)).trans (add_le_add (h (j+1) (by omega)) (h j (by omega)))
      simp only [dif1]; linarith
    calc _ ≤ 2^k*(2*A) := ih h1 i (by omega)
      _ = _ := by ring

theorem difMas (a b : ℕ → E) (k i : ℕ) : dif1^[k] (fun i => a i + b i) i = dif1^[k] a i + dif1^[k] b i := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    simp only [Function.iterate_succ_apply]
    rw [← ih]
    refine congrArg (fun h => dif1^[k] h i) (funext fun j => ?_)
    simp only [dif1]; abel

/-- Regla del producto para diferencias altas, sólo con cotas. -/
theorem difPor (β : E →L[ℝ] F →L[ℝ] G) (p q : ℕ) : ∃ c : ℝ, 0 ≤ c ∧ ∀ (K : ℕ) (a : ℕ → E) (b : ℕ → F) (A : ℝ)
    (ε : ℝ), 0 ≤ A → 0 ≤ ε → (∀ i ≤ K, ‖a i‖ ≤ A) → (∀ i ≤ K, ‖b i‖ ≤ A) → (∀ i, i+p ≤ K → ‖dif1^[p] a i‖ ≤ ε) →
    (∀ i, i+q ≤ K → ‖dif1^[q] b i‖ ≤ ε) → ∀ i, i+(p+q) ≤ K → ‖dif1^[p+q] (fun i => β (a i) (
      b i)) i‖ ≤ c*(A*ε) := by
  induction p generalizing q with
  | zero =>
    refine ⟨2^q*‖β‖,by positivity,fun K a b A ε hA hε ha hb hp _ i hi => ?_⟩
    have h1 : ∀ j ≤ K, ‖β (a j) (b j)‖ ≤ ‖β‖*(ε*A) := fun j hj => by
      have h2 := hp j (by omega)
      rw [Function.iterate_zero_apply] at h2
      calc _ ≤ ‖β‖*‖a j‖*‖b j‖ := β.le_opNorm₂ _ _
        _ ≤ ‖β‖*ε*A := by gcongr; exact hb j hj
        _ = _ := by ring
    have := difCota h1 q i (by omega)
    rw [Nat.zero_add]
    calc _ ≤ 2^q*(‖β‖*(ε*A)) := this
      _ = _ := by ring
  | succ p ihp =>
    induction q with
    | zero =>
      refine ⟨2^(p+1)*‖β‖,by positivity,fun K a b A ε hA hε ha hb _ hq i hi => ?_⟩
      have h1 : ∀ j ≤ K, ‖β (a j) (b j)‖ ≤ ‖β‖*(A*ε) := fun j hj => by
        have h2 := hq j (by omega)
        rw [Function.iterate_zero_apply] at h2
        calc _ ≤ ‖β‖*‖a j‖*‖b j‖ := β.le_opNorm₂ _ _
          _ ≤ ‖β‖*A*ε := by gcongr; exact ha j hj
          _ = _ := by ring
      rw [Nat.add_zero]
      calc _ ≤ 2^(p+1)*(‖β‖*(A*ε)) := difCota h1 (p+1) i (by omega)
        _ = _ := by ring
    | succ q ihq =>
      obtain ⟨c1,hc1,h1⟩ := ihp (q+1)
      obtain ⟨c2,hc2,h2⟩ := ihq
      refine ⟨2*c1+2*c2,by positivity,fun K a b A ε hA hε ha hb hp hq i hi => ?_⟩
      have e : dif1 (fun i => β (a i) (b i)) = fun i => β (dif1 a i) (b (i+1)) + β (a i) (dif1 b i) := by
        funext j
        simp only [dif1,map_sub,ContinuousLinearMap.sub_apply]
        abel
      have sh (k j : ℕ) : dif1^[k] (fun i => b (i+1)) j = dif1^[k] b (j+1) := by
        induction k generalizing j with
        | zero => rfl
        | succ k ih => rw [Function.iterate_succ_apply',Function.iterate_succ_apply',dif1,dif1,ih,ih]
      rw [show p+1+(q+1) = (p+(q+1))+1 by omega,Function.iterate_succ_apply,e,difMas]
      have u := h1 (K-1) (dif1 a) (fun i => b (i+1)) (2*A) ε (by linarith) hε
        (fun j hj => by
          have := (norm_sub_le (a (j+1)) (a j)).trans (add_le_add (ha (j+1) (by omega)) (ha j (by omega)))
          simp only [dif1]; linarith)
        (fun j hj => (hb _ (by omega)).trans (by linarith))
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hp j (by omega))
        (fun j hj => by rw [sh]; exact hq _ (by omega)) i (by omega)
      have w := h2 (K-1) a (dif1 b) (2*A) ε (by linarith) hε
        (fun j hj => (ha j (by omega)).trans (by linarith))
        (fun j hj => by
          have := (norm_sub_le (b (j+1)) (b j)).trans (add_le_add (hb (j+1) (by omega)) (hb j (by omega)))
          simp only [dif1]; linarith)
        (fun j hj => hp j (by omega))
        (fun j hj => by rw [← Function.iterate_succ_apply]; exact hq j (by omega)) i (by omega)
      rw [show p+1+q = p+(q+1) by omega] at w
      calc _ ≤ c1*(2*A*ε) + c2*(2*A*ε) := (norm_add_le _ _).trans (add_le_add u w)
        _ = _ := by ring

/-! ## 2. Muros vistos desde otro tablero -/

/-- Cota de lo que cambian las formas de una lista cuando n sube 2 i con las etiquetas quietas. -/
def deriva (L : List (Cara V)) : ℤ := (L.map fun W => 2*|W.a|).sum

theorem derivaCota {L : List (Cara V)} {W : Cara V} (h : W ∈ L) : 2*|W.a| ≤ deriva L := by
  unfold deriva
  exact List.single_le_sum (by
    intro x hx
    obtain ⟨U,_,rfl⟩ := List.mem_map.mp hx
    positivity) _ (List.mem_map.mpr ⟨W,h,rfl⟩)

theorem derivaPos (L : List (Cara V)) : 0 ≤ deriva L := by
  unfold deriva
  refine List.sum_nonneg fun x hx => ?_
  obtain ⟨U,_,rfl⟩ := List.mem_map.mp hx
  positivity

theorem lejosQuieto {L : List (Cara V)} {W : Cara V} (h : W ∈ L) {M : ℤ} {n k i : ℕ} {x : V → ℤ} (hi : i ≤ k)
    (hW : M + k*deriva L < |W.en n x|) : M < |W.en (n+2*i) x| := by
  have e : W.en (n+2*i) x = W.en n x + 2*W.a*i := by
    unfold Cara.en afin; push_cast; ring
  have h1 : |2*W.a*(i:ℤ)| ≤ k*deriva L := by
    rw [abs_mul,abs_mul,abs_two,Nat.abs_cast,mul_comm]
    exact mul_le_mul (by exact_mod_cast hi) (derivaCota h) (by positivity) (by positivity)
  have h2 := abs_sub_abs_le_abs_sub (W.en n x) (-(2*W.a*(i:ℤ)))
  rw [abs_neg,sub_neg_eq_add,← e] at h2
  linarith

/-! ## 3. Producto y suma -/

variable {c : List (Cara V)} {p : List ((V → ℤ) × ℤ)} {M₁ M₂ m₁ m₂ : List (Cara V)}
variable {f : ℕ → (V → ℤ) → E} {g : ℕ → (V → ℤ) → F}

theorem masDiv {C : ℝ} (hC : 0 ≤ C) {n k : ℕ} (hn : 0 < n) (i : ℕ) : C/((n+i:ℕ):ℝ)^k ≤ C/(n:ℝ)^k := by
  have : (0:ℝ) < n := by exact_mod_cast hn
  exact div_le_div_of_nonneg_left hC (by positivity) (by gcongr; omega)

theorem Regular.por (β : E →L[ℝ] F →L[ℝ] G) (hf : Regular ⟨c,p,M₁,m₁⟩ f) (hg : Regular ⟨c,p,M₂,m₂⟩ g) :
    Regular ⟨c,p,M₁++M₂,m₁++m₂⟩ fun n x => β (f n x) (g n x) := by
  obtain ⟨k₁,hf⟩ := hf
  obtain ⟨k₂,hg⟩ := hg
  refine ⟨k₁+k₂,fun B => ?_⟩
  obtain ⟨C₁,Q₁,N₁,hC₁,h₁⟩ := hf B
  obtain ⟨C₂,Q₂,N₂,hC₂,h₂⟩ := hg B
  obtain ⟨κ,hκ,hd⟩ := difPor β k₁ k₂
  let A := C₁+C₂
  have hA : 0 ≤ A := add_nonneg hC₁ hC₂
  have l1 : C₁ ≤ A := le_add_of_nonneg_right hC₂
  have l2 : C₂ ≤ A := le_add_of_nonneg_left hC₁
  let L := M₁++M₂++(m₁++m₂)
  let Q := max Q₁ Q₂ + (k₁+k₂:ℕ)*deriva L
  have hL := derivaPos L
  have hQ1 : Q₁ ≤ Q := (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
  have hQ2 : Q₂ ≤ Q := (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  refine ⟨‖β‖*(A*A)*4+κ*(A*A),Q,max N₁ N₂,by positivity,fun n hn hp' x => ?_⟩
  have n1 : N₁ ≤ n := le_of_max_le_left hn
  have n2 : N₂ ≤ n := le_of_max_le_right hn
  have hx : (0:ℝ) < n := by exact_mod_cast hp'
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hp'
  have aux : 0 ≤ ‖β‖*(A*A) := by positivity
  have auy : 0 ≤ κ*(A*A) := by positivity
  have bil {u : E} {v : F} {s t : ℝ} (hs : 0 ≤ s) (hu : ‖u‖ ≤ s) (hv : ‖v‖ ≤ t) : ‖β u v‖ ≤ ‖β‖*(s*t) := by
    calc _ ≤ ‖β‖*‖u‖*‖v‖ := β.le_opNorm₂ _ _
      _ ≤ ‖β‖*s*t := by gcongr
      _ = _ := by ring
  obtain ⟨f0,f1,f2,f3⟩ := h₁ n n1 hp' x
  obtain ⟨g0,g1,g2,g3⟩ := h₂ n n2 hp' x
  refine ⟨fun hd0 => ?_,fun s hs hl ha hb => ?_,fun s t hs ht hl hl' ha hb hb' hc hW => ?_,fun hd0 hW => ?_⟩
  · refine (bil hA ((f0 hd0).trans l1) ((g0 hd0).trans l2)).trans ?_
    linarith
  · have e : avance s (fun n x => β (f n x) (g n x)) n x =
        β (avance s f n x) (g (n+2) fun v => x v + s v) + β (f n x) (avance s g n x) := by
      simp only [avance,map_sub,ContinuousLinearMap.sub_apply]; abel
    have q1 := f1 s hs hl ha hb
    have q2 := g1 s hs hl ha hb
    have q3 := (h₂ (n+2) (by omega) (by omega) fun v => x v + s v).1 hb
    rw [e]
    calc _ ≤ ‖β‖*(A/n*A) + ‖β‖*(A*(A/n)) := (norm_add_le _ _).trans (add_le_add
          (bil (by positivity) (q1.trans (div_le_div_of_nonneg_right l1 hx.le)) (q3.trans l2))
          (bil hA ((f0 ha).trans l1) (q2.trans (div_le_div_of_nonneg_right l2 hx.le))))
      _ = (‖β‖*(A*A)*2)/n := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) hx.le
  · have e : avance t (avance s fun n x => β (f n x) (g n x)) n x =
        β (avance t (avance s f) n x) (g (n+4) fun v => x v + s v + t v) +
        β (avance s f n x) (avance t g (n+2) fun v => x v + s v) +
        β (avance t f n x) (avance s g (n+2) fun v => x v + t v) + β (f n x) (avance t (avance s g) n x) := by
      have r : (fun v => x v + t v + s v) = fun v => x v + s v + t v := by funext v; ring
      simp only [avance,map_sub,ContinuousLinearMap.sub_apply,r]; abel
    have w1 := fun W hW' => hW W (List.mem_append_left _ hW')
    have w2 := fun W hW' => hW W (List.mem_append_right _ hW')
    have q1 := f2 s t hs ht hl hl' ha hb hb' hc fun W h => (w1 W h).imp (hQ1.trans_lt ·) id
    have q2 := g2 s t hs ht hl hl' ha hb hb' hc fun W h => (w2 W h).imp (hQ2.trans_lt ·) id
    have q3 := (h₂ (n+4) (by omega) (by omega) fun v => x v + s v + t v).1 hc
    have hc' : (⟨c,p,M₂,m₂⟩ : Red V).dentro (n+2+2) fun v => x v + t v + s v := by
      have r : (fun v => x v + t v + s v) = fun v => x v + s v + t v := by funext v; ring
      rw [r]; exact hc
    have q4 := (h₂ (n+2) (by omega) (by omega) fun v => x v + s v).2.1 t ht hl' hb hc
    have q5 := (h₂ (n+2) (by omega) (by omega) fun v => x v + t v).2.1 s hs hl hb' hc'
    have q6 := f1 s hs hl ha hb
    have q7 := f1 t ht hl' ha hb'
    have d1 : C₂/((n+2:ℕ):ℝ) ≤ A/n := by
      have := masDiv (k := 1) hC₂ hp' 2
      rw [pow_one,pow_one] at this
      exact this.trans (div_le_div_of_nonneg_right l2 hx.le)
    rw [e]
    calc _ ≤ ‖β‖*(A/(n:ℝ)^2*A) + ‖β‖*(A/n*(A/n)) + ‖β‖*(A/n*(A/n)) + ‖β‖*(A*(A/(n:ℝ)^2)) := by
          refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add
            ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)) ?_)
          · exact bil (by positivity) (q1.trans (div_le_div_of_nonneg_right l1 (by positivity))) (q3.trans l2)
          · exact bil (by positivity) (q6.trans (div_le_div_of_nonneg_right l1 hx.le)) (q4.trans d1)
          · exact bil (by positivity) (q7.trans (div_le_div_of_nonneg_right l1 hx.le)) (q5.trans d1)
          · exact bil hA ((f0 ha).trans l1) (q2.trans (div_le_div_of_nonneg_right l2 (by positivity)))
      _ = (‖β‖*(A*A)*4)/(n:ℝ)^2 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)
  · have hin (i : ℕ) (hi : i ≤ k₁+k₂) := hd0 i hi
    have lej (i : ℕ) (hi : i ≤ k₁+k₂) (W : Cara V) (h : W ∈ L) : max Q₁ Q₂ < |W.en (n+2*i) x| :=
      lejosQuieto h hi (hW W h)
    rw [quietoCero]
    refine (hd (k₁+k₂) (fun i => f (n+2*i) x) (fun i => g (n+2*i) x) A (A/(n:ℝ)^3) hA (by positivity)
      (fun i hi => ((h₁ (n+2*i) (by omega) (by omega) x).1 (hin i hi)).trans l1)
      (fun i hi => ((h₂ (n+2*i) (by omega) (by omega) x).1 (hin i hi)).trans l2) (fun i hi => ?_)
      (fun i hi => ?_) 0 (by omega)).trans ?_
    · rw [← quietoSucesion]
      refine ((h₁ (n+2*i) (by omega) (by omega) x).2.2.2 (fun j hj => ?_) fun W h => ?_).trans
        ((masDiv hC₁ hp' _).trans (div_le_div_of_nonneg_right l1 (by positivity)))
      · have := hin (i+j) (by omega)
        rwa [show n+2*(i+j) = n+2*i+2*j by ring] at this
      · refine (le_max_left _ _).trans_lt (lej i (by omega) W ?_)
        simp only [L,List.mem_append] at h ⊢
        tauto
    · rw [← quietoSucesion]
      refine ((h₂ (n+2*i) (by omega) (by omega) x).2.2.2 (fun j hj => ?_) fun W h => ?_).trans
        ((masDiv hC₂ hp' _).trans (div_le_div_of_nonneg_right l2 (by positivity)))
      · have := hin (i+j) (by omega)
        rwa [show n+2*(i+j) = n+2*i+2*j by ring] at this
      · refine (le_max_right _ _).trans_lt (lej i (by omega) W ?_)
        simp only [L,List.mem_append] at h ⊢
        tauto
    · calc κ*(A*(A/(n:ℝ)^3)) = (κ*(A*A))/(n:ℝ)^3 := by ring
        _ ≤ _ := div_le_div_of_nonneg_right (by linarith) (by positivity)

/-- Producto de pesos reales. -/
theorem Regular.mul {f g : ℕ → (V → ℤ) → ℝ} (hf : Regular ⟨c,p,M₁,m₁⟩ f) (hg : Regular ⟨c,p,M₂,m₂⟩ g) :
    Regular ⟨c,p,M₁++M₂,m₁++m₂⟩ fun n x => f n x * g n x := hf.por (ContinuousLinearMap.mul ℝ ℝ) hg

theorem regularCte (R : Red V) (e : E) : Regular R fun _ _ => e := by
  refine ⟨1,fun B => ⟨‖e‖,0,0,norm_nonneg _,fun n _ hn x => ⟨fun _ => le_rfl,?_,?_,?_⟩⟩⟩
  · intro s _ _ _ _; simp only [avance,sub_self,norm_zero]; positivity
  · intro s t _ _ _ _ _ _ _ _ _; simp only [avance,sub_self,norm_zero]; positivity
  · intro _ _; simp only [Function.iterate_one,avance,sub_self,norm_zero]; positivity

/-- Suma de pesos. -/
theorem Regular.mas {f g : ℕ → (V → ℤ) → E} (hf : Regular ⟨c,p,M₁,m₁⟩ f) (hg : Regular ⟨c,p,M₂,m₂⟩ g) :
    Regular ⟨c,p,M₁++M₂,m₁++m₂⟩ fun n x => f n x + g n x := by
  obtain ⟨k₁,hf⟩ := hf
  obtain ⟨k₂,hg⟩ := hg
  refine ⟨k₁+k₂,fun B => ?_⟩
  obtain ⟨C₁,Q₁,N₁,hC₁,h₁⟩ := hf B
  obtain ⟨C₂,Q₂,N₂,hC₂,h₂⟩ := hg B
  let L := M₁++M₂++(m₁++m₂)
  let Q := max Q₁ Q₂ + (k₁+k₂:ℕ)*deriva L
  have hL := derivaPos L
  have hQ1 : Q₁ ≤ Q := (le_max_left _ _).trans (le_add_of_nonneg_right (by positivity))
  have hQ2 : Q₂ ≤ Q := (le_max_right _ _).trans (le_add_of_nonneg_right (by positivity))
  have p2 (k : ℕ) : (1:ℝ) ≤ 2^k := one_le_pow₀ one_le_two
  have u1 : C₁ ≤ 2^k₂*C₁ := le_mul_of_one_le_left hC₁ (p2 _)
  have u2 : C₂ ≤ 2^k₁*C₂ := le_mul_of_one_le_left hC₂ (p2 _)
  refine ⟨2^k₂*C₁+2^k₁*C₂,Q,max N₁ N₂,by positivity,fun n hn hp' x => ?_⟩
  have n1 : N₁ ≤ n := le_of_max_le_left hn
  have n2 : N₂ ≤ n := le_of_max_le_right hn
  have hx : (0:ℝ) < n := by exact_mod_cast hp'
  obtain ⟨f0,f1,f2,f3⟩ := h₁ n n1 hp' x
  obtain ⟨g0,g1,g2,g3⟩ := h₂ n n2 hp' x
  refine ⟨fun hd0 => (norm_add_le _ _).trans (add_le_add ((f0 hd0).trans u1) ((g0 hd0).trans u2)),
    fun s hs hl ha hb => ?_,fun s t hs ht hl hl' ha hb hb' hc hW => ?_,fun hd0 hW => ?_⟩
  · have e : avance s (fun n x => f n x + g n x) n x = avance s f n x + avance s g n x := by
      simp only [avance]; abel
    rw [e,add_div]
    exact (norm_add_le _ _).trans (add_le_add
      ((f1 s hs hl ha hb).trans (div_le_div_of_nonneg_right u1 hx.le))
      ((g1 s hs hl ha hb).trans (div_le_div_of_nonneg_right u2 hx.le)))
  · have e : avance t (avance s fun n x => f n x + g n x) n x =
        avance t (avance s f) n x + avance t (avance s g) n x := by simp only [avance]; abel
    rw [e,add_div]
    refine (norm_add_le _ _).trans (add_le_add
      ((f2 s t hs ht hl hl' ha hb hb' hc fun W h => ?_).trans (div_le_div_of_nonneg_right u1 (by positivity)))
      ((g2 s t hs ht hl hl' ha hb hb' hc fun W h => ?_).trans (div_le_div_of_nonneg_right u2 (by positivity))))
    · exact (hW W (List.mem_append_left _ h)).imp (hQ1.trans_lt ·) id
    · exact (hW W (List.mem_append_right _ h)).imp (hQ2.trans_lt ·) id
  · have lej (i : ℕ) (hi : i ≤ k₁+k₂) (W : Cara V) (h : W ∈ L) : max Q₁ Q₂ < |W.en (n+2*i) x| :=
      lejosQuieto h hi (hW W h)
    rw [quietoCero,difMas,add_div]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [Nat.add_comm k₁ k₂,Function.iterate_add_apply,mul_div_assoc]
      refine difCota (K := k₂) (fun i hi => ?_) k₂ 0 (by omega)
      rw [← quietoSucesion]
      refine ((h₁ (n+2*i) (by omega) (by omega) x).2.2.2 (fun j hj => ?_) fun W h => ?_).trans
        (masDiv hC₁ hp' _)
      · have := hd0 (i+j) (by omega)
        rwa [show n+2*(i+j) = n+2*i+2*j by ring] at this
      · refine (le_max_left _ _).trans_lt (lej i (by omega) W ?_)
        simp only [L,List.mem_append] at h ⊢
        tauto
    · rw [Function.iterate_add_apply,mul_div_assoc]
      refine difCota (K := k₁) (fun i hi => ?_) k₁ 0 (by omega)
      rw [← quietoSucesion]
      refine ((h₂ (n+2*i) (by omega) (by omega) x).2.2.2 (fun j hj => ?_) fun W h => ?_).trans
        (masDiv hC₂ hp' _)
      · have := hd0 (i+j) (by omega)
        rwa [show n+2*(i+j) = n+2*i+2*j by ring] at this
      · refine (le_max_right _ _).trans_lt (lej i (by omega) W ?_)
        simp only [L,List.mem_append] at h ⊢
        tauto

/-- Un peso de tamaño O(1/n³) dentro de la región es regular. -/
theorem regularError {R : Red V} {f : ℕ → (V → ℤ) → E} {C : ℝ} {N : ℕ} (hC : 0 ≤ C)
    (h : ∀ n ≥ N, 0 < n → ∀ x, R.dentro n x → ‖f n x‖ ≤ C/(n:ℝ)^3) : Regular R f := by
  refine ⟨0,fun B => ⟨4*C,0,N,by positivity,fun n hn hp x => ?_⟩⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hp
  have b (i : ℕ) (y : V → ℤ) (hy : R.dentro (n+i) y) : ‖f (n+i) y‖ ≤ C/(n:ℝ)^3 :=
    (h _ (by omega) (by omega) y hy).trans (masDiv hC hp i)
  have baja (k : ℕ) (hk : k ≤ 3) {D : ℝ} (hD : 0 ≤ D) : D/(n:ℝ)^3 ≤ D/(n:ℝ)^k :=
    div_le_div_of_nonneg_left hD (by positivity) (pow_le_pow_right₀ hu hk)
  refine ⟨fun h0 => ?_,fun s _ _ ha hb => ?_,fun s t _ _ _ _ ha hb hb' hc _ => ?_,fun h0 _ => ?_⟩
  · have := (b 0 x h0).trans (baja 0 (by decide) hC)
    rw [pow_zero,div_one] at this
    exact this.trans (by linarith)
  · have := (norm_sub_le _ _).trans (add_le_add (b 2 _ hb) (b 0 x ha))
    refine this.trans ?_
    rw [← add_div]
    refine (baja 1 (by decide) (by positivity)).trans ?_
    rw [pow_one]
    exact div_le_div_of_nonneg_right (by linarith) hx.le
  · have := (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (b 4 _ hc) (b 2 _ hb')))
      ((norm_sub_le _ _).trans (add_le_add (b 2 _ hb) (b 0 x ha))))
    have r : (fun v => x v + t v + s v) = fun v => x v + s v + t v := by funext v; ring
    have e : avance t (avance s f) n x = f (n+4) (fun v => x v + s v + t v) - f (n+2) (fun v => x v + t v) -
        (f (n+2) (fun v => x v + s v) - f (n+0) x) := by simp only [avance,r]; rfl
    rw [e]
    refine this.trans ?_
    rw [← add_div,← add_div]
    refine (baja 2 (by decide) (by positivity)).trans (div_le_div_of_nonneg_right (by linarith) (by positivity))
  · have := b 0 x (h0 0 le_rfl)
    exact this.trans (div_le_div_of_nonneg_right (by linarith) (by positivity))

/-! ## 4. Leer un peso en otras etiquetas -/

/-- Formas enteras de las etiquetas viejas en las nuevas. -/
def lleva (σ : V → W → ℤ) (y : W → ℤ) (v : V) : ℤ := ∑ w, σ v w * y w

theorem llevaMas (σ : V → W → ℤ) (y s : W → ℤ) :
    lleva σ (fun w => y w + s w) = fun v => lleva σ y v + lleva σ s v := by
  funext v; simp only [lleva,mul_add,sum_add_distrib]

/-- Una cara vieja, vista en las etiquetas nuevas. -/
def Cara.trae (σ : V → W → ℤ) (F : Cara V) : Cara W := ⟨fun w => ∑ v, F.c v * σ v w,F.a,F.b⟩

theorem traeSuma (σ : V → W → ℤ) (c : V → ℤ) (y : W → ℤ) :
    ∑ w, (∑ v, c v * σ v w) * y w = ∑ v, c v * lleva σ y v := by
  simp only [lleva,sum_mul,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun w _ => by ring

theorem Cara.traeEn (σ : V → W → ℤ) (F : Cara V) (n : ℕ) (y : W → ℤ) :
    (F.trae σ).en n y = F.en n (lleva σ y) := by
  unfold Cara.en Cara.trae afin; rw [traeSuma]

theorem Cara.traeSube (σ : V → W → ℤ) (F : Cara V) (s : W → ℤ) :
    (F.trae σ).sube s = F.sube (lleva σ s) := by
  unfold Cara.sube Cara.trae; rw [traeSuma]

/-- Un peso regular, leído en formas enteras de otras etiquetas, es regular si la región nueva va a la vieja. -/
theorem Regular.trae {R : Red V} {R' : Red W} {f : ℕ → (V → ℤ) → E} (hf : Regular R f) (σ : V → W → ℤ)
    (hd : ∀ n y, R'.dentro n y → R.dentro n (lleva σ y)) (hl : ∀ s, R'.licito s → R.licito (lleva σ s))
    (hm : ∀ F ∈ R.muros, F.trae σ ∈ R'.muros) (hk : ∀ F ∈ R.mallas, F.trae σ ∈ R'.mallas) :
    Regular R' fun n y => f n (lleva σ y) := by
  obtain ⟨k,hf⟩ := hf
  refine ⟨k,fun B => ?_⟩
  let S : ℕ := ∑ v, ∑ w, (σ v w).natAbs
  obtain ⟨C,M,N,hC,h⟩ := hf (S*B)
  have cota (s : W → ℤ) (hs : ∀ w, |s w| ≤ B) (v : V) : |lleva σ s v| ≤ (S*B:ℕ) := by
    have h1 : |lleva σ s v| ≤ ∑ w, |σ v w| * B := (abs_sum_le_sum_abs _ _).trans
      (sum_le_sum fun w _ => by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hs w) (abs_nonneg _))
    have h2 : ∑ w, |σ v w| ≤ (S:ℤ) := by
      have : (∑ w, (σ v w).natAbs) ≤ S :=
        single_le_sum (f := fun v => ∑ w, (σ v w).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ v)
      calc _ = ((∑ w, (σ v w).natAbs : ℕ) : ℤ) := by push_cast; rfl
        _ ≤ _ := by exact_mod_cast this
    rw [← sum_mul] at h1
    push_cast
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
  have av (s : W → ℤ) (g : ℕ → (V → ℤ) → E) (n : ℕ) (y : W → ℤ) :
      avance s (fun n y => g n (lleva σ y)) n y = avance (lleva σ s) g n (lleva σ y) := by
    simp only [avance,llevaMas]
  have it (g : ℕ → (V → ℤ) → E) (k n : ℕ) (y : W → ℤ) : (avance fun _ => 0)^[k] (fun n y =>
    g n (lleva σ y)) n y =
      (avance fun _ => 0)^[k] g n (lleva σ y) := by
    induction k generalizing g with
    | zero => rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,← ih]
      refine congrArg (fun h => (avance fun _ => 0)^[k] h n y) (funext fun n => funext fun y => ?_)
      rw [av]
      have z : lleva σ (fun _ => 0) = fun _ => 0 := by funext v; simp [lleva]
      rw [z]
  refine ⟨C,M,N,hC,fun n hn hp y => ?_⟩
  obtain ⟨h0,h1,h2,h3⟩ := h n hn hp (lleva σ y)
  refine ⟨fun a => h0 (hd _ _ a),fun s hs l a b => ?_,fun s t hs ht l l' a b b' d hW => ?_,fun a hW => ?_⟩
  · rw [av]
    exact h1 _ (cota s hs) (hl s l) (hd _ _ a) (by rw [← llevaMas]; exact hd _ _ b)
  · have e : avance t (avance s fun n y => f n (lleva σ y)) n y =
        avance (lleva σ t) (avance (lleva σ s) f) n (lleva σ y) := by
      rw [← av t]
      congr 1
      funext n y; exact av s f n y
    rw [e]
    have hd' := hd _ _ d
    rw [llevaMas σ (fun w => y w + s w) t,llevaMas σ y s] at hd'
    refine h2 _ _ (cota s hs) (cota t ht) (hl s l) (hl t l') (hd _ _ a) (by rw [← llevaMas]; exact hd _ _ b)
      (by rw [← llevaMas]; exact hd _ _ b') hd' fun F hF => ?_
    have := hW _ (hm F hF)
    rwa [Cara.traeEn,Cara.traeSube,Cara.traeSube] at this
  · rw [it]
    refine h3 (fun i hi => hd _ _ (a i hi)) fun F hF => ?_
    rcases List.mem_append.mp hF with h' | h'
    · have := hW _ (List.mem_append_left _ (hm F h'))
      rwa [Cara.traeEn] at this
    · have := hW _ (List.mem_append_right _ (hk F h'))
      rwa [Cara.traeEn] at this

end
end ReinasTercero
#print axioms ReinasTercero.Regular.por
#print axioms ReinasTercero.Regular.trae
