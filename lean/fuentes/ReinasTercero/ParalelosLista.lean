import ReinasTercero.ParalelosPasos

/-!
# Desplazamientos paralelos, 4: la lista de pasos y la elección del que deja quieto lo cercano

La lista lleva dos veces un paso paralelo a cada cara, a cada muro y a cada pareja que lo tenga, dos veces el
nulo, y además k nulos. Aquí se elige, según las formas que haya cerca de (n, x), el paso que las deja quietas.
El módulo siguiente saca las cotas.
-/
namespace ReinasTercero
open Finset ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V]

/-! ## 1. Los pasos -/

/-- Un paso lícito paralelo a F y a G si lo hay; si no, el nulo. -/
def pa_paso (R : Red V) (F G : Cara V) : V → ℤ :=
  if h : ∃ s, R.licito s ∧ F.sube s = 0 ∧ G.sube s = 0 then h.choose else fun _ => 0

theorem pa_nuloLicito (R : Red V) : R.licito fun _ => 0 := fun π _ => by simp

theorem pa_pasoLicito (R : Red V) (F G : Cara V) : R.licito (pa_paso R F G) := by
  unfold pa_paso
  split_ifs with h
  · exact h.choose_spec.1
  · exact pa_nuloLicito R

theorem pa_pasoPar {R : Red V} {F G : Cara V} (h : ∃ s, R.licito s ∧ F.sube s = 0 ∧ G.sube s = 0) :
    F.sube (pa_paso R F G) = 0 ∧ G.sube (pa_paso R F G) = 0 := by
  unfold pa_paso
  rw [dif_pos h]
  exact h.choose_spec.2

/-- El nulo y los pasos de todas las parejas de caras y muros; con F = G, los de una sola forma. -/
def pa_pasos (R : Red V) : List (V → ℤ) :=
  (fun _ => 0) :: ((R.caras++R.muros) ×ˢ (R.caras++R.muros)).map fun p => pa_paso R p.1 p.2

theorem pa_pasosEn {R : Red V} {F G : Cara V} (hF : F ∈ R.caras++R.muros) (hG : G ∈ R.caras++R.muros) :
    pa_paso R F G ∈ pa_pasos R :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(F,G),List.mem_product.mpr ⟨hF,hG⟩,rfl⟩)

theorem pa_pasosLicitos {R : Red V} {s : V → ℤ} (h : s ∈ pa_pasos R) : R.licito s := by
  rcases List.mem_cons.mp h with rfl | h
  · exact pa_nuloLicito R
  · obtain ⟨p,_,rfl⟩ := List.mem_map.mp h
    exact pa_pasoLicito R _ _

/-- La lista entera. -/
def pa_lista (R : Red V) (k : ℕ) : List (V → ℤ) := pa_pasos R ++ pa_pasos R ++ List.replicate k fun _ => 0

/-- Cada paso está dos veces, y los dos se pueden dar antes que los demás. -/
theorem pa_listaDos (R : Red V) (k : ℕ) {s : V → ℤ} (h : s ∈ pa_pasos R) :
    ∃ L, (pa_lista R k).Perm (L++[s]++[s]) := by
  refine ⟨(pa_pasos R).erase s ++ (pa_pasos R).erase s ++ List.replicate k fun _ => 0,?_⟩
  have h1 := List.perm_cons_erase h
  refine ((h1.append h1).append_right _).trans (List.perm_iff_count.mpr fun a => ?_)
  simp only [List.count_append,List.count_cons,List.count_nil]
  omega

theorem pa_cotaPasos (L : List (V → ℤ)) : ∃ B : ℕ, ∀ s ∈ L, ∀ v, |s v| ≤ B := by
  induction L with
  | nil => exact ⟨0,by simp⟩
  | cons s L ih =>
    obtain ⟨B,h⟩ := ih
    refine ⟨B+∑ v, (s v).natAbs,fun t ht v => ?_⟩
    have h0 : (s v).natAbs ≤ ∑ v, (s v).natAbs :=
      single_le_sum (f := fun v => (s v).natAbs) (fun _ _ => Nat.zero_le _) (mem_univ v)
    rcases List.mem_cons.mp ht with rfl | ht
    · rw [Int.abs_eq_natAbs]; exact_mod_cast h0.trans (Nat.le_add_left _ _)
    · refine (h t ht v).trans ?_
      push_cast
      linarith [show (0:ℤ) ≤ ∑ v, |s v| from sum_nonneg fun _ _ => abs_nonneg _]

/-! ## 2. La órbita y las formas lejanas -/

/-- (m, y) está i pasos después de (n, x). -/
def pa_Orb (B n : ℕ) (x : V → ℤ) (i m : ℕ) (y : V → ℤ) : Prop := m = n+2*i ∧ ∀ v, |y v - x v| ≤ (i:ℤ)*B

theorem pa_orbPaso {B n i m : ℕ} {x y s : V → ℤ} (h : pa_Orb B n x i m y) (hs : ∀ v, |s v| ≤ B) :
    pa_Orb B n x (i+1) (m+2) fun v => y v + s v := by
  refine ⟨by rw [h.1]; ring,fun v => ?_⟩
  have a1 := abs_add_le (y v - x v) (s v)
  rw [show y v - x v + s v = y v + s v - x v by ring] at a1
  push_cast
  linarith [hs v,h.2 v]

theorem pa_orbQuieta {B n i m : ℕ} {x y : V → ℤ} (h : pa_Orb B n x i m y) (j : ℕ) :
    pa_Orb B n x (i+j) (m+2*j) y := by
  refine ⟨by rw [h.1]; ring,fun v => (h.2 v).trans ?_⟩
  push_cast
  exact mul_le_mul_of_nonneg_right (by linarith [(Nat.cast_nonneg j : (0:ℤ) ≤ j)]) (by positivity)

/-- Lo que cambian en la órbita las formas de una lista. -/
theorem pa_deriva (L : List (Cara V)) (B Q : ℕ) : ∃ A : ℤ, 0 ≤ A ∧ ∀ H ∈ L, ∀ n x i m y, i ≤ Q →
    pa_Orb B n x i m y → |H.en m y - H.en n x| ≤ A := by
  induction L with
  | nil => exact ⟨0,le_rfl,by simp⟩
  | cons F L ih =>
    obtain ⟨A,hA,h⟩ := ih
    let q : ℤ := (∑ v, |F.c v|)*(Q*B) + |F.a| * (2*Q)
    have hq : 0 ≤ q := by positivity
    refine ⟨A+q,by positivity,fun H hH n x i m y hi ho => ?_⟩
    rcases List.mem_cons.mp hH with rfl | hH
    · have e : H.en m y - H.en n x = ∑ v, H.c v*(y v - x v) + H.a*(2*i) := by
        rw [ho.1]; unfold Cara.en afin
        simp only [mul_sub,sum_sub_distrib]; push_cast; ring
      have h1 : |∑ v, H.c v*(y v - x v)| ≤ (∑ v, |H.c v|)*(Q*B) := by
        rw [sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun v _ => ?_)
        rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ((ho.2 v).trans ?_) (abs_nonneg _)
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hi) (by positivity)
      have h2 : |H.a*(2*i)| ≤ |H.a| * (2*Q) := by
        rw [abs_mul,abs_of_nonneg (by positivity : (0:ℤ) ≤ 2*i)]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : 2*i ≤ 2*Q)) (abs_nonneg _)
      rw [e]
      exact (abs_add_le _ _).trans ((add_le_add h1 h2).trans (le_add_of_nonneg_left hA))
    · exact (h H hH n x i m y hi ho).trans (le_add_of_nonneg_right hq)

theorem pa_signo {a b A : ℤ} (h : |b - a| ≤ A) (ha : A < |a|) : 0 ≤ b ↔ 0 ≤ a := by
  have h1 := abs_le.mp h
  rcases abs_cases a with ⟨e,_⟩ | ⟨e,_⟩ <;> constructor <;> intro _ <;> omega

theorem pa_lejos {a b A M C₀ : ℤ} (h : |b - a| ≤ A) (hC : A+max M 0 ≤ C₀) (ha : C₀ < |a|) : M < |b| := by
  have h1 := abs_sub_abs_le_abs_sub a b
  rw [abs_sub_comm] at h1
  have := le_max_left M 0
  linarith

/-- Una cara sin etiquetas y con un paso paralelo es constante. -/
theorem pa_nula {H : Cara V} (h : H.c = 0) {s : V → ℤ} (hs : H.sube s = 0) : H.a = 0 := by
  unfold Cara.sube at hs
  simp only [h,Pi.zero_apply,zero_mul,sum_const_zero,zero_add] at hs
  omega

theorem pa_nulaSube {H : Cara V} (h : H.c = 0) (ha : H.a = 0) (s : V → ℤ) : H.sube s = 0 := by
  unfold Cara.sube; simp [h,ha]

theorem pa_nulaEn {H : Cara V} (h : H.c = 0) (ha : H.a = 0) (n m : ℕ) (x y : V → ℤ) :
    H.en n x = H.en m y := by
  unfold Cara.en afin; simp [h,ha]

/-! ## 3. Elección del paso -/

variable {R : Red V} {C₀ : ℤ} {n : ℕ} {x : V → ℤ}

/-- Paralelismo heredado en (n, x): lo que da `pa_depLista` para n grande. -/
def pa_Hereda (R : Red V) (C₀ : ℤ) (n : ℕ) : Prop := ∀ F ∈ R.caras++R.muros, ∀ G ∈ R.caras++R.muros,
  ∀ H ∈ R.caras++R.muros, pa_Dep F G H → ∀ x, |F.en n x| ≤ C₀ → |G.en n x| ≤ C₀ → |H.en n x| ≤ C₀ →
    ∀ s, F.sube s = 0 → G.sube s = 0 → H.sube s = 0

/-- Si las formas cercanas de una lista son todas proporcionales, un paso las deja quietas a todas. -/
theorem pa_eligeUna {L : List (Cara V)} (hL : ∀ H ∈ L, H ∈ R.caras++R.muros)
    (hs : ∀ H ∈ L, ∃ s, R.licito s ∧ H.sube s = 0) (hd : pa_Hereda R C₀ n)
    (hl : ∀ F ∈ L, ∀ G ∈ L, |F.en n x| ≤ C₀ → |G.en n x| ≤ C₀ → ¬ Libres F G) :
    ∃ s ∈ pa_pasos R, ∀ H ∈ L, H.sube s = 0 ∨ C₀ < |H.en n x| := by
  by_cases h : ∃ F ∈ L, F.c ≠ 0 ∧ |F.en n x| ≤ C₀
  · obtain ⟨F,hF,h0,hc⟩ := h
    obtain ⟨s,l,hs⟩ := hs F hF
    refine ⟨pa_paso R F F,pa_pasosEn (hL F hF) (hL F hF),fun H hH => ?_⟩
    rcases le_or_lt |H.en n x| C₀ with hn | hn
    · have := (pa_pasoPar (R := R) ⟨s,l,hs,hs⟩).1
      exact .inl (hd F (hL F hF) F (hL F hF) H (hL H hH) (pa_depUna h0 (hl F hF H hH hc hn)) x hc hc hn _
        this this)
    · exact .inr hn
  · push_neg at h
    refine ⟨_,List.mem_cons_self,fun H hH => ?_⟩
    by_cases h0 : H.c = 0
    · obtain ⟨s,_,hs⟩ := hs H hH
      exact .inl (pa_nulaSube h0 (pa_nula h0 hs) _)
    · exact .inr (h H hH h0)

/-- Junto a (n, x) hay dos caras no proporcionales sin paso paralelo común. -/
def pa_Mala (R : Red V) (C₀ : ℤ) (n : ℕ) (x : V → ℤ) : Prop := ∃ F ∈ R.caras, ∃ G ∈ R.caras, Libres F G ∧
  (¬ ∃ s, R.licito s ∧ F.sube s = 0 ∧ G.sube s = 0) ∧ |F.en n x| ≤ C₀ ∧ |G.en n x| ≤ C₀

theorem pa_eligeCaras (hs : ∀ H ∈ R.caras, ∃ s, R.licito s ∧ H.sube s = 0) (hd : pa_Hereda R C₀ n)
    (hm : ¬ pa_Mala R C₀ n x) (hT : ¬ pa_T 3 (R.caras++R.muros++R.mallas) C₀ n x) :
    ∃ s ∈ pa_pasos R, ∀ H ∈ R.caras, H.sube s = 0 ∨ C₀ < |H.en n x| := by
  have en {H : Cara V} (h : H ∈ R.caras) : H ∈ R.caras++R.muros := List.mem_append_left _ h
  by_cases h : ∃ F ∈ R.caras, ∃ G ∈ R.caras, |F.en n x| ≤ C₀ ∧ |G.en n x| ≤ C₀ ∧ Libres F G
  · obtain ⟨F,hF,G,hG,cF,cG,hl⟩ := h
    have hp : ∃ s, R.licito s ∧ F.sube s = 0 ∧ G.sube s = 0 := by
      by_contra h'; exact hm ⟨F,hF,G,hG,hl,h',cF,cG⟩
    refine ⟨pa_paso R F G,pa_pasosEn (en hF) (en hG),fun H hH => ?_⟩
    rcases le_or_lt |H.en n x| C₀ with cH | cH
    · refine .inl (hd F (en hF) G (en hG) H (en hH) (pa_depDos hl fun hi => hT ⟨_,?_,hi,?_⟩) x cF cG cH _
        (pa_pasoPar hp).1 (pa_pasoPar hp).2)
      · intro i; fin_cases i
        exacts [List.mem_append_left _ (en hF),List.mem_append_left _ (en hG),List.mem_append_left _ (en hH)]
      · intro i; fin_cases i
        exacts [cF,cG,cH]
    · exact .inr cH
  · push_neg at h
    exact pa_eligeUna (fun H hH => en hH) hs hd fun F hF G hG cF cG => h F hF G hG cF cG

end
end ReinasTercero
