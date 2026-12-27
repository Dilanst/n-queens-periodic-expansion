import ReinasTercero.HilosD

/-! # Hilos, parte E: el producto de dos pesos de línea

El residuo ⟨Φ(l), L Φ(m)⟩ y el proyector axial son productos de un peso en cada extremo. Son sumas finitas de
hilos sin interior ni caras, uno por cada pareja de paridades de los extremos oblicuos. Tienen nivel tres. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {F G : Fam}

theorem hi_val1 {V : Type} [Fintype V] (v : V) (x : V → ℤ) : co_val (lee1 v) x = x v := suma1 v x

/-! ## 1. Los muros de una línea -/

/-- Cada muro de una línea oblicua se mueve en bloque con un paso (0 o 2, 0 o 2), y su forma no es nula. -/
theorem hi_rangoMuro {W : Cara Unit} (hW : W ∈ rangoMuros F ()) : (∃ a ∈ ({0,2} : Set ℤ),
    ∃ b ∈ ({0,2} : Set ℤ), W.c () * sigue F a b + 2 * W.a = 0) ∧ W.c () ≠ 0 := by
  cases F <;> simp only [rangoMuros,List.mem_cons,List.not_mem_nil,or_false] at hW
  · rcases hW with rfl | rfl | rfl
    · exact ⟨⟨0,by simp,0,by simp,by simp [sigue]⟩,by simp⟩
    · exact ⟨⟨2,by simp,0,by simp,by simp [sigue]⟩,by simp⟩
    · exact ⟨⟨0,by simp,2,by simp,by simp [sigue]⟩,by simp⟩
  · rcases hW with rfl | rfl | rfl
    · exact ⟨⟨2,by simp,0,by simp,by simp [sigue]⟩,by simp⟩
    · exact ⟨⟨0,by simp,0,by simp,by simp [sigue]⟩,by simp⟩
    · exact ⟨⟨2,by simp,2,by simp,by simp [sigue]⟩,by simp⟩

theorem hi_sigueNo (F : Fam) : ∃ a b : ℤ, sigue F a b ≠ 0 := by
  cases F
  · exact ⟨1,0,by simp [sigue]⟩
  · exact ⟨0,1,by simp [sigue]⟩
  · exact ⟨1,0,by simp [sigue]⟩
  · exact ⟨1,0,by simp [sigue]⟩

/-! ## 2. La red de dos líneas sin caras -/

/-- Dos líneas, cada una con su paridad, sus muros y sus mallas, sin ninguna cara entre ellas. -/
def hi_dosRed (F G : Fam) (e e' : ℤ) (M M' : List (Cara Unit)) : Red Bool :=
  ⟨[],(co_redLee F e (lee1 false) M).pares ++ (co_redLee G e' (lee1 true) M').pares,
    (co_redLee F e (lee1 false) M).muros ++ (co_redLee G e' (lee1 true) M').muros,
    (co_redLee F e (lee1 false) M).mallas ++ (co_redLee G e' (lee1 true) M').mallas⟩

variable {e e' : ℤ} {M M' : List (Cara Unit)}

theorem hi_unaPar (F : Fam) (e : ℤ) (v : Bool) (M : List (Cara Unit)) (y : Bool → ℤ) :
    (∀ π ∈ (co_redLee F e (lee1 v) M).pares, (2:ℤ) ∣ ∑ w, π.1 w * y w + π.2) ↔
      (Oblicua F → (2:ℤ) ∣ y v + e) := by
  unfold co_redLee
  by_cases o : Oblicua F
  · simp only [o,if_true,List.mem_singleton,forall_eq,true_implies,suma1]
  · simp only [o,if_false,List.not_mem_nil,false_implies,implies_true]

theorem hi_unaLicito (F : Fam) (e : ℤ) (v : Bool) (M : List (Cara Unit)) (s : Bool → ℤ) :
    (∀ π ∈ (co_redLee F e (lee1 v) M).pares, (2:ℤ) ∣ ∑ w, π.1 w * s w) ↔ (Oblicua F → (2:ℤ) ∣ s v) := by
  unfold co_redLee
  by_cases o : Oblicua F
  · simp only [o,if_true,List.mem_singleton,forall_eq,true_implies,suma1]
  · simp only [o,if_false,List.not_mem_nil,false_implies,implies_true]

theorem hi_dosDentro (n : ℕ) (y : Bool → ℤ) : (hi_dosRed F G e e' M M').dentro n y ↔
    (Oblicua F → (2:ℤ) ∣ y false + e) ∧ (Oblicua G → (2:ℤ) ∣ y true + e') := by
  rw [← hi_unaPar F e false M,← hi_unaPar G e' true M']
  unfold Red.dentro hi_dosRed
  simp only [List.forall_mem_append,List.not_mem_nil,false_implies,implies_true,true_and]

theorem hi_dosLicito (s : Bool → ℤ) : (hi_dosRed F G e e' M M').licito s ↔
    (Oblicua F → (2:ℤ) ∣ s false) ∧ (Oblicua G → (2:ℤ) ∣ s true) := by
  rw [← hi_unaLicito F e false M,← hi_unaLicito G e' true M']
  unfold Red.licito hi_dosRed
  simp only [List.forall_mem_append]

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E'] [NormedSpace ℝ E']
variable {f : ℕ → (Unit → ℤ) → E} {g : ℕ → (Unit → ℤ) → E'}

theorem hi_ponVal (v : Bool) (W : Cara Unit) (s : Bool → ℤ) :
    co_val (co_pon (lee1 v) W).c s = W.c () * s v := by
  have h : co_val (co_pon (lee1 v) W).c s = W.c () * co_val (lee1 v) s := by
    simp only [co_val,co_pon,mul_sum,mul_assoc]
  rw [h,hi_val1]

theorem hi_ponSube (v : Bool) (W : Cara Unit) (s : Bool → ℤ) :
    (co_pon (lee1 v) W).sube s = W.c () * s v + 2 * W.a := by
  have h : (co_pon (lee1 v) W).sube s = co_val (co_pon (lee1 v) W).c s + 2 * W.a := rfl
  rw [h,hi_ponVal]

theorem hi_dosLetra (β : E →L[ℝ] E' →L[ℝ] ℝ) (hM : ∀ W ∈ M, W.c ≠ 0) (hM' : ∀ W ∈ M', W.c ≠ 0)
    (hf : Regular (redLineaPar F e M) f) (hg : Regular (redLineaPar G e' M') g) :
    hi_Letra F G (hi_dosRed F G e e' M M') fun n y => β (f n fun _ => y false) (g n fun _ => y true) where
  regular := by
    have a := co_leeLinea hf (lee1 (V := Bool) false)
    have b := co_leeLinea hg (lee1 (V := Bool) true)
    simp only [hi_val1] at a b
    refine Regular.co_por β (hi_cambia a (fun n y hy => ?_) (fun s hs => ?_) (List.subset_append_left _ _)
      (List.subset_append_left _ _)) (hi_cambia b (fun n y hy => ?_) (fun s hs => ?_)
        (List.subset_append_right _ _) (List.subset_append_right _ _))
    · obtain ⟨h0,h1,_⟩ := (hi_conRangoDentro _ n y).mp hy
      exact (co_redLeeDentro F e _ M n y).mpr (by rw [hi_val1]; exact ⟨h1,((hi_dosDentro n y).mp h0).1⟩)
    · exact (hi_unaLicito F e false M s).mpr ((hi_dosLicito s).mp hs).1
    · obtain ⟨h0,_,h1⟩ := (hi_conRangoDentro _ n y).mp hy
      exact (co_redLeeDentro G e' _ M' n y).mpr (by rw [hi_val1]; exact ⟨h1,((hi_dosDentro n y).mp h0).2⟩)
    · exact (hi_unaLicito G e' true M' s).mpr ((hi_dosLicito s).mp hs).2
  par := fun s hF hG => (hi_dosLicito s).mpr ⟨hF,hG⟩
  uno := fun C hC => absurd hC List.not_mem_nil
  dos := fun C hC => absurd hC List.not_mem_nil
  muros := fun W hW => by
    rcases List.mem_append.mp hW with h | h
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨a,ha,b,hb,k⟩,_⟩ := hi_rangoMuro hD
      exact ⟨a,ha,b,hb,by rw [hi_ponSube]; exact k⟩
    · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h
      obtain ⟨⟨a,ha,b,hb,k⟩,_⟩ := hi_rangoMuro hD
      exact ⟨a,ha,b,hb,by rw [hi_ponSube]; exact k⟩
  trans := fun W hW => by
    have no {M : List (Cara Unit)} (hM : ∀ W ∈ M, W.c ≠ 0) {D : Cara Unit} (hD : D ∈ M) : D.c () ≠ 0 := fun h =>
      hM D hD (funext fun u => by cases u; exact h)
    have u (D : Cara Unit) (hD : D.c () ≠ 0) :
        ∃ a b : ℤ, co_val (co_pon (lee1 false) D).c (hi_bl F G a b) ≠ 0 := by
      obtain ⟨a,b,k⟩ := hi_sigueNo F
      exact ⟨a,b,by rw [hi_ponVal]; exact mul_ne_zero hD k⟩
    have u' (D : Cara Unit) (hD : D.c () ≠ 0) :
        ∃ a b : ℤ, co_val (co_pon (lee1 true) D).c (hi_bl F G a b) ≠ 0 := by
      obtain ⟨a,b,k⟩ := hi_sigueNo G
      exact ⟨a,b,by rw [hi_ponVal]; exact mul_ne_zero hD k⟩
    rcases List.mem_append.mp hW with h | h
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h; exact u D (hi_rangoMuro hD).2
      · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h; exact u' D (hi_rangoMuro hD).2
    · rcases List.mem_append.mp h with h | h
      · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h; exact u D (no hM hD)
      · obtain ⟨D,hD,rfl⟩ := List.mem_map.mp h; exact u' D (no hM' hD)
  der := Or.inl fun C hC => absurd hC List.not_mem_nil
  izq := Or.inl fun C hC => absurd hC List.not_mem_nil

/-! ## 3. La suma en las paridades -/

/-- Las paridades que hay que recorrer en un extremo. -/
def hi_clases (F : Fam) : Finset ℤ := if Oblicua F then {0,1} else {0}

/-- Cada etiqueta está en una sola clase. -/
theorem hi_claseSuma (F : Fam) (l : ℤ) (x : ℝ) :
    ∑ e ∈ hi_clases F, (if Oblicua F → (2:ℤ) ∣ l + e then x else 0) = x := by
  unfold hi_clases
  by_cases o : Oblicua F
  · simp only [o,if_true,true_implies]
    rw [sum_pair (by norm_num)]
    by_cases h : (2:ℤ) ∣ l
    · rw [if_pos (by simpa using h),if_neg (by omega),add_zero]
    · rw [if_neg (by simpa using h),if_pos (by omega),zero_add]
  · simp [o]

/-- El producto de un peso en cada extremo, regulares con la paridad fija, es de nivel tres. -/
theorem hi_dosEn (β : E →L[ℝ] E' →L[ℝ] ℝ)
    (hf : ∀ e, ∃ M, (∀ W ∈ M, W.c ≠ 0) ∧ Regular (redLineaPar F e M) f)
    (hg : ∀ e, ∃ M, (∀ W ∈ M, W.c ≠ 0) ∧ Regular (redLineaPar G e M) g) :
    hi_En 3 F G fun n l m => β (f n fun _ => l) (g n fun _ => m) := by
  choose M hM hf using hf
  choose M' hM' hg using hg
  let h (e e' : ℤ) : Hilo F G := hi_letra F G (hi_dosRed F G e e' (M e) (M' e')) fun n y =>
    β (f n fun _ => y false) (g n fun _ => y true)
  have k (e e' : ℤ) : hi_Nivel 3 (h e e') :=
    ⟨hi_letraBase (hi_dosLetra β (hM e) (hM' e') (hf e) (hg e')),fun _ C hC => absurd hC List.not_mem_nil,
      fun _ C hC => absurd hC List.not_mem_nil⟩
  refine (hi_En.suma (hi_clases F) (φ := fun e n l m => ∑ e' ∈ hi_clases G, (h e e').valor n l m) fun e _ =>
    hi_En.suma (hi_clases G) (φ := fun e' => (h e e').valor) fun e' _ => hi_En.uno (k e e')).igual
      fun n _ l _ m _ => ?_
  have v (e e' : ℤ) : (h e e').valor n l m = if (Oblicua F → (2:ℤ) ∣ l + e) then
      (if (Oblicua G → (2:ℤ) ∣ m + e') then β (f n fun _ => l) (g n fun _ => m) else 0) else 0 := by
    rw [hi_letraValor,← ite_and]
    exact if_congr (hi_dosDentro n _) rfl rfl
  simp only [v]
  refine (hi_claseSuma F l _).symm.trans (sum_congr rfl fun e _ => ?_)
  split_ifs with q
  · exact (hi_claseSuma G m _).symm
  · exact sum_const_zero.symm

end
end ReinasTercero
