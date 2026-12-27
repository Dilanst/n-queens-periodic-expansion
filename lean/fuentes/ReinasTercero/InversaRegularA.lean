import ReinasTercero.Comun3

/-! # La inversa conserva los vectores regulares, parte A: palabras normalizadas y cruces. Demostrado.

`ir_Conserva A` dice que h A lleva vectores de líneas regulares en vectores regulares. La clase es cerrada por
sumas, escalares y productos normalizados, así que el polinomio de la inversa está en ella si lo están los
cruces G y el residuo R. Los cruces lo están por `LeyMargen` y, para el número del signo axial, por
`LeySumaLineas` (diseño, 6.1, puntos 1 y 2). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia ReinasOperador ReinasL2
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-! ## 1. Sucesiones y sumas en una familia -/

/-- Una sucesión regular, leída como peso que no depende de las etiquetas, en cualquier red. -/
theorem ir_constante {c : ℕ → E} (h : Regular (⟨[],[],[],[]⟩ : Red Empty) fun n _ => c n) (R : Red V) :
    Regular R fun n _ => c n :=
  h.trae (R' := R) (fun e _ => e.elim) (fun _ _ _ => ⟨by simp,by simp⟩) (fun _ _ => by intro π hπ; cases hπ)
    (by simp) (by simp)

/-- La suma normalizada en todas las líneas de una familia, si el peso es regular en cada clase de paridad. -/
theorem ir_sumaFamilia (hS : LeySumaLineas) (F : Fam) {g : ℕ → (Unit → ℤ) → E}
    (h : ∀ e, ∃ mallas, (∀ W ∈ mallas, W.c ≠ 0) ∧ Regular (redLineaPar F e mallas) g) :
    Regular (⟨[],[],[],[]⟩ : Red Empty) fun n _ => (1/(n:ℝ)) • ∑ v ∈ lineasFis n F, g n fun _ => v := by
  obtain ⟨L₀,h₀,r₀⟩ := h 0
  obtain ⟨L₁,h₁,r₁⟩ := h 1
  have k₀ := hS F 0 L₀ g h₀ r₀
  have k₁ := hS F 1 L₁ g h₁ r₁
  by_cases o : Oblicua F
  · refine (k₀.co_mas k₁).co_igual (N := 0) fun n _ _ x _ => ?_
    rw [← smul_add,← sum_add_distrib]
    congr 1
    refine sum_congr rfl fun v _ => ?_
    by_cases p : (2:ℤ) ∣ v
    · rw [if_pos fun _ => by simpa using p,if_neg fun a => by have := a o; omega,add_zero]
    · rw [if_neg fun a => p (by simpa using a o),if_pos fun _ => by omega,zero_add]
  · refine k₀.co_igual (N := 0) fun n _ _ x _ => ?_
    congr 1
    exact sum_congr rfl fun v _ => (if_pos fun a => absurd a o).symm

/-- La suma en todas las líneas, familia a familia, con valores en un espacio normado. -/
theorem ir_sumaLineas {n : ℕ} (g : Fam × ℤ → E) :
    ∑ l : LinFis n, g l.val = ∑ F, ∑ v ∈ lineasFis n F, g (F,v) := by
  rw [Finset.sum_coe_sort (todasFis n) g,todasFis,sum_biUnion]
  · refine sum_congr rfl fun F _ => sum_image fun a _ b _ h => (Prod.mk.inj h).2
  · intro F _ F' _ h
    refine disjoint_left.mpr fun l h1 h2 => h ?_
    obtain ⟨a,_,rfl⟩ := mem_image.mp h1
    obtain ⟨b,_,e⟩ := mem_image.mp h2
    exact (Prod.mk.inj e).1.symm

variable {u : ∀ n, LinFis n → ℝ}

theorem ir_vec (u : ∀ n, LinFis n → ℝ) {n : ℕ} (l : LinFis n) : ma_Vec u l.val.1 n (fun _ => l.val.2) = u n l :=
  co_vecVale (u := u) (x := fun _ => l.val.2) (enTodas.mp l.2)

/-- Un vector de líneas regular está acotado desde un tamaño. -/
theorem ir_acotado (hu : LineaRegular u) : ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ n ≥ N, 0 < n → ∀ l, |u n l| ≤ B := by
  have h (F : Fam) : ∃ (B : ℝ) (N : ℕ), 0 ≤ B ∧ ∀ n ≥ N, 0 < n → ∀ v ∈ lineasFis n F,
      |ma_Vec u F n fun _ => v| ≤ B := by
    obtain ⟨L,_,k,h⟩ := hu F
    obtain ⟨C,_,N,hC,h⟩ := h 0
    exact ⟨C,N,hC,fun n hn hp v hv => (h n hn hp fun _ => v).1 ((dentroLinea _ _ _ _).mpr hv)⟩
  choose B N hB h using h
  refine ⟨∑ F, B F,∑ F, N F,sum_nonneg fun F _ => hB F,fun n hn hp l => ?_⟩
  rw [← ir_vec u l]
  have h1 : N l.val.1 ≤ ∑ F, N F := single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (mem_univ _)
  exact (h _ n (h1.trans hn) hp _ (enTodas.mp l.2)).trans
    (single_le_sum (f := B) (fun F _ => hB F) (mem_univ _))

/-! ## 2. Matrices que conservan los vectores regulares -/

/-- La matriz, normalizada, lleva vectores de líneas regulares en vectores de líneas regulares. -/
def ir_Conserva (A : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  ∀ u : ∀ n, LinFis n → ℝ, LineaRegular u → LineaRegular fun n l => (1/(n:ℝ)) * (A n).mulVec (u n) l

variable {A B : ∀ n, Matrix (LinFis n) (LinFis n) ℝ}

theorem ir_Conserva.mas (hA : ir_Conserva A) (hB : ir_Conserva B) : ir_Conserva fun n => A n + B n := by
  intro u hu
  simpa only [Matrix.add_mulVec,Pi.add_apply,mul_add] using (hA u hu).co_mas (hB u hu)

theorem ir_Conserva.escala (hA : ir_Conserva A) (c : ℝ) : ir_Conserva fun n => c • A n := by
  intro u hu
  have h := (hA u hu).co_escala c
  simpa only [Matrix.smul_mulVec_assoc,Pi.smul_apply,smul_eq_mul,mul_left_comm] using h

theorem ir_Conserva.por (hA : ir_Conserva A) (hB : ir_Conserva B) :
    ir_Conserva fun n => (1/(n:ℝ)) • (A n * B n) := by
  intro u hu
  have h := hA _ (hB u hu)
  have e (n : ℕ) (l : LinFis n) : (1/(n:ℝ)) * ((1/(n:ℝ)) • (A n * B n)).mulVec (u n) l =
      (1/(n:ℝ)) * (A n).mulVec (fun l => (1/(n:ℝ)) * (B n).mulVec (u n) l) l := by
    have k : (fun l => (1/(n:ℝ)) * (B n).mulVec (u n) l) = (1/(n:ℝ)) • (B n).mulVec (u n) := rfl
    rw [k,Matrix.mulVec_smul,Matrix.mulVec_mulVec,Matrix.smul_mulVec_assoc]
  simpa only [e] using h

theorem ir_Conserva.potencia (hA : ir_Conserva A) (k : ℕ) : ir_Conserva fun n => pn (A n) k := by
  induction k with
  | zero => simpa only [pn,pow_zero,one_smul,zero_add,pow_one] using hA
  | succ k ih => simpa only [pnPaso] using hA.por ih

theorem ir_Conserva.suma {ι : Type} (s : Finset ι) {A : ι → ∀ n, Matrix (LinFis n) (LinFis n) ℝ}
    (h : ∀ i ∈ s, ir_Conserva (A i)) : ir_Conserva fun n => ∑ i ∈ s, A i n := by
  induction s using Finset.induction_on with
  | empty =>
    intro u _
    simpa using co_lineaCte 0
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self _ _)).mas (ih fun j hj => h j (mem_insert_of_mem hj))

variable {P : Perfil} {T : ∀ n, Fin n → Fin n → ℝ}

/-- El polinomio de la inversa conserva los vectores regulares si lo hacen los cruces y el residuo. -/
theorem ir_polinomio {hp : Fisico P} {L : Espacio →L[ℝ] Espacio} {S : ℕ} (hG : ir_Conserva (co_G T))
    (hR : ir_Conserva (co_R hp L S)) : ir_Conserva (co_A hp L S T) := by
  have hD : ir_Conserva (co_D hp L S T) := (ir_Conserva.suma _ fun k _ => (hG.potencia k).escala _).mas hR
  have hT : ir_Conserva (co_T hp L S T) := by
    simpa only [neg_one_smul] using ((hG.mas hD).mas (hG.por hD)).escala (-1)
  have hU : ir_Conserva (co_U hp L S T) := ir_Conserva.suma _ fun i _ => hT.potencia i
  exact (hD.mas hU).mas (hD.por hU)

/-! ## 3. Los cruces -/

/-- h G u es el margen de T por la suma de las otras líneas de la casilla, más un número por el signo axial. -/
theorem ir_cruces (hM : LeyMargen) (hS : LeySumaLineas) (hT : TablaRegular T) : ir_Conserva (co_G T) := by
  intro u hu
  let w (G : Fam) (n : ℕ) (l : LinFis n) : ℝ :=
    ma_Mar n (fun i j => T n i j * ∑ F, if G = F then 0 else u n (ma_Lin n F (i,j))) l.val
  have hw (G : Fam) : LineaRegular (w G) := by
    refine hM _ (hT.co_mul (co_tablaSuma univ fun F _ => ?_))
    by_cases h : G = F
    · simpa only [h,if_true] using co_tablaCte 0
    · simpa only [h,if_false] using hu.co_lectura F
  let c (n : ℕ) : ℝ := ∑ F, signoAx F * ((1/(n:ℝ)) • ∑ v ∈ lineasFis n F, ma_Vec u F n fun _ => v)
  have hc : Regular (⟨[],[],[],[]⟩ : Red Empty) fun n _ => c n := by
    refine co_regularSuma univ fun F _ => (regularCte _ (signoAx F)).co_mul (ir_sumaFamilia hS F fun e => ?_)
    obtain ⟨L,hL,h⟩ := hu F
    exact ⟨L,hL,h.co_sube (List.Subset.refl _) (by simp [redLinea]) (List.Subset.refl _) (List.Subset.refl _)⟩
  refine co_lineaDe (φ := fun G n x => ma_Vec (w G) G n x + signoAx G/2 * c n) (N := 0) (fun G => ?_)
    fun n _ hn l => ?_
  · obtain ⟨L,hL,h⟩ := hw G G
    exact ⟨L,hL,h.co_mas ((regularCte _ (signoAx G/2)).co_mul (ir_constante hc _))⟩
  · dsimp only
    rw [co_GAccion hn,ir_vec (w l.val.1) l]
    congr 2
    simp only [c,smul_eq_mul]
    have e : ∑ b : LinFis n, signoAx b.val.1 * u n b =
        ∑ b : LinFis n, (fun l : Fam × ℤ => signoAx l.1 * ma_Vec u l.1 n fun _ => l.2) b.val :=
      sum_congr rfl fun b _ => by dsimp only; rw [ir_vec u b]
    rw [e,ir_sumaLineas fun l : Fam × ℤ => signoAx l.1 * ma_Vec u l.1 n fun _ => l.2,mul_sum]
    refine sum_congr rfl fun F _ => ?_
    dsimp only
    rw [← mul_sum]; ring

end
end ReinasTercero
#print axioms ReinasTercero.ir_polinomio
#print axioms ReinasTercero.ir_cruces
