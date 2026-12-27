import ReinasTercero.HilosG
import ReinasTercero.HojaFija

/-! # Los hilos en los que se parte el campo de la raíz

n veces el campo es el proyector axial menos el polinomio de la inversa, con error O(1/n³) (`co_campo`). El
polinomio se hace con sumas, escalares y productos normalizados a partir de los cruces G = M + E y del
residuo R. Una matriz tiene la forma (α, β) si es α M + β h M M más una suma finita de hilos de nivel tres.
Esas formas se suman, y en el producto normalizado sólo queda α α' en la segunda, porque lo demás ya tiene
nivel tres: es contar en t módulo t³ con M en lugar de t. G tiene la forma (1, 0), la primera aproximación
de la inversa la (−1, 1), el defecto la (0, 0), y el polinomio la (−1, 1). Así el campo es M − h M M más
hilos sueltos. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia ReinasOperador ReinasL2
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {T : ∀ n, Fin n → Fin n → ℝ} {A B : ∀ n, Matrix (LinFis n) (LinFis n) ℝ} {α β α' β' : ℝ}

/-! ## 1. Las tres letras -/

/-- La matriz de los cruces directos, por n. -/
def hi_M (T : ∀ n, Fin n → Fin n → ℝ) (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ :=
  Matrix.of fun a b => cruceM T n a.val b.val

/-- El proyector axial, por n. -/
def hi_E (n : ℕ) : Matrix (LinFis n) (LinFis n) ℝ := Matrix.of fun a b => signoAx a.val.1 * signoAx b.val.1/2

theorem hi_matM (hT : TablaRegular T) : hi_Mat 1 (hi_M T) := fun F G =>
  (hi_cruceEn hT F G).igual fun n _ l hl m hm => by rw [hi_nucleo _ hl hm]; rfl

theorem hi_matE : hi_Mat 3 hi_E := fun F G =>
  (hi_dosEn (F := F) (G := G) (ContinuousLinearMap.mul ℝ ℝ) (f := fun _ _ => signoAx F)
    (g := fun _ _ => signoAx G/2) (fun _ => ⟨[],by simp,regularCte _ _⟩)
    fun _ => ⟨[],by simp,regularCte _ _⟩).igual
      fun n _ l hl m hm => by rw [hi_nucleo _ hl hm]; exact mul_div_assoc _ _ _

/-- El producto escalar como forma bilineal continua. -/
def hi_escalar : Espacio →L[ℝ] Espacio →L[ℝ] ℝ :=
  (innerₗ Espacio).mkContinuous₂ 1 fun x y => by
    rw [innerₗ_apply,one_mul]; exact norm_inner_le_norm _ _

/-- El residuo tiene nivel tres: las columnas suavizadas son regulares con la paridad fija. -/
theorem hi_matR (hP : LeyPerfilRegular) {P : Perfil} (hp : Fisico P) {S : ℕ} (hS : 3 ≤ S)
    (L : Espacio →L[ℝ] Espacio) : hi_Mat 3 (co_R hp L S) := fun F G => by
  have r (F : Fam) (e : ℤ) : ∃ M, (∀ W ∈ M, W.c ≠ 0) ∧
      Regular (redLineaPar F e M) fun n (x : Unit → ℤ) => co_Fi hp S (nodoL n (F,x ())) :=
    columnasNodo hP hp hS F e
  refine (hi_dosEn (F := F) (G := G) hi_escalar (f := fun n x => co_Fi hp S (nodoL n (F,x ())))
    (g := fun n x => L (co_Fi hp S (nodoL n (G,x ())))) (r F) fun e => ?_).igual
      fun n _ l hl m hm => by rw [hi_nucleo _ hl hm]; rfl
  obtain ⟨M,hM,h⟩ := r G e
  exact ⟨M,hM,h.co_lineal L⟩

/-! ## 2. Las formas (α, β) -/

/-- A es α M + β h M M más hilos de nivel tres. -/
def hi_Forma (T : ∀ n, Fin n → Fin n → ℝ) (α β : ℝ) (A : ∀ n, Matrix (LinFis n) (LinFis n) ℝ) : Prop :=
  hi_Mat 3 fun n => A n - α • hi_M T n - β • ((1/(n:ℝ)) • (hi_M T n * hi_M T n))

theorem hi_Forma.igual (h : hi_Forma T α β A) (e : ∀ n, 0 < n → B n = A n) : hi_Forma T α β B :=
  hi_Mat.igual h fun n hn => by rw [e n hn]

theorem hi_Forma.vale (h : hi_Forma T α β A) (a : α' = α) (b : β' = β) : hi_Forma T α' β' A := by
  rw [a,b]; exact h

theorem hi_Forma.mas (hA : hi_Forma T α β A) (hB : hi_Forma T α' β' B) :
    hi_Forma T (α+α') (β+β') fun n => A n + B n :=
  (hi_Mat.mas hA hB).igual fun n _ => by beta_reduce; module

theorem hi_Forma.escala (hA : hi_Forma T α β A) (c : ℝ) : hi_Forma T (c*α) (c*β) fun n => c • A n :=
  (hi_Mat.escala hA c).igual fun n _ => by beta_reduce; module

theorem hi_formaDe (hA : hi_Mat 3 A) : hi_Forma T 0 0 A := hA.igual fun n _ => by simp

theorem hi_Forma.suma {ι : Type} (s : Finset ι) {A : ι → ∀ n, Matrix (LinFis n) (LinFis n) ℝ} {α β : ι → ℝ}
    (h : ∀ a ∈ s, hi_Forma T (α a) (β a) (A a)) :
    hi_Forma T (∑ a ∈ s, α a) (∑ a ∈ s, β a) fun n => ∑ a ∈ s, A a n := by
  induction s using Finset.induction_on with
  | empty => simpa using hi_formaDe hi_Mat.cero
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).mas (ih fun b hb => h b (mem_insert_of_mem hb))

/-- Sin el primer término queda nivel dos. -/
theorem hi_Forma.dos (hT : TablaRegular T) (hA : hi_Forma T α β A) : hi_Mat 2 fun n => A n - α • hi_M T n := by
  have h := hi_matM hT
  exact ((hi_Mat.baja hA (by norm_num : 2 ≤ 3)).mas
    ((h.por h le_rfl le_rfl (by norm_num : 2 ≤ 1+1) (by norm_num)).escala β)).igual fun n _ => by module

/-- En el producto normalizado sólo queda α α' h M M, y lo demás tiene nivel tres. -/
theorem hi_Forma.por (hT : TablaRegular T) (hA : hi_Forma T α β A) (hB : hi_Forma T α' β' B) :
    hi_Forma T 0 (α*α') fun n => (1/(n:ℝ)) • (A n * B n) := by
  have h := hi_matM hT
  have a := hA.dos hT
  have b := hB.dos hT
  have u := (h.por b le_rfl (by norm_num) (by norm_num : 3 ≤ 1+2) le_rfl).escala α
  have v := (a.por h (by norm_num) le_rfl (by norm_num : 3 ≤ 2+1) le_rfl).escala α'
  have w := a.por b (by norm_num) (by norm_num) (by norm_num : 3 ≤ 2+2) le_rfl
  refine ((u.mas v).mas w).igual fun n _ => ?_
  simp only [mul_sub,sub_mul,Matrix.mul_smul,Matrix.smul_mul]
  module

/-- Las potencias normalizadas. -/
theorem hi_Forma.potencia (hT : TablaRegular T) (hA : hi_Forma T α β A) (k : ℕ) :
    hi_Forma T (if k = 0 then α else 0) (if k = 0 then β else if k = 1 then α*α else 0)
      fun n => pn (A n) k := by
  induction k with
  | zero => simpa only [pn,pow_zero,one_smul,zero_add,pow_one,if_true] using hA
  | succ k ih =>
    have h := hA.por hT ih
    simp only [← pnPaso] at h
    rcases k with _ | k
    · simpa using h
    · simpa using h

/-! ## 3. El polinomio de la inversa -/

variable {P : Perfil} {hp : Fisico P} {L : Espacio →L[ℝ] Espacio} {S : ℕ}

theorem hi_formaG : hi_Forma T 1 0 (co_G T) :=
  hi_matE.igual fun n hn => by
    rw [one_smul,zero_smul,sub_zero]
    ext a b
    rw [Matrix.sub_apply,co_GVale hn a b]
    exact add_sub_cancel_left (cruceM T n a.val b.val) _

theorem hi_formaD (hT : TablaRegular T) (hR : hi_Mat 3 (co_R hp L S)) : hi_Forma T (-1) 1 (co_D hp L S T) := by
  have h := (hi_Forma.suma (T := T) (range (2*(S+1)+1)) fun k _ =>
    (hi_formaG.potencia hT k).escala ((-1:ℝ)^(k+1))).mas (hi_formaDe hR)
  have e1 : ∑ k ∈ range (2*(S+1)+1), (-1:ℝ)^(k+1) * (if k = 0 then 1 else 0) + 0 = -1 := by
    rw [add_zero,sum_eq_single 0 (fun k _ hk => by rw [if_neg hk,mul_zero]) fun h =>
      absurd (mem_range.mpr (by omega)) h]
    norm_num
  have e2 : ∑ k ∈ range (2*(S+1)+1),
      (-1:ℝ)^(k+1) * (if k = 0 then 0 else if k = 1 then 1*1 else 0) + 0 = 1 := by
    rw [add_zero,sum_eq_single 1 (fun k _ hk => by split_ifs <;> simp) fun h =>
      absurd (mem_range.mpr (by omega)) h]
    norm_num
  rw [e1,e2] at h
  exact h

theorem hi_formaT (hT : TablaRegular T) (hR : hi_Mat 3 (co_R hp L S)) : hi_Forma T 0 0 (co_T hp L S T) := by
  have g := hi_formaG (T := T)
  have d := hi_formaD hT hR
  exact (((g.mas d).mas (g.por hT d)).escala (-1)).vale (by norm_num) (by norm_num) |>.igual fun n _ => by
    rw [neg_one_smul]; rfl

theorem hi_formaU (hT : TablaRegular T) (hR : hi_Mat 3 (co_R hp L S)) : hi_Forma T 0 0 (co_U hp L S T) := by
  have h := hi_Forma.suma (T := T) (range S) fun k _ => (hi_formaT hT hR).potencia hT k
  simpa using h

/-- El polinomio de la inversa es −M + h M M más hilos de nivel tres. -/
theorem hi_formaA (hT : TablaRegular T) (hR : hi_Mat 3 (co_R hp L S)) : hi_Forma T (-1) 1 (co_A hp L S T) := by
  have d := hi_formaD hT hR
  have u := hi_formaU hT hR
  exact ((d.mas u).mas (d.por hT u)).vale (by norm_num) (by norm_num)

/-! ## 4. La ley -/

/-- La ley de los hilos, con hilos bien formados, sueltos y transversales. -/
theorem reduccionHilosFuerte : ReduccionHilosFuerte := by
  intro hP hT F G
  obtain ⟨P,hp,_,hc⟩ := co_raizCerca
  obtain ⟨L,_,_,hinv⟩ := co_inversa hp
  obtain ⟨C,N,hC,hD⟩ := hinv 3 tablaRaiz hc
  have hR := hi_matR hP hp le_rfl L
  have hB : hi_Mat 3 fun n => hi_E n - co_A hp L 3 tablaRaiz n - hi_M tablaRaiz n +
      (1/(n:ℝ)) • (hi_M tablaRaiz n * hi_M tablaRaiz n) :=
    (hi_matE.mas (hi_Mat.escala (hi_formaA hT hR) (-1))).igual fun n _ => by
      rw [neg_one_smul,neg_one_smul,one_smul]; abel
  obtain ⟨H,hH,hV⟩ := hB F G
  refine ⟨H,fun h hh => ?_,C,N,hC,fun n hn hp' l hl m hm => ?_⟩
  · obtain ⟨b,b1,b2⟩ := hH h hh
    exact hi_ley b (b1 (by norm_num)) (b2 le_rfl)
  · have k := co_campo hp' (hD n hn hp') ⟨(F,l),enTodas.mpr hl⟩ ⟨(G,m),enTodas.mpr hm⟩
    refine le_trans (le_of_eq (congrArg _ (congrArg _ ?_))) k
    rw [← hV n hp' l hl m hm]
    beta_reduce
    rw [hi_nucleo _ hl hm]
    simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply]
    have s : ∑ p : LinFis n, hi_M tablaRaiz n ⟨(F,l),enTodas.mpr hl⟩ p *
        hi_M tablaRaiz n p ⟨(G,m),enTodas.mpr hm⟩ =
        ∑ p ∈ todasFis n, cruceM tablaRaiz n (F,l) p * cruceM tablaRaiz n p (G,m) :=
      Finset.sum_coe_sort (todasFis n) fun p => cruceM tablaRaiz n (F,l) p * cruceM tablaRaiz n p (G,m)
    rw [s]
    change cruceM tablaRaiz n (F,l) (G,m) - _ +
      (signoAx F * signoAx G/2 - _ - cruceM tablaRaiz n (F,l) (G,m) + _) = _
    ring

end
end ReinasTercero
#print axioms ReinasTercero.reduccionHilosFuerte
