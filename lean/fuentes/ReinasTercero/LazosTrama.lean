import ReinasTercero.ArmazonLibre

/-! # Tramas: sumas en líneas de todas las familias, con vectores, cruces y enlaces del campo

En una trama cada etiqueta es una línea del tablero, de la familia que sea. Su valor es un producto de vectores
de líneas, cruces de tablas y enlaces del campo de la raíz. Si los vectores y las tablas son regulares, la suma
normalizada en todas las etiquetas sólo ve la paridad: con las familias fijas es un armazón de etiquetas libres,
o es cero porque se cruzan dos líneas de la misma familia. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

/-! ## 1. Definición -/

/-- Los factores de una trama: vectores leídos en una etiqueta, tablas leídas en el cruce de dos y enlaces del
campo entre dos. -/
structure la_Trama (V : Type) where
  A : Type
  [finA : Fintype A]
  B : Type
  [finB : Fintype B]
  I : Type
  [finI : Fintype I]
  linea : A → V
  vector : A → ∀ n, LinFis n → ℝ
  corte : B → V × V
  tabla : B → ∀ n, Fin n → Fin n → ℝ
  enlace : I → V × V

attribute [instance] la_Trama.finA la_Trama.finB la_Trama.finI

namespace la_Trama
variable {V : Type} (G : la_Trama V)

/-- Los vectores y las tablas son regulares. -/
def Bien : Prop := (∀ a, LineaRegular (G.vector a)) ∧ ∀ b, TablaRegular (G.tabla b)

/-- El producto de todos los factores cuando en la etiqueta v está la línea y v. -/
def valor (n : ℕ) (y : V → Fam × ℤ) : ℝ :=
  (∏ a, ma_Vec (G.vector a) (y (G.linea a)).1 n fun _ => (y (G.linea a)).2) *
    (∏ b, cruceM (G.tabla b) n (y (G.corte b).1) (y (G.corte b).2)) *
      ∏ i, (n:ℝ) * campoFis n (fun i j => tablaRaiz n i j/n) (y (G.enlace i).1) (y (G.enlace i).2)

/-- La suma en todas las líneas del tablero, con un factor 1/n por etiqueta. -/
def suma [Fintype V] (n : ℕ) : ℝ :=
  (1/(n:ℝ))^Fintype.card V * ∑ l : V → LinFis n, G.valor n fun v => (l v).val

end la_Trama

/-! ## 2. Separación por familias -/

/-- Una suma en varias líneas físicas se separa por las familias de cada una. -/
theorem la_familias {V : Type} [Fintype V] (n : ℕ) (g : (V → Fam × ℤ) → ℝ) :
    ∑ l : V → LinFis n, g (fun v => (l v).val) =
      ∑ fam : V → Fam, ∑ x ∈ Fintype.piFinset fun v => lineasFis n (fam v), g fun v => (fam v,x v) := by
  rw [sum_sigma']
  refine sum_bij' (fun l _ => ⟨fun v => (l v).val.1,fun v => (l v).val.2⟩)
    (fun p hp v => ⟨(p.1 v,p.2 v),enTodas.mpr (Fintype.mem_piFinset.mp (mem_sigma.mp hp).2 v)⟩)
    (fun l _ => mem_sigma.mpr ⟨mem_univ _,Fintype.mem_piFinset.mpr fun v => enTodas.mp (l v).2⟩)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

/-! ## 3. La suma de una trama sólo ve la paridad -/

/-- Con las familias fijas y todos los cruces entre familias distintas, la parte de la trama es un armazón. -/
theorem la_parte (h : LeyArmazon) {V : Type} [Fintype V] {G : la_Trama V} (hG : G.Bien) (fam : V → Fam)
    (hf : ∀ b, fam (G.corte b).1 ≠ fam (G.corte b).2) : Pares 3 fun n => (1/(n:ℝ))^Fintype.card V *
      ∑ x ∈ Fintype.piFinset fun v => lineasFis n (fam v), G.valor n fun v => (fam v,x v) := by
  let cr : List (V × V) := (univ : Finset G.B).toList.map G.corte
  let su : List V := (univ : Finset V).toList
  have hcr : ∀ p ∈ cr, fam p.1 ≠ fam p.2 := fun p hp => by
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    exact hf b
  have hcu : ∀ v, v ∈ su ∨ ∃ p ∈ cr, v = p.1 ∨ v = p.2 := fun v => Or.inl (mem_toList.mpr (mem_univ v))
  choose La hLa hra using fun a => hG.1 a (fam (G.linea a))
  choose Lb hLb hrb using hG.2
  let ma : List (Cara V) := ((univ : Finset G.A).toList.flatMap fun a => al_mallasLinea (G.linea a) (La a)) ++
    (univ : Finset G.B).toList.flatMap fun b => al_mallasCruce fam (G.corte b) (Lb b)
  have hma : ∀ W ∈ ma, W.c ≠ 0 := by
    refine co_noCero (fun W hW => ?_) fun W hW => ?_
    · obtain ⟨a,_,k⟩ := List.mem_flatMap.mp hW
      exact al_noNulasLinea (hLa a) W k
    · obtain ⟨b,_,k⟩ := List.mem_flatMap.mp hW
      exact al_noNulasCruce (hLb b) W k
  let peso : ℕ → (V → ℤ) → ℝ := fun n x =>
    (∏ a, ma_Vec (G.vector a) (fam (G.linea a)) n fun _ => x (G.linea a)) *
      ∏ b, cruceM (G.tabla b) n (fam (G.corte b).1,x (G.corte b).1) (fam (G.corte b).2,x (G.corte b).2)
  have enCr (b : G.B) : G.corte b ∈ cr := List.mem_map.mpr ⟨b,mem_toList.mpr (mem_univ b),rfl⟩
  have hreg : Regular (al_red fam cr su ma) peso := by
    refine (co_regularProd univ fun a _ => ?_).co_mul (co_regularProd univ fun b _ => ?_)
    · refine al_lineaRegular hcr hcu (hra a) fun W hW => List.mem_append_left _ ?_
      exact List.mem_flatMap.mpr ⟨a,mem_toList.mpr (mem_univ a),hW⟩
    · refine al_cruceRegular (hrb b) (enCr b) fun W hW => List.mem_append_right _ ?_
      exact List.mem_flatMap.mpr ⟨b,mem_toList.mpr (mem_univ b),hW⟩
  refine (al_pares (en := G.enlace) h hcr hcu hma hreg).desde (N := 1) fun n hn => ?_
  refine Eq.trans ?_ (al_total (by omega) hcr hcu fun x p hp k => ?_).symm
  · rfl
  · obtain ⟨b,_,rfl⟩ := List.mem_map.mp hp
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ b) (al_cruceFuera _ (by omega) k))

/-- La suma de una trama con vectores y tablas regulares sólo ve la paridad. -/
theorem la_tramaPares (h : LeyArmazon) {V : Type} [Fintype V] {G : la_Trama V} (hG : G.Bien) :
    Pares 3 G.suma := by
  refine (paresSuma univ (f := fun (fam : V → Fam) (n : ℕ) => (1/(n:ℝ))^Fintype.card V *
    ∑ x ∈ Fintype.piFinset fun v => lineasFis n (fam v), G.valor n fun v => (fam v,x v)) fun fam _ => ?_).desde
      (N := 0) fun n _ => by unfold la_Trama.suma; rw [la_familias n (G.valor n),mul_sum]
  by_cases hf : ∀ b, fam (G.corte b).1 ≠ fam (G.corte b).2
  · exact la_parte h hG fam hf
  · push_neg at hf
    obtain ⟨b,hb⟩ := hf
    refine (paresCte 3 0).desde (N := 0) fun n _ => mul_eq_zero_of_right _ (sum_eq_zero fun x _ => ?_)
    refine mul_eq_zero_of_left (mul_eq_zero_of_right _ (prod_eq_zero (mem_univ b) ?_)) _
    dsimp only
    rw [hb]
    exact co_cruceMisma _ _ _

end
end ReinasTercero
#print axioms ReinasTercero.la_tramaPares
