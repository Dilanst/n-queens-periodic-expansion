import ReinasTercero.LazosCamino

/-! # Las trazas cerradas de la inversa sólo ven la paridad

La inversa de la raíz es, por la definición del campo, la identidad más el proyector axial menos el campo; no
hace falta que la matriz sea invertible. Cada factor X M de la traza se abre en tres: el eslabón solo, el
proyector y el eslabón, y el campo y el eslabón. Al abrirlos todos queda una suma finita de trazas de palabras
no vacías de núcleos, y cada una sólo ve la paridad. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

/-- El proyector axial como núcleo. -/
def la_eje : la_Nucleo := .eje (fun _ l => signoAx l.val.1) fun _ l => signoAx l.val.1/2

theorem la_ejeBien : la_eje.Bien := ⟨co_lineaCte signoAx,co_lineaCte fun F => signoAx F/2⟩

/-- La inversa es la identidad más el proyector menos el campo, sea o no invertible la matriz. -/
theorem la_inversa (n : ℕ) (hn : 0 < n) :
    inversaT tablaRaiz n = 1 + la_eje.matriz n - la_Nucleo.campo.matriz n := by
  have hx : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  ext a b
  have e : campoFis n (fun i j => tablaRaiz n i j/n) a.val b.val = (matE n + 1 - inversaT tablaRaiz n) a b :=
    dif_pos ⟨a.2,b.2⟩
  simp only [Matrix.sub_apply,Matrix.add_apply,la_Nucleo.matriz,Matrix.of_apply,la_eje,la_Nucleo.en,e,matE,
    proyFis]
  field_simp
  ring

/-- Un eslabón como núcleo. -/
def la_eslabon (e : Eslabon) : la_Nucleo :=
  match e.tabla with
  | some T => .cruce e.m T
  | none => .eje (fun n l => e.m n l * signoAx l.val.1) fun _ l => signoAx l.val.1/2

theorem la_eslabonBien {e : Eslabon} (h : e.Bien) : (la_eslabon e).Bien := by
  obtain ⟨m,t⟩ := e
  cases t with
  | some T => exact ⟨h.1,h.2 T rfl⟩
  | none => exact ⟨LineaRegular.co_mul h.1 (co_lineaCte signoAx),co_lineaCte fun F => signoAx F/2⟩

theorem la_eslabonMatriz (e : Eslabon) (n : ℕ) : e.matriz n = (la_eslabon e).matriz n := by
  obtain ⟨m,t⟩ := e
  ext a b
  cases t with
  | some T =>
    simp only [Eslabon.matriz,la_eslabon,la_Nucleo.matriz,la_Nucleo.en,Matrix.diagonal_mul,Matrix.of_apply]
    rw [co_cruceN]; ring
  | none =>
    simp only [Eslabon.matriz,la_eslabon,la_Nucleo.matriz,la_Nucleo.en,Matrix.diagonal_mul,Matrix.of_apply,
      matE,proyFis]
    rw [mul_comm (2:ℝ),div_mul_eq_div_div]; ring

/-- Una palabra de núcleos seguida de factores X M, con al menos un factor: se abren uno a uno. -/
theorem la_abre (h : LeyArmazon) (L : List Eslabon) : ∀ w : List la_Nucleo, (∀ e ∈ L, e.Bien) →
    (∀ k ∈ w, k.Bien) → w ≠ [] ∨ L ≠ [] → Pares 3 fun n => Matrix.trace
      ((w.map fun k => k.matriz n).prod * (L.map fun e => inversaT tablaRaiz n * e.matriz n).prod) := by
  induction L with
  | nil =>
    intro w _ hw hn
    simpa only [List.map_nil,List.prod_nil,mul_one] using la_trazaPares h (hn.resolve_right fun k => k rfl) hw
  | cons e L ih =>
    intro w hL hw _
    have he : (la_eslabon e).Bien := la_eslabonBien (hL e List.mem_cons_self)
    have t (v : List la_Nucleo) (hv : ∀ k ∈ v, k.Bien) (v0 : v ≠ []) := ih (w++v)
      (fun e' he' => hL e' (List.mem_cons_of_mem _ he'))
      (fun k hk => (List.mem_append.mp hk).elim (hw k) (hv k))
      (Or.inl (List.append_ne_nil_of_right_ne_nil _ v0))
    have a := t [la_eslabon e] (by simpa using he) (List.cons_ne_nil _ _)
    have b := t [la_eje,la_eslabon e] (by simpa using ⟨la_ejeBien,he⟩) (List.cons_ne_nil _ _)
    have c := t [.campo,la_eslabon e] (by simpa using ⟨trivial,he⟩) (List.cons_ne_nil _ _)
    refine ((a.mas b).mas (c.escala (-1))).desde (N := 1) fun n hn => ?_
    simp only [List.map_append,List.prod_append,List.map_cons,List.prod_cons,List.map_nil,List.prod_nil,mul_one]
    rw [la_inversa n (by omega),la_eslabonMatriz,neg_one_mul,← sub_eq_add_neg,← Matrix.trace_add,
      ← Matrix.trace_sub]
    congr 1
    noncomm_ring

/-- Las trazas de productos de la inversa y eslabones sólo ven la paridad, por la ley de los armazones. -/
theorem la_lazos (h : LeyArmazon) : LeyLazos := fun L hL hb => by
  simpa only [List.map_nil,List.prod_nil,one_mul] using la_abre h L [] hb (fun k hk => by cases hk) (Or.inr hL)

/-- El enunciado del reparto. No hace falta saber que las masas de la raíz son regulares: sólo entran en el
campo, y de él se ocupa la ley de los armazones. -/
theorem reduccionLazosArmazon : ReduccionLazosArmazon := fun h _ => la_lazos h

end
end ReinasTercero
#print axioms ReinasTercero.la_lazos
#print axioms ReinasTercero.reduccionLazosArmazon
