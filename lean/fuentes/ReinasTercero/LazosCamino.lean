import ReinasTercero.LazosTrama

/-! # Palabras de núcleos y trazas

Un núcleo entre líneas es un vector por la matriz de cruces de una tabla, un producto de dos vectores o el
enlace del campo; su matriz lleva un factor 1/n. La traza del producto de una lista no vacía de esas matrices es
la suma de una trama con una etiqueta por núcleo. Se llega sin índices cíclicos: un camino entre dos etiquetas
de una trama se acorta sacando su primer núcleo, que añade una etiqueta, y el camino de un solo núcleo ya es un
factor más. La traza es el camino que sale de una etiqueta y vuelve a ella. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

/-! ## 1. Núcleos -/

/-- Los tres núcleos entre dos líneas a y b: u(a) por la masa de su cruce, u(a) w(b) y n veces el campo. -/
inductive la_Nucleo
  | cruce (u : ∀ n, LinFis n → ℝ) (T : ∀ n, Fin n → Fin n → ℝ)
  | eje (u w : ∀ n, LinFis n → ℝ)
  | campo

namespace la_Nucleo

def Bien : la_Nucleo → Prop
  | .cruce u T => LineaRegular u ∧ TablaRegular T
  | .eje u w => LineaRegular u ∧ LineaRegular w
  | .campo => True

def en (n : ℕ) (a b : LinFis n) : la_Nucleo → ℝ
  | .cruce u T => u n a * cruceM T n a.val b.val
  | .eje u w => u n a * w n b
  | .campo => (n:ℝ) * campoFis n (fun i j => tablaRaiz n i j/n) a.val b.val

/-- La matriz, con el factor 1/n. -/
def matriz (n : ℕ) (k : la_Nucleo) : Matrix (LinFis n) (LinFis n) ℝ :=
  Matrix.of fun a b => (1/(n:ℝ)) * k.en n a b

end la_Nucleo

/-! ## 2. Añadir un núcleo o una etiqueta a una trama -/

namespace la_Trama
variable {V : Type} (G : la_Trama V)

/-- La trama con un núcleo más, de la etiqueta p a la q. -/
def pon (p q : V) : la_Nucleo → la_Trama V
  | .cruce u T => ⟨Option G.A,Option G.B,G.I,fun a => a.elim p G.linea,fun a => a.elim u G.vector,
      fun b => b.elim (p,q) G.corte,fun b => b.elim T G.tabla,G.enlace⟩
  | .eje u w => ⟨Option (Option G.A),G.B,G.I,fun a => a.elim p fun a => a.elim q G.linea,
      fun a => a.elim u fun a => a.elim w G.vector,G.corte,G.tabla,G.enlace⟩
  | .campo => ⟨G.A,G.B,Option G.I,G.linea,G.vector,G.corte,G.tabla,fun i => i.elim (p,q) G.enlace⟩

variable {G}

theorem pon_bien (h : G.Bien) (p q : V) {k : la_Nucleo} (hk : k.Bien) : (G.pon p q k).Bien := by
  cases k with
  | cruce u T => exact ⟨fun a => a.casesOn hk.1 h.1,fun b => b.casesOn hk.2 h.2⟩
  | eje u w => exact ⟨fun a => a.casesOn hk.1 fun a => a.casesOn hk.2 h.1,h.2⟩
  | campo => exact h

theorem pon_valor (p q : V) (k : la_Nucleo) (n : ℕ) (l : V → LinFis n) :
    (G.pon p q k).valor n (fun v => (l v).val) = G.valor n (fun v => (l v).val) * k.en n (l p) (l q) := by
  have e (u : ∀ n, LinFis n → ℝ) (v : V) : ma_Vec u (l v).val.1 n (fun _ => (l v).val.2) = u n (l v) :=
    co_vecVale (x := fun _ => (l v).val.2) (enTodas.mp (l v).2)
  cases k with
  | cruce u T =>
    simp only [valor,pon,Fintype.prod_option,Option.elim,e,la_Nucleo.en]
    ring
  | eje u w =>
    simp only [valor,pon,Fintype.prod_option,Option.elim,e,la_Nucleo.en]
    ring
  | campo =>
    simp only [valor,pon,Fintype.prod_option,Option.elim,la_Nucleo.en]
    ring

variable (G)

/-- La misma trama con una etiqueta más, que no toca ningún factor. -/
def sube : la_Trama (Option V) :=
  ⟨G.A,G.B,G.I,fun a => some (G.linea a),G.vector,fun b => (some (G.corte b).1,some (G.corte b).2),G.tabla,
    fun i => (some (G.enlace i).1,some (G.enlace i).2)⟩

/-- La trama sin factores. -/
def nada : la_Trama V := ⟨Empty,Empty,Empty,Empty.elim,fun a => a.elim,Empty.elim,fun b => b.elim,Empty.elim⟩

end la_Trama

/-! ## 3. Caminos -/

/-- Suma en las líneas de una etiqueta más. Vale con cualquier modo de enumerar las funciones. -/
theorem la_sumaOpcion {V X : Type} [Fintype X] {_ : Fintype (V → X)} {_ : Fintype (Option V → X)}
    (f : (Option V → X) → ℝ) : ∑ l, f l = ∑ l : V → X, ∑ c, f fun o => o.elim c l := by
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv ((Equiv.piOptionEquivProd (β := fun _ : Option V => X)).trans (Equiv.prodComm _ _))
    _ _ fun l => congrArg f (funext fun o => ?_)
  cases o <;> rfl

/-- Suma en las líneas de una sola etiqueta. -/
theorem la_sumaUna {X : Type} [Fintype X] {_ : Fintype (Unit → X)} (f : (Unit → X) → ℝ) :
    ∑ l, f l = ∑ c, f fun _ => c :=
  Fintype.sum_equiv (Equiv.funUnique Unit X) _ _ fun _ => rfl

/-- Una trama con un camino de núcleos entre dos etiquetas p y q sólo ve la paridad. -/
theorem la_camino (h : LeyArmazon) (w : List la_Nucleo) : ∀ k : la_Nucleo, (∀ k' ∈ k :: w, k'.Bien) →
    ∀ {V : Type} [Fintype V] {G : la_Trama V}, G.Bien → ∀ p q : V,
      Pares 3 fun n => (1/(n:ℝ))^Fintype.card V * ∑ l : V → LinFis n, G.valor n (fun v => (l v).val) *
        ((n:ℝ) * ((k :: w).map fun k => k.matriz n).prod (l p) (l q)) := by
  induction w with
  | nil =>
    intro k hk V _ G hG p q
    refine (la_tramaPares h (G.pon_bien hG p q (hk k List.mem_cons_self))).desde (N := 1) fun n hn => ?_
    have hx : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    unfold la_Trama.suma
    congr 1
    refine sum_congr rfl fun l _ => ?_
    rw [la_Trama.pon_valor]
    simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,la_Nucleo.matriz,Matrix.of_apply]
    rw [← mul_assoc (n:ℝ),mul_one_div_cancel hx,one_mul]
  | cons k' w ih =>
    intro k hk V _ G hG p q
    have a := ih k' (fun j hj => hk j (List.mem_cons_of_mem _ hj)) (G := G.sube.pon (some p) none k)
      (la_Trama.pon_bien (G := G.sube) hG _ _ (hk k List.mem_cons_self)) none (some q)
    refine a.desde (N := 1) fun n hn => ?_
    have hx : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    rw [Fintype.card_option,pow_succ,mul_assoc,la_sumaOpcion]
    congr 1
    rw [mul_sum]
    refine sum_congr rfl fun l _ => ?_
    rw [List.map_cons,List.prod_cons,Matrix.mul_apply,mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun c _ => ?_
    rw [la_Trama.pon_valor]
    simp only [Option.elim,la_Nucleo.matriz,Matrix.of_apply]
    change G.valor n (fun v => (l v).val) * _ = _ * (G.valor n (fun v => (l v).val) * _ * _)
    field_simp
    ring

/-- La traza del producto de una lista no vacía de núcleos sólo ve la paridad. -/
theorem la_trazaPares (h : LeyArmazon) {w : List la_Nucleo} (hw : w ≠ []) (hb : ∀ k ∈ w, k.Bien) :
    Pares 3 fun n => Matrix.trace (w.map fun k => k.matriz n).prod := by
  obtain ⟨k,w,rfl⟩ := List.exists_cons_of_ne_nil hw
  have g : (la_Trama.nada : la_Trama Unit).Bien := ⟨fun a => a.elim,fun b => b.elim⟩
  refine (la_camino h w k hb g () ()).desde (N := 1) fun n hn => ?_
  have hx : (n:ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  rw [la_sumaUna,mul_sum,Matrix.trace]
  refine sum_congr rfl fun a _ => ?_
  have u : (la_Trama.nada : la_Trama Unit).valor n (fun _ => a.val) = 1 := by
    simp [la_Trama.valor,la_Trama.nada]
  change _ = _ * ((la_Trama.nada : la_Trama Unit).valor n (fun _ => a.val) * ((n:ℝ) * _))
  rw [u,Fintype.card_unit,pow_one,one_mul,← mul_assoc,one_div_mul_cancel hx,one_mul]
  rfl

end
end ReinasTercero
#print axioms ReinasTercero.la_trazaPares
