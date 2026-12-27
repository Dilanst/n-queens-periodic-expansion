import ReinasC2Pesos.Puertos

/-! Artículo 6. En cada fibra, la suma de los valores reales del
catálogo recupera la contracción física antes de extraer grados. -/
namespace ReinasC2Pesos.Valor
open Finset ReinasCoste ReinasC2Pesos.Puertos
open scoped Classical
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 2600

variable (T : Tablero) (D : Diagrama)
variable (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)

/-- El valor del catálogo con una sola elección de tipo consultada. -/
def columna (p : Puerto) (t : Tipo) :=
  ({D with tipo := fun _ => t} : Diagrama).entrada T pos lam mu p

/-- En el caso mixto el sitio, incluida la marca, va siempre primero. -/
def pareja (p : Puerto) : ℝ :=
  let l := D.lineaP T pos lam mu p
  let l' := D.lineaP T pos lam mu (D.par p)
  match p.esNudo, (D.par p).esNudo with
  | false, false => -delta l l' + T.d l l'
  | false, true => delta l l' - T.d l l'
  | true, false => delta l l' - T.d l' l
  | true, true => T.d l l'

theorem lineaTipo (t : Puerto → Tipo) (p : Puerto) :
    ({D with tipo := t} : Diagrama).lineaP T pos lam mu p = D.lineaP T pos lam mu p := by
  cases p <;> rfl

theorem familia (p : Puerto) :
    (D.lineaP T pos lam mu p).1 = D.famP p := by
  cases p with
  | marca => rfl
  | sitio i F => rw [Diagrama.lineaP]; split <;> rfl
  | nudo i u => rw [Diagrama.lineaP]; split <;> rfl

theorem entrTipo (t : Puerto → Tipo) (p : Puerto) :
    ({D with tipo := t} : Diagrama).entrada T pos lam mu p =
      columna T D pos lam mu p (t p) := by
  simp only [columna,Diagrama.entrada,lineaTipo]

theorem anulada (p : Puerto) (h : ¬ legal D p) :
    columna T D pos lam mu p .identidad = 0 := by
  by_cases hh : p.esNudo = true ∧ (D.par p).esNudo = true
  · simp [columna,Diagrama.entrada,hh.1,hh.2]
  have hne : D.lineaP T pos lam mu p ≠ D.lineaP T pos lam mu (D.par p) := by
    intro he
    apply h
    exact ⟨by rw [← familia T D pos lam mu,← familia T D pos lam mu,he],hh⟩
  have hz : delta (D.lineaP T pos lam mu p) (D.lineaP T pos lam mu (D.par p)) = 0 :=
    if_neg hne
  cases hp : p.esNudo <;> cases hq : (D.par p).esNudo <;>
    simp [columna,Diagrama.entrada,lineaTipo,hp,hq,hz]

theorem signos (p : Puerto) :
    columna T D pos lam mu p .campo + columna T D pos lam mu p .identidad =
      pareja T D pos lam mu p := by
  cases hp : p.esNudo <;> cases hq : (D.par p).esNudo <;>
    simp [columna,Diagrama.entrada,pareja,lineaTipo,hp,hq] <;> ring

theorem producto (hv : D.Valido) :
    (∑ E ∈ catalogo D, ∏ p ∈ D.primeros, columna T D pos lam mu p (E.tipo p)) =
      ∏ p ∈ D.primeros, pareja T D pos lam mu p := by
  refine Eq.trans ?_ ((sumaTipos D hv (columna T D pos lam mu)
    (fun p _ => anulada T D pos lam mu p)).trans ?_)
  · apply sum_congr rfl
    intro E hE
    have h := congrArg Diagrama.primeros ((mem_catalogo D hv E).mp hE).2
    change E.primeros = D.primeros at h
    rw [h]
  exact prod_congr rfl fun p _ => signos T D pos lam mu p

/-- Misma suma sobre posiciones y líneas, con las dos columnas reunidas. -/
def fisica : ℝ :=
  (1 / ((D.q.factorial : ℝ) * D.m.factorial)) *
    ∑ pos : Fin D.q → Fin T.n × Fin T.n,
      ∑ lam ∈ Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ)),
        ∑ mu ∈ D.lineasMarca T,
          (∏ i, T.x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca T *
            ∏ p ∈ D.primeros, pareja T D pos lam mu p

theorem pesoFijo (E : Diagrama) (he : clave E = clave D) :
    valor T E =
      (1 / ((D.q.factorial : ℝ) * D.m.factorial)) *
        ∑ pos : Fin D.q → Fin T.n × Fin T.n,
          ∑ lam ∈ Fintype.piFinset (fun κ : Fin D.m => T.lineas (D.fam κ)),
            ∑ mu ∈ D.lineasMarca T,
              (∏ i, T.x (pos i).1 (pos i).2) * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
                D.pesoMarca T * ∏ p ∈ D.primeros, columna T D pos lam mu p (E.tipo p) := by
  refine (congrArg (valor T) (mismaBase D E he)).trans ?_
  simp only [valor,entrTipo]
  <;> rfl

theorem sumaValor (hv : D.Valido) :
    (∑ E ∈ catalogo D, valor T E) = fisica T D := by
  refine (Finset.sum_congr rfl (fun E hE => pesoFijo T D E ((mem_catalogo D hv E).mp hE).2)).trans ?_
  unfold fisica
  rw [← Finset.mul_sum,Finset.sum_comm]
  apply congrArg
  apply sum_congr rfl
  intro e _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro l _
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← Finset.mul_sum, producto T D e l u hv]

end
end ReinasC2Pesos.Valor
