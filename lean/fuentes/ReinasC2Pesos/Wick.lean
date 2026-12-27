import ReinasC2Pesos.Fibras
import ReinasC2Pesos.Valor

/-! Artículo 6, paso de las parejas de Wick al catálogo. Las etiquetas
de puerto son distintas incluso para dos patas del mismo nudo. -/
namespace ReinasC2Pesos.Parejas
open Finset ReinasCoste ReinasCoste.Diagrama ReinasCorrespondencia
open ReinasC2Radios ReinasC2Conjunto.Puertos
open ReinasC2Pesos.Puertos ReinasC2Pesos.Ventanas
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200

variable {d : ℕ} (D : Diagrama) (e : Fin d ≃ ↥D.Puertos) (i : Fin d)

def forma (E : Diagrama) := {E with par := id, tipo := fun _ => .identidad}

def modelo (σ : Fin d → Fin d) : Diagrama :=
  {D with par := alCatalogo e σ, tipo := fun p => if p ∈ D.Puertos then .campo else .identidad}

def conexas := (Wick.pareos (univ : Finset (Fin d))).filter
  (Wick.cabeza (fun p q => (e p).val.vertice = (e q).val.vertice) i univ)

variable {σ : Fin d → Fin d}

theorem valida (hv : D.Valido) (hσ : σ ∈ Wick.pareos univ) :
    (modelo D e σ).Valido := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,_⟩ := hv
  have hh := envia e hσ
  refine ⟨h₁,h₂,h₃,h₄,h₅,?_,?_,?_⟩
  · intro p hp
    obtain ⟨hq,hpp,hn⟩ := hh.1 p hp
    have hx : p ∈ D.Puertos := hp
    exact ⟨hq,hpp,hn,by simp only [modelo, if_pos hq, if_pos hx]⟩
  · intro p hp
    exact ⟨hh.2 p hp,if_neg (show p ∉ D.Puertos from hp)⟩
  · intro p hp he
    have hx : p ∈ D.Puertos := hp
    simp only [modelo, if_pos hx] at he
    contradiction

theorem criterio (hσ : σ ∈ Wick.pareos univ) :
    σ ∈ conexas D e i ↔ (modelo D e σ).Conexo := by
  rw [conexas,mem_filter,and_iff_right hσ]
  exact ReinasC2Conjunto.Puertos.conexo (D:=modelo D e σ) e i
    (fun _ _ => Iff.rfl) hσ (ida e σ)

/-- Cada elección de compañeros se lee una sola vez. -/
def universo := (conexas D e i).biUnion (fun σ => catalogo (modelo D e σ))

theorem miembros (hv : D.Valido) (E : Diagrama) :
    E ∈ universo D e i ↔ E.Valido ∧ E.Conexo ∧ forma E = forma D := by
  constructor
  · intro h
    obtain ⟨σ,hσ,hE⟩ := mem_biUnion.mp h
    have ha := (mem_filter.mp hσ).1
    obtain ⟨he,hk⟩ := (mem_catalogo _ (valida D e hv ha) E).mp hE
    exact ⟨he,(Puertos.conexo _ _ hk).mpr ((criterio D e i ha).mp hσ),by
      have hform := congrArg forma hk
      exact hform⟩
  · rintro ⟨he,hc,hf⟩
    have eq : E = {D with par := E.par, tipo := E.tipo} :=
      congrArg (fun q : Diagrama => {q with par := E.par, tipo := E.tipo}) hf
    have hp : E.Puertos = D.Puertos := by
      have hend := congrArg Diagrama.Puertos hf
      exact hend
    have hτ : ReinasRecorte.Empareja D.Puertos E.par := by
      rw [← hp]
      refine ⟨?_,fun _ h => (v_fuera he h).1⟩
      intro p h
      obtain ⟨hq,hpp,hn,_⟩ := v_par he h
      exact ⟨hq,hpp,hn⟩
    have hs := recibe e hτ
    have hk : clave E = clave (modelo D e (aWick e E.par)) := by
      rw [modelo,inversa e hτ]
      have hk0 := congrArg clave eq
      exact hk0
    exact mem_biUnion.mpr ⟨_, (criterio D e i hs).mpr ((Puertos.conexo _ _ hk).mp hc),
      (mem_catalogo _ (valida D e hv hs) E).mpr ⟨he,hk⟩⟩

theorem agrupa (hv : D.Valido) {A : Type*} [AddCommMonoid A] (F : Diagrama → A) :
    (∑ E ∈ universo D e i, F E) =
      ∑ σ ∈ conexas D e i, ∑ E ∈ catalogo (modelo D e σ), F E := by
  unfold universo
  apply sum_biUnion
  intro σ hσ τ hτ hne
  refine disjoint_left.mpr ?_
  intro E ha hb
  have h := ((mem_catalogo _ (valida D e hv (mem_filter.mp hσ).1) E).mp ha).2
  have k := ((mem_catalogo _ (valida D e hv (mem_filter.mp hτ).1) E).mp hb).2
  have ht : alCatalogo e σ = alCatalogo e τ := congrArg Diagrama.par (h.symm.trans k)
  exact hne (by rw [← directa e σ, ht, directa])

/-- Suma física del artículo 6, con los dos factoriales y la marca. -/
theorem fisica (hv : D.Valido) (T : Tablero) :
    (∑ E ∈ universo D e i, valor T E) =
      ∑ σ ∈ conexas D e i, Valor.fisica T (modelo D e σ) := by
  rw [agrupa D e i hv]
  exact sum_congr rfl fun σ hσ => Valor.sumaValor T _ (valida D e hv (mem_filter.mp hσ).1)

/-- Con lectura por grados se conserva cada elección de la columna
hasta determinar los nudos libres y la marca de identidad. -/
theorem porGrado (hv : D.Valido) {s : ℕ} {K : ℝ} (M : Motor s K) (m : Bool)
    (hm : signo m D) (a g L : ℕ) (hl : a+3*g ≤ L) :
    (∑ E ∈ (todos M m L).filter (fun q => forma q = forma D), peso M E a g) =
      ∑ σ ∈ conexas D e i, ∑ S ∈ elecciones (modelo D e σ),
        peso M (elige (modelo D e σ) S) a g := by
  calc
    _ = ∑ E ∈ universo D e i, peso M E a g := by
      refine sum_subset ?_ ?_
      · intro E he
        obtain ⟨h,hf⟩ := mem_filter.mp he
        have hh := (mem_todos M _ _ E).mp h
        exact (miembros D e i hv E).mpr ⟨hh.1,hh.2.1,hf⟩
      · intro E he ho
        obtain ⟨h,hc,hf⟩ := (miembros D e i hv E).mp he
        have eql := congrArg (signo m) hf
        have hs : signo m E := Eq.mpr eql hm
        exact truncada M E h hc a g (lt_of_not_ge fun hh => ho (mem_filter.mpr
          ⟨(mem_todos M _ _ E).mpr ⟨h,hc,hs,by omega⟩,hf⟩))
    _ = _ := by
      rw [agrupa D e i hv]
      exact sum_congr rfl fun σ hσ => porEleccion _ (valida D e hv (mem_filter.mp hσ).1) (fun E => peso M E a g)

end
end ReinasC2Pesos.Parejas
