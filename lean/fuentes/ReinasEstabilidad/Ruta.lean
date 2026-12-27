import ReinasEstabilidad.RutaMeta

namespace ReinasEstabilidad
open ReinasExistencia ReinasGanancia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1400000
variable {n t u T : ℕ} {σ : OrdenFila n} {A : ℕ → Posicion n → Prop}

theorem tarjetaRuta (σ : OrdenFila n) (ht : t ≤ n) : (filasRuta σ t).card = t := by
  let f : Fin t → Fin n := fun i => σ (Fin.castLE ht i)
  have inj : Function.Injective f := by
    intro i j he
    have hv := congrArg Fin.val (σ.injective he)
    exact Fin.ext hv
  have eq : filasRuta σ t = univ.image f := by
    ext i
    rw [filasRuta,mem_filter,mem_image]
    constructor
    · rintro ⟨_,hi⟩
      refine ⟨⟨_,hi⟩,mem_univ _,?_⟩
      exact σ.apply_symm_apply i
    · rintro ⟨j,_,rfl⟩
      exact ⟨mem_univ _,by simp [f]⟩
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_fin]

theorem filasIncluidas (σ : OrdenFila n) (h : t ≤ u) : filasRuta σ t ⊆ filasRuta σ u :=
  fun _ hi => mem_filter.mpr ⟨mem_univ _,lt_of_lt_of_le (mem_filter.mp hi).2 h⟩

theorem restringeDos (σ : OrdenFila n) (h : t ≤ u) (z : Posicion n) :
    restringe σ t (restringe σ u z) = restringe σ t z := by
  funext i
  by_cases hi : i ∈ filasRuta σ t
  · simp only [restringe,if_pos hi,if_pos (filasIncluidas σ h hi)]
  · simp only [restringe,if_neg hi]

theorem leeLegal (σ : OrdenFila n) (t : ℕ) (x : OrdenFila n) (hx : Legal x) :
    ParcialLegal σ t (leeRuta σ t x) := by
  refine ⟨restringeDos σ le_rfl x,?_⟩
  intro i hi j hj hij
  simp only [leeRuta,restringe,if_pos hi,if_pos hj]
  exact ⟨x.injective.ne hij,hx i j hij⟩

theorem borraLegal {z : Posicion n} (hz : ParcialLegal σ (t+1) z) :
    ParcialLegal σ t (restringe σ t z) := by
  refine ⟨restringeDos σ le_rfl z,?_⟩
  intro i hi j hj hij
  simp only [restringe,if_pos hi,if_pos hj]
  have h := filasIncluidas σ (Nat.le_succ t)
  exact hz.2 i (h hi) j (h hj) hij

theorem nivelCero (h : Admite σ T A) : nivel σ A 0 = {id} := by
  ext z
  rw [nivel,mem_filter,mem_singleton]
  have e (v : Posicion n) : restringe σ 0 v = id := by
    funext i
    simp [restringe,filasRuta]
  constructor
  · exact fun hz => hz.2.1.1.symm.trans (e z)
  · rintro rfl
    exact ⟨mem_univ _,⟨e _,by simp [filasRuta]⟩,h.inicio⟩

theorem rutaViable (h : Admite σ T A) (p : ℝ) (P : ℕ → Posicion n → ℝ) :
    Viable σ T A p P := by
  constructor
  · intro t ht x hx
    exact mem_filter.mpr ⟨mem_univ _,leeLegal σ t x hx,h.cubre t ht x hx⟩
  · intro t ht z hz
    obtain ⟨_,hl,ha⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨mem_univ _,borraLegal hl,h.padre t ht z hl ha⟩
  · simp [nivelCero h,potencialRuta]

theorem leeEquiv {z : Posicion n} (hz : z ∈ nivel σ A t) (x : OrdenFila n) :
    leeRuta σ t x = z ↔ ∀ i ∈ filasRuta σ t, x i = z i := by
  have fijo : restringe σ t z = z := (mem_filter.mp hz).2.1.1
  constructor
  · intro he i hi
    simpa only [leeRuta,restringe,if_pos hi] using congrFun he i
  · intro he
    refine Eq.trans ?_ fijo
    funext i
    by_cases hi : i ∈ filasRuta σ t
    · simp only [leeRuta,restringe,if_pos hi,he i hi]
    · simp only [leeRuta,restringe,if_neg hi]

theorem masaRuta {z : Posicion n} (hz : z ∈ nivel σ A t) :
    masa (leeRuta σ t) z = terminan (filasRuta σ t) z := by
  have e : terminaciones (leeRuta σ t) z =
      (soluciones n).filter (fun x => ∀ i ∈ filasRuta σ t, x i = z i) := by
    ext x
    simp only [terminaciones,mem_filter,leeEquiv hz]
  rw [masa,e]
  rfl

theorem ruta : LeyRuta := by
  intro n σ T hT
  refine ⟨⟨trivial,fun _ _ _ _ => trivial,fun _ _ _ _ _ => trivial⟩,?_⟩
  intro A hA p P
  let h := rutaViable hA p P
  refine ⟨h,?_,?_,?_⟩
  · intro t ht
    exact (particion _ _ (h.cubre t ht)).trans (sum_congr rfl fun _ hz => masaRuta hz)
  · intro t ht z hz
    let hijos := (nivel σ A (t+1)).filter (fun v => restringe σ t v = z)
    have e (x : OrdenFila n) (hx : Legal x) : leeRuta σ (t+1) x ∈ hijos ↔ leeRuta σ t x = z := by
      unfold hijos
      rw [mem_filter,and_iff_right (h.cubre (t+1) ht x hx)]
      exact (congrArg (fun v => v = z) (restringeDos σ (Nat.le_succ t) x)).to_iff
    rw [← masaRuta hz,masa_hijos (leeRuta σ t) z (leeRuta σ (t+1)) hijos e]
    exact sum_congr rfl fun _ hv => masaRuta (mem_filter.mp hv).1
  · intro H δ hb z hz hg
    exact ⟨filasRuta σ T,z,tarjetaRuta σ hT,fun x _ => leeEquiv hz x,hb z hz hg⟩

theorem pesoOrdenPos (n : ℕ) : 0 < pesoOrden n :=
  inv_pos.mpr (by exact_mod_cast Fintype.card_pos)

def ordenUniforme (R : OrdenFila n → Recorrido n) (p : ℝ) (h : ∀ σ, (R σ).p = p) :
    Ordenes n where
  ι := OrdenFila n
  s := univ
  peso := fun _ => pesoOrden n
  ruta := R
  p := p
  noNeg := fun _ _ => (pesoOrdenPos n).le
  unidad := by
    rw [sum_const,nsmul_eq_mul,card_univ,pesoOrden]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_pos.ne')
  raiz := fun σ _ => h σ

theorem uniforme : LeyUniforme := by
  intro n R p h
  refine ⟨ordenUniforme R p h,rfl,?_,OrdenParticion (ordenUniforme R p h)⟩
  change (∑ σ, pesoOrden n * excepcion (R σ)) = _
  rw [← mul_sum,pesoOrden,div_eq_mul_inv,mul_comm]

end
end ReinasEstabilidad
