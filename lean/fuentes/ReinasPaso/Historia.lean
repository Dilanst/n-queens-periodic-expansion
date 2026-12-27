import ReinasPaso.HistoriaMeta
namespace ReinasPaso
open ReinasLimites ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

variable {n t T : ℕ} {σ : OrdenFila n} {F : Freno n} {a : Historia n}

theorem memTramo :
    a ∈ tramoReal σ F t ↔ a.1 ≤ t ∧ ParcialLegal σ a.1 a.2 ∧
      sinSalida σ F a.1 a.2 ∧ (a.1 = t ∨ F a.1 a.2) := by
  simp [tramoReal,Nat.lt_succ_iff]

theorem sinPrevio (x : OrdenFila n) :
    sinSalida σ F (instante σ F T x) (leeRuta σ (instante σ F T x) x) := by
  intro j hj hs
  unfold leeRuta at hs
  rw [restringeDos σ hj.le] at hs
  exact Nat.find_min (show ∃ t, saleEn σ F T x t from ⟨T,Or.inl rfl⟩) hj (Or.inr hs)

theorem memPleno {z : Posicion n} : z ∈ nivel σ (fun _ _ => True) t ↔ ParcialLegal σ t z := by
  simp [nivel]

theorem coincide (ha : a ∈ tramoReal σ F T) (x : OrdenFila n) :
    etiqueta σ F T x = a ↔ ∀ i ∈ filasRuta σ a.1, x i = a.2 i := by
  obtain ⟨ht,hl,hs,hf⟩ := memTramo.mp ha
  have hv : a.2 ∈ nivel σ (fun _ _ => True) a.1 :=
    memPleno.mpr hl
  rw [←leeEquiv hv x]
  constructor
  · intro h
    subst a
    rfl
  · intro he
    have hx : saleEn σ F T x a.1 := by unfold saleEn; rw [he]; exact hf
    have hu : instante σ F T x ≤ a.1 := Nat.find_min' (show ∃ t, saleEn σ F T x t from ⟨T,Or.inl rfl⟩) hx
    have hh : instante σ F T x = a.1 := by
      apply le_antisymm hu
      by_contra! hj
      have hw : saleEn σ F T x (instante σ F T x) := Nat.find_spec (show ∃ t, saleEn σ F T x t from ⟨T,Or.inl rfl⟩)
      rcases hw with hw|hw
      · exact (hj.trans_le ht).ne hw
      · apply hs _ hj
        rw [←he,leeRuta,restringeDos σ hu]
        exact hw
    rw [etiqueta,hh,he]

theorem bajaHistoria (hy : a ∈ tramoReal σ F (t+1)) :
    prevReal σ t a ∈ tramoReal σ F t := by
  obtain ⟨hk,hl,hs,hd⟩ := memTramo.mp hy
  by_cases h : a.1 ≤ t
  · rw [prevReal,if_pos h]
    exact memTramo.mpr ⟨h,hl,hs,Or.inr (hd.resolve_left (by omega))⟩
  · rw [prevReal,if_neg h]
    have he : a.1 = t+1 := by omega
    rw [he] at hl hs
    apply memTramo.mpr
    refine ⟨le_rfl,borraLegal hl,?_,Or.inl rfl⟩
    intro j hj
    change ¬F j (restringe σ j (restringe σ t a.2))
    rw [restringeDos σ hj.le]
    exact hs j (Nat.lt_succ_of_lt hj)

theorem salida : LeySalida := by
  intro n σ F T
  refine ⟨?_,fun _ ha => coincide ha,fun _ _ hy => bajaHistoria hy,?_⟩
  · intro x hx
    refine memTramo.mpr ⟨?_,leeLegal σ _ x hx,sinPrevio x,?_⟩
    · change instante σ F T x ≤ T
      exact Nat.find_min' (show ∃ t, saleEn σ F T x t from ⟨T,Or.inl rfl⟩) (Or.inl rfl)
    · change saleEn σ F T x (instante σ F T x)
      exact Nat.find_spec (show ∃ t, saleEn σ F T x t from ⟨T,Or.inl rfl⟩)
  · ext ⟨j,z⟩
    rw [memTramo,mem_singleton]
    simp only [Nat.le_zero,Prod.mk.injEq]
    have he : nivel σ (fun _ _ => True) 0 = {id} := nivelCero (ruta σ 0 (Nat.zero_le n)).1
    have hz : ParcialLegal σ 0 z ↔ z = id := by
      simpa [nivel] using (show z ∈ nivel σ (fun _ _ => True) 0 ↔ z ∈ ({id}:Finset (Posicion n)) by rw [he])
    by_cases hj : j=0
    · simp [hj,hz,sinSalida]
    · simp [hj]

theorem fijo (ha : a ∈ tramoReal σ F t) (hs : F a.1 a.2) :
    hijosReales σ F t a = {a} := by
  obtain ⟨hk,hl,hb,_⟩ := memTramo.mp ha
  ext y
  rw [hijosReales,mem_filter,mem_singleton]
  constructor
  · rintro ⟨hy,he⟩
    by_cases h : y.1 ≤ t
    · simpa only [prevReal,if_pos h] using he
    rw [prevReal,if_neg h] at he
    subst a
    exact False.elim ((memTramo.mp hy).2.2.1 t (lt_of_not_ge h) hs)
  · rintro rfl
    exact ⟨memTramo.mpr ⟨Nat.le_succ_of_le hk,hl,hb,Or.inr hs⟩,if_pos hk⟩

theorem activo (ha : a ∈ tramoReal σ F t) (hs : ¬F a.1 a.2) :
    a.1 = t ∧ hijosReales σ F t a =
      (sigueHijos σ t a.2).image (fun z => (t+1,z)) := by
  obtain ⟨_,_,hb,hd⟩ := memTramo.mp ha
  have ht := hd.resolve_right hs
  refine ⟨ht,?_⟩
  ext y
  rw [hijosReales,mem_filter,mem_image]
  constructor
  · rintro ⟨hy,he⟩
    obtain ⟨hk,hl,_,hf⟩ := memTramo.mp hy
    have h : ¬y.1 ≤ t := by
      intro hy'
      rw [prevReal,if_pos hy'] at he
      subst a
      exact hs (hf.resolve_left (by omega))
    have hj : y.1 = t+1 := by omega
    rw [prevReal,if_neg h] at he
    rw [hj] at hl
    exact ⟨y.2,mem_filter.mpr ⟨memPleno.mpr hl,congrArg Prod.snd he⟩,
      Prod.ext hj.symm rfl⟩
  · rintro ⟨z,hz,rfl⟩
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    have hh : sinSalida σ F (t+1) z := by
      intro j hj
      by_cases h : j=t
      · subst j
        rw [he]
        rwa [←ht] 
      · have hu : j<t := by omega
        have hn := hb j (by omega)
        rw [←he,restringeDos σ hu.le] at hn
        exact hn
    refine ⟨memTramo.mpr ⟨le_rfl,memPleno.mp hz,hh,Or.inl rfl⟩,?_⟩
    rw [prevReal,if_neg (by simp)]
    exact Prod.ext ht.symm he

theorem bifurca : LeyBifurca := fun _ _ _ _ ha => ⟨fijo ha,activo ha⟩

end
end ReinasPaso
