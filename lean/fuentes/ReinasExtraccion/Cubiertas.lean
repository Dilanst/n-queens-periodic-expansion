import ReinasExtraccion.Coeficientes
namespace ReinasExtraccion
open ReinasRecorte ReinasInserta ReinasOperador
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000


abbrev Atomos := Finset (Finset ℕ)
variable {U Y X : Atomos} {L : Finset ℕ}

def cabe (U : Atomos) (L : Finset ℕ) (Y : Atomos) :=
  ∃ X ∈ familiaFila U L, Y ⊆ X

def libre (L : Finset ℕ) (Y : Atomos) := L \ Y.biUnion id

theorem libreIff (L : Finset ℕ) (Y : Atomos) (j : ℕ) :
    j ∈ libre L Y ↔ j ∈ L ∧ ∀ e ∈ Y, j ∉ e := by
  simp [libre]

theorem restringe (hx : X ∈ familiaFila U L) (hy : Y ⊆ X) :
    X \ Y ∈ familiaFila U (libre L Y) := by
  obtain ⟨hX,hj⟩ := enFamilia.mp hx
  apply enFamilia.mpr
  constructor
  · intro e he
    obtain ⟨heX,heY⟩ := mem_sdiff.mp he
    obtain ⟨hu,hL⟩ := mem_filter.mp (hX heX)
    refine mem_filter.mpr ⟨hu,fun j hj' => (libreIff L Y j).mpr ⟨hL hj',?_⟩⟩
    intro a ha hja
    have eq := (hj j (hL hj')).unique ⟨heX,hj'⟩ ⟨hy ha,hja⟩
    exact heY (eq.symm ▸ ha)
  intro j h
  obtain ⟨hl,hj'⟩ := (libreIff L Y j).mp h
  obtain ⟨e,⟨he,hje⟩,hu⟩ := hj j hl
  exact ⟨e,⟨mem_sdiff.mpr ⟨he,fun hy' => hj' e hy' hje⟩,hje⟩,
    fun a ha => hu a ⟨(mem_sdiff.mp ha.1).1,ha.2⟩⟩

theorem restaura (hy : cabe U L Y) (hx : X ∈ familiaFila U (libre L Y)) :
    X ∪ Y ∈ familiaFila U L := by
  obtain ⟨W,hw,hy⟩ := hy
  obtain ⟨hW,hj⟩ := enFamilia.mp hw
  obtain ⟨hX,hx⟩ := enFamilia.mp hx
  have hil {a} (ha : a ∈ X) {j} (hja : j ∈ a) := (mem_filter.mp (hX ha)).2 hja
  apply enFamilia.mpr
  constructor
  · intro e he
    rcases mem_union.mp he with h|h
    · exact mem_filter.mpr ⟨(mem_filter.mp (hX h)).1,
        fun _ h' => (mem_sdiff.mp (hil h h')).1⟩
    · exact hW (hy h)
  intro j hl
  by_cases h : ∃ e ∈ Y, j ∈ e
  · obtain ⟨e,he,hje⟩ := h
    refine ⟨e,⟨mem_union_right _ he,hje⟩,?_⟩
    rintro a ⟨ha,hja⟩
    rcases mem_union.mp ha with h|h
    · exact (((libreIff L Y j).mp (hil h hja)).2 e he hje).elim
    · exact (hj j hl).unique ⟨hy h,hja⟩ ⟨hy he,hje⟩
  have he := (libreIff L Y j).mpr ⟨hl,fun e he hje => h ⟨e,he,hje⟩⟩
  obtain ⟨e,⟨ha,hja⟩,hu⟩ := hx j he
  refine ⟨e,⟨mem_union_left _ ha,hja⟩,?_⟩
  rintro a ⟨ha',hja'⟩
  rcases mem_union.mp ha' with h'|h'
  · exact hu a ⟨h',hja'⟩
  · exact (h ⟨a,h',hja'⟩).elim

def ultimas (U : Atomos) (L : Finset ℕ) (v : Finset ℕ → ℂ) (Y : Atomos) :=
  ∑ X ∈ familiaFila U L, if Y ⊆ X then ∏ e ∈ X \ Y, v e else 0

theorem trasBorrado (hv : ∀ e ∈ U, e.Nonempty) (v : Finset ℕ → ℂ) (Y : Atomos) :
    ultimas U L v Y = if cabe U L Y then Zfila U (libre L Y) v else 0 := by
  unfold ultimas
  split
  next hy =>
    rw [← Finset.sum_filter, Zfila]
    have hi (T) (ht : T ∈ familiaFila U (libre L Y)) (e) (he : e ∈ T) : e ∉ Y := by
      obtain ⟨hu,hl⟩ := mem_filter.mp ((enFamilia.mp ht).1 he)
      obtain ⟨j,hj⟩ := hv e hu
      exact fun hey => ((libreIff L Y j).mp (hl hj)).2 e hey hj
    refine sum_bij' (fun X _ => X \ Y) (fun T _ => T ∪ Y) ?_ ?_ ?_ ?_ ?_
    · exact fun X hx => restringe (mem_filter.mp hx).1 (mem_filter.mp hx).2
    · exact fun T ht => mem_filter.mpr ⟨restaura hy ht,subset_union_right⟩
    · intro X hx
      exact sdiff_union_of_subset (mem_filter.mp hx).2
    · intro T ht
      ext e
      simp only [mem_sdiff,mem_union]
      exact ⟨fun h => h.1.resolve_right h.2,fun h => ⟨Or.inl h,hi T ht e h⟩⟩
    · exact fun _ _ => rfl
  next hn =>
    exact sum_eq_zero fun X hx => if_neg (fun hs => hn ⟨X,hx,hs⟩)

def cambio (w : Finset ℕ → ℂ → ℂ) (Y : Atomos) (z : ℂ) :=
  ∏ e ∈ Y, (w e z - w e 0)

theorem particionAbierta (U : Atomos) (L : Finset ℕ) (w : Finset ℕ → ℂ → ℂ) (z : ℂ) :
    particionMascara U w L z =
      ∑ Y ∈ U.powerset, cambio w Y z * ultimas U L (fun e => w e 0) Y := by
  unfold ultimas
  simp_rw [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun X hx => ?_
  have hu : X ⊆ U := fun _ he => (mem_filter.mp ((enFamilia.mp hx).1 he)).1
  have ht : U.powerset.filter (· ⊆ X) = X.powerset := by
    ext Y
    simp only [mem_filter,mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨h.trans hu,h⟩⟩
  simp_rw [mul_ite,mul_zero]
  rw [← Finset.sum_filter,ht]
  exact (show (∏ e ∈ X, w e z) = ∏ e ∈ X, ((w e z - w e 0) + w e 0) by simp).trans
    (prod_add (fun e => w e z - w e 0) (fun e => w e 0) X)


end
end ReinasExtraccion
