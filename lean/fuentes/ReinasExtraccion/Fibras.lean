import ReinasRecorte

namespace ReinasExtraccion
open Finset ReinasInserta ReinasRecorte
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Las dos listas vivas de la hoja tienen la misma longitud. Los átomos
de peso cero no necesitan clasificación. Pueden existir vacantes de columna,
que no dejan espacio para cubrir todas las filas. -/
structure PlanoTorres (s : ℕ) (U : Finset (Finset ℕ)) (L : Finset ℕ)
    (w : Finset ℕ → ℝ) where
  fila : Fin s → ℕ
  col : Fin s → ℕ
  V : Finset ℕ
  hf : Function.Injective fila
  hc : Function.Injective col
  hfc : ∀ i j, fila i ≠ col j
  hfv : ∀ i, fila i ∉ V
  hcv : ∀ j, col j ∉ V
  particion : ∀ k, k ∈ L ↔ (∃ i, k = fila i) ∨ (∃ j, k = col j) ∨ k ∈ V
  vacantes : ∀ v ∈ V, {v} ∈ fibrasFila U L
  noVacio : ∀ e ∈ fibrasFila U L, w e ≠ 0 → e.Nonempty
  enFila : ∀ e ∈ fibrasFila U L, w e ≠ 0 → ∀ i, fila i ∈ e → ∃ j, e = {fila i,col j}
  enV : ∀ e ∈ fibrasFila U L, w e ≠ 0 → ∀ v ∈ V, v ∈ e → e = {v}

variable {s : ℕ} {U : Finset (Finset ℕ)} {L : Finset ℕ} {w : Finset ℕ → ℝ}
  (H : PlanoTorres s U L w)

namespace PlanoTorres

def par (i j : Fin s) : Finset ℕ := {H.fila i,H.col j}

theorem enParFila (i a b : Fin s) : H.fila i ∈ H.par a b ↔ i = a := by
  simp [par,H.hfc,H.hf.eq_iff]

theorem enParCol (j a b : Fin s) : H.col j ∈ H.par a b ↔ j = b := by
  simp [par, Ne.symm (H.hfc a j), H.hc.eq_iff]

theorem fueraPar (v : ℕ) (hv : v ∈ H.V) (a b : Fin s) : v ∉ H.par a b := by
  have ha : v ≠ H.fila a := fun h => H.hfv a (h ▸ hv)
  have hb : v ≠ H.col b := fun h => H.hcv b (h ▸ hv)
  simp [par,ha,hb]

def cub (σ : Equiv.Perm (Fin s)) : Finset (Finset ℕ) :=
  H.V.image (fun v => {v}) ∪ univ.image (fun i => H.par i (σ i))

theorem enCub (σ : Equiv.Perm (Fin s)) (e : Finset ℕ) :
    e ∈ H.cub σ ↔ (∃ v ∈ H.V, {v} = e) ∨ ∃ i, H.par i (σ i) = e := by
  simp [cub]

theorem filaCub (σ : Equiv.Perm (Fin s)) (i : Fin s) (e : Finset ℕ) :
    e ∈ H.cub σ ∧ H.fila i ∈ e ↔ e = H.par i (σ i) := by
  rw [H.enCub]
  constructor
  · rintro ⟨(⟨v,hv,rfl⟩|⟨a,rfl⟩),he⟩
    · exact (H.hfv i ((mem_singleton.mp he).symm ▸ hv)).elim
    · rw [(H.enParFila _ _ _).mp he]
  · rintro rfl
    exact ⟨Or.inr ⟨i,rfl⟩,(H.enParFila _ _ _).mpr rfl⟩

theorem colCub (σ : Equiv.Perm (Fin s)) (j : Fin s) (e : Finset ℕ) :
    e ∈ H.cub σ ∧ H.col j ∈ e ↔ e = H.par (σ.symm j) j := by
  rw [H.enCub]
  constructor
  · rintro ⟨(⟨v,hv,rfl⟩|⟨a,rfl⟩),he⟩
    · exact (H.hcv j ((mem_singleton.mp he).symm ▸ hv)).elim
    · rw [(H.enParCol _ _ _).mp he,Equiv.symm_apply_apply]
  · rintro rfl
    exact ⟨Or.inr ⟨σ.symm j,by rw [Equiv.apply_symm_apply]⟩,(H.enParCol _ _ _).mpr rfl⟩

theorem vacCub (σ : Equiv.Perm (Fin s)) (v : ℕ) (hv : v ∈ H.V) (e : Finset ℕ) :
    e ∈ H.cub σ ∧ v ∈ e ↔ e = {v} := by
  rw [H.enCub]
  constructor
  · rintro ⟨(⟨a,_,rfl⟩|⟨i,rfl⟩),he⟩
    · rw [mem_singleton.mp he]
    · exact (H.fueraPar v hv _ _ he).elim
  · rintro rfl
    exact ⟨Or.inl ⟨v,hv,rfl⟩,mem_singleton_self _⟩

theorem inyectivaCub : Function.Injective H.cub := by
  intro σ τ he
  apply Equiv.ext
  intro i
  have h := (H.filaCub σ i _).mpr rfl
  rw [he] at h
  have heq := (H.filaCub τ i _).mp h
  apply (H.enParCol (σ i) i (τ i)).mp
  rw [← heq]
  exact (H.enParCol _ _ _).mpr rfl

def admite (σ : Equiv.Perm (Fin s)) : Prop :=
  ∀ i, H.par i (σ i) ∈ fibrasFila U L

theorem valida {σ : Equiv.Perm (Fin s)} (ha : H.admite σ) :
    H.cub σ ∈ familiaFila U L := by
  apply enFamilia.mpr
  constructor
  · intro e he
    rcases (H.enCub _ _).mp he with ⟨v,hv,rfl⟩|⟨i,rfl⟩
    · exact H.vacantes v hv
    · exact ha i
  · intro k hk
    rcases (H.particion k).mp hk with ⟨i,rfl⟩|⟨j,rfl⟩|hv
    · exact ⟨_,(H.filaCub σ i _).mpr rfl,fun e he => (H.filaCub σ i e).mp he⟩
    · exact ⟨_,(H.colCub σ j _).mpr rfl,fun e he => (H.colCub σ j e).mp he⟩
    · exact ⟨_,(H.vacCub σ k hv _).mpr rfl,fun e he => (H.vacCub σ k hv e).mp he⟩

theorem recupera {X : Finset (Finset ℕ)} (hx : X ∈ familiaFila U L)
    (hp : ∏ e ∈ X, w e ≠ 0) :
    ∃ σ, H.admite σ ∧ H.cub σ = X := by
  obtain ⟨hs,hu⟩ := enFamilia.mp hx
  have hw (e) (he : e ∈ X) : w e ≠ 0 := fun h => hp (prod_eq_zero he h)
  have hf (i : Fin s) : ∃ j : Fin s, H.par i j ∈ X := by
    have hi := (H.particion _).mpr (Or.inl ⟨i,rfl⟩)
    obtain ⟨e,⟨he,hi'⟩,_⟩ := hu _ hi
    obtain ⟨j,hj⟩ := H.enFila e (hs he) (hw e he) i hi'
    exact ⟨j,by rw [par,← hj]; exact he⟩
  choose f hf using hf
  have hin : Function.Injective f := by
    intro i j hij
    have hc := (H.particion _).mpr (Or.inr (Or.inl ⟨f i,rfl⟩))
    have he : H.par i (f i) = H.par j (f j) :=
      (hu _ hc).unique ⟨hf i,(H.enParCol _ _ _).mpr rfl⟩
        ⟨hf j,(H.enParCol _ _ _).mpr hij⟩
    apply (H.enParFila i j (f j)).mp
    rw [← he]
    exact (H.enParFila _ _ _).mpr rfl
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hin)
  have ha : H.admite σ := fun i => hs (hf i)
  have hsub : H.cub σ ⊆ X := by
    intro e he
    rcases (H.enCub _ _).mp he with ⟨v,hv,rfl⟩|⟨i,rfl⟩
    · have hi := (H.particion v).mpr (Or.inr (Or.inr hv))
      obtain ⟨a,⟨ha',hv'⟩,_⟩ := hu _ hi
      exact H.enV a (hs ha') (hw a ha') v hv hv' ▸ ha'
    · exact hf i
  refine ⟨σ,ha,Subset.antisymm hsub ?_⟩
  intro e he
  obtain ⟨k,hk⟩ := H.noVacio e (hs he) (hw e he)
  have hl := (mem_filter.mp (hs he)).2 hk
  obtain ⟨a,⟨ha',hk'⟩,_⟩ := (enFamilia.mp (H.valida ha)).2 _ hl
  have heq : a = e := (hu _ hl).unique ⟨hsub ha',hk'⟩ ⟨he,hk⟩
  exact heq ▸ ha'

/-- Los ceros del menor incluyen las torres que no son átomos de la máscara. -/
def entrada (i j : Fin s) : ℝ :=
  if H.par i j ∈ fibrasFila U L then w (H.par i j) else 0

theorem pesoCub {σ : Equiv.Perm (Fin s)} (ha : H.admite σ) :
    (∏ e ∈ H.cub σ, w e) =
      (∏ v ∈ H.V, w {v}) * ∏ i : Fin s, H.entrada i (σ i) := by
  unfold cub
  rw [prod_union]
  · congr 1
    · rw [prod_image]
      intro v _ v' _ he
      simpa using he
    · rw [prod_image]
      · apply prod_congr rfl
        intro i _
        exact (if_pos (ha i)).symm
      · intro i _ j _ he
        change H.par i (σ i) = H.par j (σ j) at he
        apply (H.enParFila i j (σ j)).mp
        rw [← he]
        exact (H.enParFila _ _ _).mpr rfl
  · rw [Finset.disjoint_left]
    intro e he he'
    obtain ⟨v,hv,rfl⟩ := mem_image.mp he
    obtain ⟨i,_,hi⟩ := mem_image.mp he'
    exact H.fueraPar v hv i (σ i) (hi.symm ▸ mem_singleton_self v)

def asigna : Finset (Finset ℕ) → Equiv.Perm (Fin s) := Function.invFun H.cub

theorem pesoFibra (σ : Equiv.Perm (Fin s)) :
    (∑ X ∈ familiaFila U L, if H.asigna X = σ then ∏ e ∈ X, w e else 0) =
      (∏ v ∈ H.V, w {v}) * ∏ i : Fin s, H.entrada i (σ i) := by
  have hl : Function.LeftInverse H.asigna H.cub :=
    Function.leftInverse_invFun H.inyectivaCub
  have hh (X : Finset (Finset ℕ)) (hx : X ∈ familiaFila U L)
      (hp : ∏ e ∈ X, w e ≠ 0) (he : H.asigna X = σ) :
      H.admite σ ∧ X = H.cub σ := by
    obtain ⟨τ,hτ,rfl⟩ := H.recupera hx hp
    rw [hl τ] at he
    exact he ▸ ⟨hτ,rfl⟩
  by_cases ha : H.admite σ
  · rw [sum_eq_single_of_mem (H.cub σ) (H.valida ha),if_pos (hl σ),H.pesoCub ha]
    intro X hx hn
    split
    · rename_i h
      exact Classical.byContradiction (fun hp => hn (hh X hx hp h).2)
    · rfl
  · have hf : ∃ i, H.par i (σ i) ∉ fibrasFila U L := not_forall.mp ha
    obtain ⟨i,hi⟩ := hf
    have hz : H.entrada i (σ i) = 0 := if_neg hi
    rw [prod_eq_zero (mem_univ i) hz,mul_zero]
    apply sum_eq_zero
    intro X hx
    split
    · rename_i h
      exact Classical.byContradiction (fun hp => ha (hh X hx hp h).1)
    · rfl

/-- El cambio diagonal cuesta una sola constante. Se permite D i j = 0
y se conserva toda cubierta de peso cero en la suma por fibras. -/
theorem enlaza (D : Fin s → Fin s → ℝ) (a b : Fin s → ℝ) (q : ℝ)
    (hd : ∀ i j, H.entrada i j = a i * b j * D i j)
    (hq : (∏ v ∈ H.V, w {v}) * ((∏ i, a i) * ∏ j, b j) = Real.exp q) :
    FibrasHoja U w L D q := by
  refine ⟨H.asigna,fun σ => ?_⟩
  rw [H.pesoFibra]
  simp_rw [hd]
  rw [prod_mul_distrib,prod_mul_distrib,Equiv.prod_comp σ b,← mul_assoc,hq]

end PlanoTorres

/-- Clasificación transferida desde el mismo bosque. Las líneas supervivientes
pueden estar renumeradas, pero sus átomos conservan las etiquetas originales. -/
theorem atomosAlcanzados {n : ℕ} {D : Finset ℕ} {Y T : Finset (Fin n)}
    (ht : Tipos Y U w L) (ha : Alcance U w L Y D T)
    (hs : SoloTorres U w D) (e : Finset ℕ) (he : e ∈ fibrasFila U D)
    (hw : w e ≠ 0) :
    (∃ a, n ≤ a ∧ e = {a}) ∨ ∃ i j : Fin n, e = {i.val,n+j.val} := by
  have hx := mem_filter.mp he
  have hL : e ∈ fibrasFila U L :=
    mem_filter.mpr ⟨hx.1,hx.2.trans (conservaFilas ht ha).1⟩
  obtain ⟨hh,hu⟩ := ht.2 e hL
  have hp := lt_of_le_of_ne hh (Ne.symm hw)
  rcases hu hp with h|h|⟨i,_,j,rfl⟩
  · exact Or.inl h
  · exact Or.inr h
  · have hc := hs _ he hp
    rw [ReinasMascara.cardCuatro i j] at hc
    omega

/-- Para obtener el plano sólo faltan la identificación de los dos ejes de
igual longitud y la presencia de las vacantes oblicuas en la máscara. -/
def planoAlcanzado {n : ℕ} {D : Finset ℕ} {Y T : Finset (Fin n)}
    (ht : Tipos Y U w L) (ha : Alcance U w L Y D T)
    (hs : SoloTorres U w D) (r c : Fin s → Fin n)
    (hr : Function.Injective r) (hc : Function.Injective c)
    (hrD : ∀ k, k < n → (k ∈ D ↔ ∃ i, k = (r i).val))
    (hcD : ∀ k, n ≤ k → k < 2*n → (k ∈ D ↔ ∃ j, k = n+(c j).val))
    (hv : ∀ v ∈ D, 2*n ≤ v → {v} ∈ fibrasFila U D) :
    PlanoTorres s U D w where
  fila := fun i => (r i).val
  col := fun j => n+(c j).val
  V := D.filter (fun v => 2*n ≤ v)
  hf := fun _ _ h => hr (Fin.ext h)
  hc := fun _ _ h => hc (Fin.ext (Nat.add_left_cancel h))
  hfc := by intro i j; omega
  hfv := by intro i h; have := (mem_filter.mp h).2; omega
  hcv := by intro j h; have := (mem_filter.mp h).2; omega
  particion := by
    intro k
    constructor
    · intro hk
      by_cases h₁ : k < n
      · exact Or.inl ((hrD k h₁).mp hk)
      by_cases h₂ : k < 2*n
      · exact Or.inr (Or.inl ((hcD k (by omega) h₂).mp hk))
      exact Or.inr (Or.inr (mem_filter.mpr ⟨hk,by omega⟩))
    · rintro (⟨i,rfl⟩|⟨j,rfl⟩|h)
      · exact (hrD _ (r i).isLt).mpr ⟨i,rfl⟩
      · exact (hcD (n+(c j).val) (by omega) (by omega)).mpr ⟨j,rfl⟩
      · exact (mem_filter.mp h).1
  vacantes := fun v h => hv v (mem_filter.mp h).1 (mem_filter.mp h).2
  noVacio := by
    intro e he hw
    rcases atomosAlcanzados ht ha hs e he hw with ⟨a,_,rfl⟩|⟨i,j,rfl⟩
    · exact ⟨a,mem_singleton_self a⟩
    · exact ⟨_,mem_insert_self _ _⟩
  enFila := by
    intro e he hw i hi
    rcases atomosAlcanzados ht ha hs e he hw with ⟨a,h,rfl⟩|⟨k,l,rfl⟩
    · rw [mem_singleton] at hi; omega
    · have hj : n+l.val ∈ D :=
        (mem_filter.mp he).2 (mem_insert_of_mem (mem_singleton_self _))
      obtain ⟨j,hj'⟩ := (hcD (n+l.val) (by omega) (by omega)).mp hj
      simp only [mem_insert,mem_singleton] at hi
      have hf : (r i).val = k.val := by omega
      exact ⟨j,by rw [hf,hj']⟩
  enV := by
    intro e he hw v hv' he'
    have hv'' := (mem_filter.mp hv').2
    rcases atomosAlcanzados ht ha hs e he hw with ⟨a,h,rfl⟩|⟨i,j,rfl⟩
    · rw [mem_singleton.mp he']
    · simp only [mem_insert,mem_singleton] at he'; omega

end
end ReinasExtraccion
