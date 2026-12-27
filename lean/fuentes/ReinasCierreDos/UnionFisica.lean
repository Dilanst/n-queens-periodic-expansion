import ReinasUnion.Actividad

/-! El menor complementario se evalúa una sola vez sobre la unión.
La familia que da un término no nulo es única incluso cuando el soporte
tiene más de dos componentes oblicuas. -/
namespace ReinasCierreDos.UnionFisica
open Finset ReinasEmpareja ReinasExtraccion ReinasNexos ReinasRecorte ReinasInserta
open ReinasEmpareja.Local (Sitio)
open ReinasNexos.Factores (unionDe)
open ReinasUnion.Actividad (choque)
open ReinasUnion.Arbol (zeta monomio)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 2700

variable {s : ℕ} {A U V Y : Finset (Sitio s)} {H J : Finset (Finset (Sitio s))}
  {D : Sitio s → Sitio s → Prop} (M : Fin s → Fin s → ℝ)

def grupos (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s)) :=
  (Bosque.piezas D A).powerset.filter (Oblicuas.vale (choque D))

theorem abre (H : Finset (Finset (Sitio s))) : unionDe H = H.biUnion id := by
  ext i
  simp only [unionDe,mem_biUnion]

theorem pieza (hh : H ∈ grupos D A) (hu : U ∈ H) :
    U ⊆ A ∧ U.Nonempty ∧ Bosque.conexa D U := by
  obtain ⟨ha,hc,he⟩ := mem_filter.mp (mem_powerset.mp (mem_filter.mp hh).1 hu)
  exact ⟨mem_powerset.mp ha,card_pos.mp (by omega),he⟩

theorem cubre (hh : H ∈ grupos D A) : unionDe H ⊆ A :=
  Factores.cubre.mpr fun _ hu => (pieza hh hu).1

theorem contiene (hh : H ∈ grupos D A) (hj : J ∈ grupos D A)
    (he : unionDe H = unionDe J) : H ⊆ J := by
  have incl {P Q : Finset (Finset (Sitio s))} {X : Finset (Sitio s)}
      (hp : P ∈ grupos D A) (hq : Q ∈ grupos D A) (h : unionDe P = unionDe Q)
      (hx : X ∈ P) : ∃ Z ∈ Q, X ⊆ Z := by
    obtain ⟨_,hne,hc⟩ := pieza hp hx
    have hs : X ⊆ unionDe Q := by
      rw [← h]
      exact Factores.cubre.mp (Subset.refl (unionDe P)) X hx
    exact Doble.entera hs hne (Conexas.amplia hc) (mem_filter.mp hq).2
  intro X hx
  obtain ⟨Z,hz,hxz⟩ := incl hh hj he hx
  obtain ⟨W,hw,hzw⟩ := incl hj hh he.symm hz
  have heq : X = W := by
    by_contra h
    obtain ⟨i,hi⟩ := (pieza hh hx).2.1
    exact (mem_filter.mp hh).2 X hx W hw h ⟨i,hi,i,hzw (hxz hi),Or.inl rfl⟩
  subst W
  exact (Subset.antisymm hxz hzw).symm ▸ hz

theorem unico (D : Sitio s → Sitio s → Prop) (A : Finset (Sitio s)) :
    Set.InjOn unionDe (↑(grupos D A) : Set (Finset (Finset (Sitio s)))) := by
  intro H hh J hj he
  exact Subset.antisymm (contiene hh hj he) (contiene hj hh he.symm)

theorem existe (hs : Symmetric D) (hu : U ⊆ A)
    (hz : diferenciaActiva (Oblicuas.legal D) U * pIncluye M U ≠ 0) :
    U ∈ (grupos D A).image unionDe := by
  have he : ejesLibres U := by
    by_contra hh
    exact hz (by rw [pIncluye,imposiblePerm M hh,zero_div,mul_zero])
  have hn : ∀ i ∈ U, ∃ j ∈ U, j ≠ i ∧ D i j := by
    intro i hi
    by_contra nn
    have hh := Aisladas.sola hs hi (fun j hj hne hij => nn ⟨j,hj,hne,hij⟩)
    exact hz (by rw [hh,zero_mul])
  obtain ⟨H,hH,hU,hsep⟩ := Familias.particion hs hu hn
  rw [← abre] at hU
  have sub : ∀ X ∈ H, X ⊆ U := Factores.cubre.mp (show unionDe H ⊆ U from hU.le)
  refine mem_image.mpr ⟨H,mem_filter.mpr ⟨mem_powerset.mpr hH,?_⟩,hU⟩
  rintro X hx Z hz hnz ⟨i,hi,j,hj,hij⟩
  obtain ⟨hne,hd⟩ := hsep X hx Z hz hnz i hi j hj
  rcases hij with h|h|h
  · exact hne (he.1 (sub _ hx hi) (sub _ hz hj) h)
  · exact hne (he.2 (sub _ hx hi) (sub _ hz hj) h)
  · exact hd h

theorem ejes (hl : Oblicuas.vale (choque D) H) :
    ejesLibres (unionDe H) ↔ ∀ X ∈ H, ejesLibres X := by
  refine ⟨fun h X hx => DosGrupos.restringe h
    (Factores.cubre.mp (Subset.refl (unionDe H)) X hx),?_⟩
  intro h
  constructor
  · intro i hi j hj eq
    obtain ⟨X,hx,hi⟩ := mem_biUnion.mp (show i ∈ H.biUnion id by rw [← abre];exact hi)
    obtain ⟨Z,hz,hj⟩ := mem_biUnion.mp (show j ∈ H.biUnion id by rw [← abre];exact hj)
    by_cases hh : X = Z
    · subst Z;exact (h X hx).1 hi hj eq
    exact (hl X hx Z hz hh ⟨i,hi,j,hj,Or.inl eq⟩).elim
  intro i hi j hj eq
  obtain ⟨X,hx,hi⟩ := mem_biUnion.mp (show i ∈ H.biUnion id by rw [← abre];exact hi)
  obtain ⟨Z,hz,hj⟩ := mem_biUnion.mp (show j ∈ H.biUnion id by rw [← abre];exact hj)
  by_cases hh : X = Z
  · subst Z;exact (h X hx).2 hi hj eq
  exact (hl X hx Z hz hh ⟨i,hi,j,hj,Or.inr (Or.inl eq)⟩).elim

theorem junta (hs : Symmetric D) (hl : Oblicuas.vale (choque D) H)
    (Y : Finset (Sitio s)) :
    (∏ X ∈ H, monomio D M 0 X Y) = monomio D M 0 (unionDe H) Y := by
  induction H using Finset.induction_on with
  | empty => simp [unionDe,monomio,zeta,diferenciaActiva,Oblicuas.vacio]
  | @insert X H hn ih =>
    have hl' : Oblicuas.vale (choque D) H :=
      fun U hu V hv => hl U (mem_insert_of_mem hu) V (mem_insert_of_mem hv)
    have hn' : ¬ Factores.choque (Vecinos.incompatible D) X (unionDe H) := by
      rintro ⟨i,hi,j,hj,hij⟩
      obtain ⟨Z,hz,hj⟩ := mem_biUnion.mp (show j ∈ H.biUnion id by rw [← abre];exact hj)
      exact hl X (mem_insert_self _ _) Z (mem_insert_of_mem hz)
        (fun eq => hn (eq.symm ▸ hz)) ⟨i,hi,j,hj,hij⟩
    have hd : Disjoint X (unionDe H) := Finset.disjoint_left.mpr
      (fun i hi hj => hn' ⟨i,hi,i,hj,Or.inl rfl⟩)
    have hc : ¬ Factores.choque D X (unionDe H) := by
      rintro ⟨i,hi,j,hj,hij⟩
      exact hn' ⟨i,hi,j,hj,Or.inr (Or.inr hij)⟩
    have hU : unionDe (insert X H) = X ∪ unionDe H := by
      simp only [abre,biUnion_insert,id_eq]
    have hsep : diferenciaActiva (Oblicuas.legal D) (X ∪ unionDe H) =
        diferenciaActiva (Oblicuas.legal D) X * diferenciaActiva (Oblicuas.legal D) (unionDe H) := by
      refine Eq.trans ?_ (Doble.separaLegal hs hd hc)
      apply congrArg (diferenciaActiva (Oblicuas.legal D))
      ext i
      simp only [mem_union]
    rw [prod_insert hn,ih hl',hU]
    simp only [monomio,zeta,union_subset_iff,Real.exp_zero,one_pow,one_mul,
      hsep,prod_union hd]
    by_cases hx : X ⊆ Y <;> by_cases hy : unionDe H ⊆ Y <;> simp [hx,hy] <;> ring

def peso (D : Sitio s → Sitio s → Prop) (M : Fin s → Fin s → ℝ)
    (X Y : Finset (Sitio s)) : ℝ :=
  if ejesLibres X then monomio D M 0 X Y else 0

def factor (M : Fin s → Fin s → ℝ) (U : Finset (Sitio s)) : ℝ :=
  if h : ejesLibres U then
    perHoja (menor (U.image Prod.fst) (prolonga h) M) / perHoja M
  else 0

theorem bloque (hs : Symmetric D) (hl : Oblicuas.vale (choque D) H) (Y : Finset (Sitio s)) :
    (∏ X ∈ H, peso D M X Y) * factor M (unionDe H) =
      zeta (unionDe H) (diferenciaActiva (Oblicuas.legal D) (unionDe H) *
        pIncluye M (unionDe H)) Y := by
  by_cases h : ejesLibres (unionDe H)
  · have hp : (∏ X ∈ H, peso D M X Y) = (∏ X ∈ H, monomio D M 0 X Y) :=
      prod_congr rfl fun X hx => if_pos ((ejes hl).mp h X hx)
    rw [hp,junta M hs hl,factor,dif_pos h,inclusionMenor M h]
    by_cases hy : unionDe H ⊆ Y <;> simp [monomio,zeta,hy,mul_assoc]
  rw [factor,dif_neg h,mul_zero,pIncluye,imposiblePerm M h,zero_div,mul_zero]
  simp [zeta]

theorem fisica (hs : Symmetric D) (hy : Y ⊆ A) :
    activaMenor M (Oblicuas.legal D) Y =
      ∑ H ∈ grupos D A, (∏ X ∈ H, peso D M X Y) * factor M (unionDe H) := by
  let f := activaMenor M (Oblicuas.legal D)
  let b := fun U => diferenciaActiva (Oblicuas.legal D) U * pIncluye M U
  calc
    _ = ∑ U ∈ Y.powerset, b U := by
      calc
        _ = ∑ U ∈ Y.powerset, diferenciaActiva f U := (invierteActiva f Y).symm
        _ = _ := sum_congr rfl fun U _ => diferenciaMenor M _ U
    _ = ∑ U ∈ A.powerset, zeta U (b U) Y := by
      simpa only [zeta] using (extiendeActiva hy b)
    _ = ∑ U ∈ (grupos D A).image unionDe, zeta U (b U) Y := by
      symm
      apply sum_subset
      · intro U hu
        obtain ⟨H,hh,rfl⟩ := mem_image.mp hu
        exact mem_powerset.mpr (cubre hh)
      intro U hu hn
      have hz : b U = 0 := by
        by_contra h
        exact hn (existe M hs (mem_powerset.mp hu) h)
      simp [hz,zeta]
    _ = _ := by
      rw [sum_image (unico D A)]
      exact sum_congr rfl fun H hh => (bloque M hs (mem_filter.mp hh).2 Y).symm

end
end ReinasCierreDos.UnionFisica
