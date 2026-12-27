import ReinasCorrespondencia.Planos

namespace ReinasCorrespondencia
open Finset ReinasInserta ReinasExtraccion
noncomputable section
open scoped Classical
set_option maxHeartbeats 3300000

variable {U Y : Atomos} {L R C D e : Finset ℕ} {s t j : ℕ}
  {w : Finset ℕ → ℂ → ℂ}

/-- Los huecos oblicuos restantes se cubren con vacantes. Todas las
permutaciones de los ejes que quedan se pueden pegar a Y. -/
theorem seleccionPega (hy : Seleccion U L Y)
    {X : Atomos} (hx : X ∈ familiaFila U (libre L Y)) : X ∪ Y ∈ familiaFila U L := by
  obtain ⟨hX,hj⟩ := enFamilia.mp hx
  have hd {e} (he : e ∈ X) {k} (hk : k ∈ e) :=
    (libreIff L Y k).mp ((mem_filter.mp (hX he)).2 hk)
  refine enFamilia.mpr ⟨?_,?_⟩
  · intro e he
    rcases mem_union.mp he with he|he
    · exact mem_filter.mpr ⟨(mem_filter.mp (hX he)).1, fun _ hk => (hd he hk).1⟩
    · exact hy.1 he
  · intro k hk
    by_cases h : ∃ e ∈ Y, k ∈ e
    · obtain ⟨e,he,hke⟩ := h
      refine ⟨e,⟨mem_union_right _ he,hke⟩,?_⟩
      rintro a ⟨ha,hka⟩
      rcases mem_union.mp ha with ha|ha
      · exact ((hd ha hka).2 e he hke).elim
      · exact Classical.byContradiction fun hne =>
          disjoint_left.mp (hy.2 ha he hne) hka hke
    · have h' := (libreIff L Y k).mpr ⟨hk,fun e he hke => h ⟨e,he,hke⟩⟩
      obtain ⟨e,⟨he,hke⟩,hu⟩ := hj k h'
      refine ⟨e,⟨mem_union_left _ he,hke⟩,?_⟩
      rintro a ⟨ha,hka⟩
      exact hu a ⟨(mem_union.mp ha).resolve_right (fun h' => h ⟨a,h',hka⟩),hka⟩

theorem seleccionExtensible (H : FondoAxial U L R C s) (hy : Seleccion U L Y) :
    cabe U L Y := by
  have h := ejesSobreSeleccion H hy
  obtain ⟨P,hp,_,_⟩ := planoInterior H (show libre L Y ⊆ L from sdiff_subset) h.1 h.2.1
  exact ⟨P.cub 1 ∪ Y, seleccionPega hy (P.valida (hp 1)),subset_union_right⟩

theorem cabeIff (H : FondoAxial U L R C s) : cabe U L Y ↔ Seleccion U L Y :=
  ⟨seleccionCabe,seleccionExtensible H⟩

theorem origenNoNulo (H : FondoAxial U L R C s) (hw : OrigenPlano U L R C s w) :
    particionMascara U w L 0 ≠ 0 := by
  have hp : 0 < ReinasOperador.fondo s 0 := by
    rw [ReinasOperador.valorFondo s 0]
    by_cases hs : s = 0
    · simp [hs]
    · have hg : 0 < (s:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hs
      positivity
  rw [particionMascara,particionPlana (planos H hw 0).1]
  exact_mod_cast (div_pos hp (Real.exp_pos s)).ne'

theorem interViva (h : e ⊆ D) (R : Finset ℕ) :
    e ∩ (R ∩ D) = e ∩ R := by
  rw [← inter_assoc, inter_eq_left.mpr (inter_subset_left.trans h)]

theorem fondoReducido (H : FondoAxial U L R C s) (hd : D ⊆ L)
    (hr : (R ∩ D).card = t) (hc : (C ∩ D).card = t) :
    FondoAxial U D (R ∩ D) (C ∩ D) t where
  filas := inter_subset_right
  cols := inter_subset_right
  separa := H.separa.mono inter_subset_left inter_subset_left
  nr := hr
  nc := hc
  pares := fun _ hi _ hj => H.pares _ (mem_inter.mp hi).1 _ (mem_inter.mp hj).1
  vac := fun v hv hr hc => H.vac v (hd hv)
    (fun h => hr (mem_inter.mpr ⟨h,hv⟩)) (fun h => hc (mem_inter.mpr ⟨h,hv⟩))
  ejes := by
    intro a ha
    obtain ⟨hu,had⟩ := mem_filter.mp ha
    rw [interViva had,interViva had]
    exact H.ejes a (mem_filter.mpr ⟨hu,had.trans hd⟩)

theorem origenReducido (hw : OrigenPlano U D R C t w) :
    OrigenPlano U D (R ∩ D) (C ∩ D) t w := by
  intro a ha
  have hd := (mem_filter.mp ha).2
  have hp : parOrigen (R ∩ D) (C ∩ D) a ↔ parOrigen R C a := by
    constructor
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,rfl⟩
    · rintro ⟨x,hx,y,hy,rfl⟩
      exact ⟨x,mem_inter.mpr ⟨hx,hd (mem_insert_self _ _)⟩,y,
        mem_inter.mpr ⟨hy,hd (mem_insert_of_mem (mem_singleton_self _))⟩,rfl⟩
  have hv : vacOrigen (R ∩ D) (C ∩ D) a ↔ vacOrigen R C a := by
    constructor
    · rintro ⟨v,h₁,h₂,rfl⟩
      have hh := hd (mem_singleton_self _)
      exact ⟨v,fun h => h₁ (mem_inter.mpr ⟨h,hh⟩),fun h => h₂ (mem_inter.mpr ⟨h,hh⟩),rfl⟩
    · rintro ⟨v,h₁,h₂,rfl⟩
      exact ⟨v,fun h => h₁ (mem_inter.mp h).1,fun h => h₂ (mem_inter.mp h).1,rfl⟩
  rw [hw a ha]
  simp only [precioOrigen,hp,hv]

theorem cuentaReducida (hy : cabe U D Y) (R : Finset ℕ) :
    cuentaFila (R ∩ D) Y = cuentaFila R Y := by
  apply sum_congr rfl
  intro a ha
  rw [interViva (mem_filter.mp ((seleccionCabe hy).1 ha)).2]

/-- Para una máscara nueva se usa su propio origen, con denominador t.
La cuenta de sus prescripciones se sigue haciendo en los ejes originales. -/
theorem planosReducidos (H : FondoAxial U D (R ∩ D) (C ∩ D) t)
    (hw : OrigenPlano U D R C t w) (N : ℕ) :
    Planos U D w (cuentaFila R) t N := by
  have h := planos H (origenReducido hw) N
  refine ⟨h.1,?_,?_⟩
  · intro X hx
    rw [← cuentaReducida hx]
    exact h.2.1 _ hx
  · intro X hx hN
    rw [← cuentaReducida hx]
    exact h.2.2 _ hx hN

theorem indicesHija (H : FondoAxial U L R C s) (hj : j ∈ R)
    (he : e ∈ ramaFila U L j) : (e ∩ R).card = 1 ∧ (e ∩ C).card = 1 := by
  have hr := card_pos.mpr (show (e ∩ R).Nonempty from
    ⟨j,mem_inter.mpr ⟨(mem_filter.mp he).2,hj⟩⟩)
  obtain ⟨h₁,h₂⟩ := H.ejes e (mem_filter.mp he).1
  omega

theorem fondoHija (H : FondoAxial U L R C s) (hj : j ∈ R)
    (he : e ∈ ramaFila U L j) :
    FondoAxial U (L \ e) (R ∩ (L \ e)) (C ∩ (L \ e)) (s-1) := by
  have hsel : Seleccion U L {e} := by
    refine ⟨singleton_subset_iff.mpr (mem_filter.mp he).1,?_⟩
    intro a ha b hb hn
    exact (hn ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)).elim
  have h := ejesSobreSeleccion H hsel
  have hl : libre L {e} = L \ e := by simp [libre]
  have hq : cuentaFila R {e} = 1 := by simpa [cuentaFila] using (indicesHija H hj he).1
  rw [hl,hq] at h
  exact fondoReducido H sdiff_subset h.1 h.2.1

theorem planosHija (H : FondoAxial U L R C s) (hj : j ∈ R) (he : e ∈ ramaFila U L j)
    (hw : OrigenPlano U (L \ e) R C (s-1) w) (N : ℕ) :
    Planos U (L \ e) w (cuentaFila R) (s-1) N :=
  planosReducidos (fondoHija H hj he) hw N

/-- La contabilidad de los ejes se conserva en todos los descendientes.
El peso físico de la ruta v y la familia de funciones del origen w
son datos distintos. -/
theorem fondoBosque {n : ℕ} {S T : Finset (Fin n)} {v : Finset ℕ → ℝ}
    (H : FondoAxial U L R C s) (hS : ∀ a ∈ S, a.val ∈ R)
    (ht : Tipos S U v L) (ha : Alcance U v L S D T) :
    FondoAxial U D (R ∩ D) (C ∩ D) (s+T.card-S.card) := by
  induction ha with
  | inicio => rw [inter_eq_left.mpr H.filas,inter_eq_left.mpr H.cols,Nat.add_sub_cancel]; exact H
  | @hijo D T a e ha hj he _ ih =>
    have hc := conservaFilas ht ha
    have hm := hc.2.1 hj
    have hj' : a.val ∈ R ∩ D := mem_inter.mpr ⟨hS a hm,(hc.2.2 a hm).mp hj⟩
    have hh := fondoHija ih hj' he
    have h' : D ∩ (D \ e) = D \ e := inter_eq_right.mpr sdiff_subset
    rw [inter_assoc,inter_assoc,h'] at hh
    have hcard : s+(T.erase a).card-S.card = s+T.card-S.card-1 := by
      rw [card_erase_of_mem hj]
      have hpos := card_pos.mpr (show T.Nonempty from ⟨a,hj⟩)
      omega
    rw [hcard]
    exact hh

theorem planosBosque {n : ℕ} {S T : Finset (Fin n)} {v : Finset ℕ → ℝ}
    (H : FondoAxial U L R C s) (hS : ∀ a ∈ S, a.val ∈ R)
    (ht : Tipos S U v L) (ha : Alcance U v L S D T)
    (hw : OrigenPlano U D R C (s+T.card-S.card) w) (N : ℕ) :
    Planos U D w (cuentaFila R) (s+T.card-S.card) N :=
  planosReducidos (fondoBosque H hS ht ha) hw N

end
end ReinasCorrespondencia
