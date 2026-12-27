import ReinasC2Fisica.Cara

/-! Artículo 6. Sobre la cara pequeña, consumir la columna y las dos
diagonales de una rama veta a lo sumo tres casillas de cada fila viva. -/
namespace ReinasC2Fisica.Cara
open Finset ReinasInserta ReinasEmpareja
open ReinasMascara (cuatro cardCuatro encuentro)
open ReinasTrayecto (filasOriginales)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000

variable {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)}
  {Y : Finset (Fin s)} {D : Finset ℕ} {T : Finset (Fin n)}

def vetadas (G : Fin s → Fin n) (r : Fin n) (D : Finset ℕ) :=
  univ.filter fun i => ¬ cuatro r (G i) ⊆ D

def toca (G : Fin s → Fin n) (r : Fin n) (k : ℕ) :=
  univ.filter fun i => k ∈ cuatro r (G i)

theorem unaColumna (hG : Function.Injective G) {r : Fin n} {k : ℕ}
    (hk : k ≠ r.val) : (toca G r k).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  by_contra hne
  have h := encuentro r (G i) r (G j) (fun e => hne (hG (Prod.mk.inj e).2))
  exact hk (card_le_one.mp h k (mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩)
    r.val (mem_inter.mpr ⟨(filasOriginales _ _ _).mpr rfl,(filasOriginales _ _ _).mpr rfl⟩))

theorem retira (hG : Function.Injective G) {r j l : Fin n} (hr : r ≠ j) :
    (vetadas G r (D \ cuatro j l)).card ≤ (vetadas G r D).card + 3 := by
  let L := (cuatro j l).erase j.val
  have hj : j.val ∈ cuatro j l := (filasOriginales _ _ _).mpr rfl
  have hb : L.card = 3 := by unfold L; rw [card_erase_of_mem hj,cardCuatro]
  have hc (k : ℕ) (hk : k ∈ L) : (toca G r k).card ≤ 1 := by
    apply unaColumna hG
    intro he
    exact hr ((filasOriginales _ _ _).mp (he ▸ (mem_erase.mp hk).2))
  have hs : vetadas G r (D \ cuatro j l) ⊆ vetadas G r D ∪ L.biUnion (toca G r) := by
    intro i hi
    apply mem_union.mpr
    by_cases h : cuatro r (G i) ⊆ D
    · right
      by_contra hnot
      apply (mem_filter.mp hi).2
      intro k hk
      refine mem_sdiff.mpr ⟨h hk,fun hm => hnot ?_⟩
      have hne : k ≠ j.val := fun he => hr ((filasOriginales _ _ _).mp (he ▸ hk)).symm
      exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨hne,hm⟩,mem_filter.mpr ⟨mem_univ _,hk⟩⟩
    · exact .inl (mem_filter.mpr ⟨mem_univ _,h⟩)
  refine (card_le_card hs).trans ((card_union_le _ _).trans (Nat.add_le_add_left ?_ _))
  simpa only [hb,mul_one] using card_biUnion_le_card_mul L (toca G r) 1 hc

theorem cuenta (hR : Function.Injective R) (hG : Function.Injective G)
    (ht : Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) D T) :
    ∀ i ∈ T, (vetadas G i D).card + 3*T.card ≤ 3*Y.card := by
  induction ht with
  | inicio =>
    intro i hi
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hv : vetadas G (R j) (lineas R G) = ∅ := by
      apply not_nonempty_iff_eq_empty.mp
      rintro ⟨x,hx⟩
      apply (mem_filter.mp hx).2
      have h := situada (R:=R) (G:=G) (Y:=Y) j x
      rwa [celda,if_pos hj] at h
    rw [hv,card_empty,zero_add]
    exact Nat.mul_le_mul_left _ card_image_le
  | @hijo D T j e ht hj he _ ih =>
    intro i hi
    obtain ⟨hne,hi'⟩ := mem_erase.mp hi
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ((conservaFilas (tipos R G A Y) ht).2.1 hj)
    rw [ramaActiva hR A Y D hk] at he
    obtain ⟨v,_,rfl⟩ := mem_image.mp he
    have hb := retira (D:=D) (l:=G v) hG hne
    have h0 := ih i hi'
    have hp := card_pos.mpr ⟨_,hj⟩
    rw [card_erase_of_mem hj]
    omega

theorem finIff {C σ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ}
    (hR : Function.Injective R) (hG : Function.Injective G)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v)
    (hy : 3*C*(Y.card:ℝ) < (s:ℝ))
    (ht : Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) D T) :
    SoloTorres (atomos R G A Y) (fun _ => 1) D ↔ T = ∅ := by
  constructor
  · intro hs
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨i,hi⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp ((conservaFilas (tipos R G A Y) ht).2.1 hi)
    have hb : (vetadas G (R k) D).card ≤ 3*Y.card := by
      have := cuenta hR hG ht _ hi
      omega
    have hz : ∀ j ∈ univ, j ∉ vetadas G (R k) D → M k j = 0 := by
      intro j hj hv
      by_contra hm
      have ha : (k,j) ∈ A := (ReinasC2Cierre.Mascaras.soporte he (k,j)).mp
        (lt_of_le_of_ne (he.1.entrada k j).1 (Ne.symm hm))
      have hd : cuatro (R k) (G j) ⊆ D := by
        by_contra hn
        exact hv (mem_filter.mpr ⟨hj,hn⟩)
      have hh : cuatro (R k) (G j) ∈ ramaFila (atomos R G A Y) D (R k).val := by
        rw [ramaActiva hR A Y D hk]
        exact mem_image.mpr ⟨j,mem_filter.mpr ⟨hj,ha,hd⟩,rfl⟩
      have hbad := hs _ (mem_filter.mp hh).1 zero_lt_one
      rw [cardCuatro] at hbad
      omega
    have hsum := he.2.1 k
    rw [← sum_subset (subset_univ _) hz] at hsum
    apply not_le_of_gt hy
    calc
      (s:ℝ) = ∑ j ∈ vetadas G (R k) D, (s:ℝ)*M k j := by rw [← mul_sum,hsum,mul_one]
      _ ≤ ∑ _j ∈ vetadas G (R k) D, C := sum_le_sum fun j _ => (he.1.entrada k j).2
      _ ≤ 3*C*Y.card := by
        rw [sum_const,nsmul_eq_mul]
        have hcard : ((vetadas G (R k) D).card:ℝ) ≤ 3*(Y.card:ℝ) := by exact_mod_cast hb
        exact (mul_le_mul_of_nonneg_right hcard (zero_le_one.trans he.1.uno)).trans_eq (by ring)
  · rintro rfl
    exact vaciaDeTorres (tipos R G A Y) ht

end
end ReinasC2Fisica.Cara
