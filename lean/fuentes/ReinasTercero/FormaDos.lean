import ReinasTercero.FormaCuenta

/-! # `LeyForma`, 3: uno y dos grupos

Con un grupo la forma es `una`. Con dos, `dos` si no hay enlace entre ellos y `linea F` si lo hay en F, que es
única: con dos familias los grupos coincidirían. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama
noncomputable section

variable {D : Diagrama} {s t : Fin D.q}

/-- La conclusión de `LeyForma` para un diagrama. -/
def fo_Concluye (D : Diagrama) : Prop :=
  ∃ (φ : Forma) (ρ : Fin D.q → ℕ), (∀ i, ρ i < φ.raices) ∧ (∀ k < φ.raices, ∃ i, ρ i = k) ∧
    (∀ pos, Cumple D pos ↔ ∃ x, ∀ i, pos i = φ.casilla (ρ i) x) ∧
    (φ ≠ .una → D.f = 0 ∧ D.marca = none) ∧
    (φ = .una → D.f + (if D.marca.isSome then 1 else 0) ≤ 1) ∧
    ((∃ t, φ = .cuatro t) → D.k = 0) ∧
    ((∃ F, φ = .linea F) → D.k = 2 → D.q = 2 ∧ D.m = 0 ∧ ∀ i < 2, (D.dirs i).card = 3)

/-! ## Un grupo -/

/-- Dos sitios con el mismo grupo son el mismo. -/
theorem fo_mismoClase {i j : Fin D.q} (h : D.clase i = D.clase j) : D.Mismo i j :=
  (mem_clase D i j).mp (h ▸ (mem_clase D j j).mpr (mismo_refl D j))

theorem fo_formaUna (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hq : 0 < D.q) (hp : D.p = 1) :
    fo_Concluye D := by
  have hm (i j : Fin D.q) : D.Mismo i j :=
    fo_mismoClase (card_le_one.mp (le_of_eq hp) _ (mem_image_of_mem _ (mem_univ i)) _
      (mem_image_of_mem _ (mem_univ j)))
  refine ⟨.una,fun _ => 0,fun _ => Nat.one_pos,fun k hk => ⟨⟨0,hq⟩,?_⟩,fun pos => ⟨fun h => ?_,?_⟩,
    fun h => absurd rfl h,fun _ => fo_uno hv hc h1 hp,fun ⟨t,h⟩ => absurd h (by simp),
    fun ⟨F,h⟩ => absurd h (by simp)⟩
  · change k < 1 at hk; change 0 = k; omega
  · exact ⟨![(pos ⟨0,hq⟩).1,(pos ⟨0,hq⟩).2,0,0],fun i => fo_cumple_mismo h (hm i ⟨0,hq⟩)⟩
  · rintro ⟨x,hx⟩ F i j _
    rw [hx i,hx j]

/-! ## Dos grupos -/

/-- Con dos grupos hay dos sitios en grupos distintos y cada sitio está en uno de los dos. -/
theorem fo_mitades (hq : 0 < D.q) (hp : D.p = 2) :
    ∃ s t : Fin D.q, ¬ D.Mismo s t ∧ ∀ i, D.Mismo s i ∨ D.Mismo t i := by
  classical
  have hcl (i : Fin D.q) : D.clase i ∈ D.grupos := mem_image_of_mem _ (mem_univ i)
  have h1 : (D.grupos.erase (D.clase ⟨0,hq⟩)).card = 1 := by
    rw [card_erase_of_mem (hcl _)]; change D.p - 1 = 1; omega
  obtain ⟨g,hg⟩ := card_eq_one.mp h1
  have hg1 : g ∈ D.grupos.erase (D.clase ⟨0,hq⟩) := hg ▸ mem_singleton_self g
  obtain ⟨t,-,rfl⟩ := mem_image.mp (mem_of_mem_erase hg1)
  refine ⟨⟨0,hq⟩,t,fun h => ne_of_mem_erase hg1 (clase_eq h).symm,fun i => ?_⟩
  by_cases h : D.clase i = D.clase ⟨0,hq⟩
  · exact Or.inl (fo_mismoClase h.symm)
  · have : D.clase i ∈ D.grupos.erase (D.clase ⟨0,hq⟩) := mem_erase.mpr ⟨h,hcl i⟩
    rw [hg,mem_singleton] at this
    exact Or.inr (fo_mismoClase this.symm)

/-- Las posiciones, con dos grupos: cada uno en una casilla y los enlaces entre las dos. -/
theorem fo_cumpleDos (hcub : ∀ i, D.Mismo s i ∨ D.Mismo t i) (pos : Fin D.q → ℤ × ℤ) :
    Cumple D pos ↔ (∀ i, D.Mismo s i → pos i = pos s) ∧ (∀ i, D.Mismo t i → pos i = pos t) ∧
      ∀ F, fo_E D F s t → idx F (pos s).1 (pos s).2 = idx F (pos t).1 (pos t).2 := by
  constructor
  · intro h
    exact ⟨fun i hi => fo_cumple_mismo h (mismo_symm hi),fun i hi => fo_cumple_mismo h (mismo_symm hi),
      fun F hF => fo_cumple.mp h F s t hF⟩
  · rintro ⟨hs,ht,he⟩
    rw [fo_cumple]
    intro F i j hF
    rcases hcub i with hi | hi <;> rcases hcub j with hj | hj
    · rw [hs i hi,hs j hj]
    · rw [hs i hi,ht j hj]
      exact he F (fo_E_lleva (mismo_symm hi) (mismo_symm hj) hF)
    · rw [ht i hi,hs j hj]
      exact (he F (fo_E_lleva (mismo_symm hj) (mismo_symm hi) (fo_E_vuelta hF))).symm
    · rw [ht i hi,ht j hj]

open Classical in
/-- La raíz de cada sitio con dos grupos. -/
def fo_raiz (s i : Fin D.q) : ℕ := if D.Mismo s i then 0 else 1

theorem fo_raiz_s {i : Fin D.q} (h : D.Mismo s i) : fo_raiz s i = 0 := if_pos h

theorem fo_raiz_t (hn : ¬ D.Mismo s t) {i : Fin D.q} (h : D.Mismo t i) : fo_raiz s i = 1 :=
  if_neg fun h' => hn (mismo_trans h' (mismo_symm h))

/-- Dos casillas de la misma línea difieren en un paso entero por ella. -/
theorem fo_paso (F : Fam) (u v : ℤ × ℤ) (h : idx F u.1 u.2 = idx F v.1 v.2) :
    ∃ z : ℤ, v = (u.1 + z*(rumbo F).1,u.2 + z*(rumbo F).2) := by
  cases F
  · exact ⟨v.2-u.2,Prod.ext (by simp only [idx,rumbo] at *; omega) (by simp only [idx,rumbo] at *; omega)⟩
  · exact ⟨v.1-u.1,Prod.ext (by simp only [idx,rumbo] at *; omega) (by simp only [idx,rumbo] at *; omega)⟩
  · exact ⟨v.1-u.1,Prod.ext (by simp only [idx,rumbo] at *; omega) (by simp only [idx,rumbo] at *; omega)⟩
  · exact ⟨v.1-u.1,Prod.ext (by simp only [idx,rumbo] at *; omega) (by simp only [idx,rumbo] at *; omega)⟩

theorem fo_rumbo (F : Fam) (r c z : ℤ) : idx F r c = idx F (r + z*(rumbo F).1) (c + z*(rumbo F).2) := by
  cases F <;> simp only [idx,rumbo] <;> ring

/-- Con dos grupos la forma es `dos` o `linea F`. Queda aparte la cuenta con dos enlaces. -/
theorem fo_formaDos (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hp : D.p = 2)
    (hn : ¬ D.Mismo s t) (hcub : ∀ i, D.Mismo s i ∨ D.Mismo t i)
    (hk : ∀ F, fo_E D F s t → D.k = 2 → D.q = 2 ∧ D.m = 0 ∧ ∀ i < 2, (D.dirs i).card = 3) :
    fo_Concluye D := by
  have hfm := fo_dos hv hc h1 hp
  have r0 := fo_raiz_s (mismo_refl D s)
  have r1 := fo_raiz_t hn (mismo_refl D t)
  have hdos (i : Fin D.q) : fo_raiz s i < 2 := by unfold fo_raiz; split_ifs <;> omega
  have hsob : ∀ k < 2, ∃ i : Fin D.q, fo_raiz s i = k := by
    intro k hk
    interval_cases k
    · exact ⟨s,r0⟩
    · exact ⟨t,r1⟩
  by_cases hE : ∃ F, fo_E D F s t
  · obtain ⟨F,hF⟩ := hE
    refine ⟨.linea F,fo_raiz s,hdos,hsob,fun pos => ?_,fun _ => hfm,fun h => absurd h (by simp),
      fun ⟨t,h⟩ => absurd h (by simp),fun _ => hk F hF⟩
    rw [fo_cumpleDos hcub]
    constructor
    · rintro ⟨hs,ht,he⟩
      obtain ⟨z,hz⟩ := fo_paso F _ _ (he F hF)
      refine ⟨![(pos s).1,(pos s).2,z,0],fun i => ?_⟩
      rcases hcub i with hi | hi
      · rw [fo_raiz_s hi,hs i hi]; rfl
      · rw [fo_raiz_t hn hi,ht i hi,hz]; rfl
    · rintro ⟨x,hx⟩
      refine ⟨fun i hi => ?_,fun i hi => ?_,fun G hG => ?_⟩
      · rw [hx i,hx s,fo_raiz_s hi,r0]
      · rw [hx i,hx t,fo_raiz_t hn hi,r1]
      · obtain rfl := fo_E_unica hn hF hG
        rw [hx s,hx t,r0,r1]
        exact fo_rumbo F (x 0) (x 1) (x 2)
  · refine ⟨.dos,fo_raiz s,hdos,hsob,fun pos => ?_,fun _ => hfm,fun h => absurd h (by simp),
      fun ⟨t,h⟩ => absurd h (by simp),fun ⟨F,h⟩ => absurd h (by simp)⟩
    rw [fo_cumpleDos hcub]
    constructor
    · rintro ⟨hs,ht,-⟩
      refine ⟨![(pos s).1,(pos s).2,(pos t).1,(pos t).2],fun i => ?_⟩
      rcases hcub i with hi | hi
      · rw [fo_raiz_s hi,hs i hi]; rfl
      · rw [fo_raiz_t hn hi,ht i hi]; rfl
    · rintro ⟨x,hx⟩
      refine ⟨fun i hi => ?_,fun i hi => ?_,fun G hG => absurd ⟨G,hG⟩ hE⟩
      · rw [hx i,hx s,fo_raiz_s hi,r0]
      · rw [hx i,hx t,fo_raiz_t hn hi,r1]

end
end ReinasTercero
