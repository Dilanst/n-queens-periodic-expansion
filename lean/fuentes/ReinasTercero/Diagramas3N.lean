import ReinasTercero.Diagramas3M

/-! # Los diagramas como armazones, 14: móviles y casi móviles

Con dos raíces en una línea hay dos enlaces como mucho. Un enlace solo es firme. Con los dos a la vez, o alguno
no da cruce entre las dos raíces, o el diagrama es `cruzado`: si no es una de las doce parejas, las caras de los
dos cruces se dejan quietas con la paridad de los cruces. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-! ## 1. Las doce parejas no dependen del orden -/

theorem di_buenoSim {F X Y X' Y' : Fam} (h : Bueno F X Y X' Y') : Bueno F X' Y' X Y :=
  ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.2.1,h.2.2.2.1,h.2.2.2.2.2.symm⟩

/-- El orden de los dos enlaces no importa. -/
theorem di_cruzadoSim {F X Y X' Y' : Fam} (h : Bueno F X Y X' Y') :
    cruzado F X' Y' X Y = cruzado F X Y X' Y' := by
  have h' := h
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := h'
  have t (p : Puerto) : (cruzado F X' Y' X Y).par p = (cruzado F X Y X' Y').par p ∧
      (cruzado F X' Y' X Y).tipo p = (cruzado F X Y X' Y').tipo p := by
    cases p with
    | nudo κ t => exact ⟨rfl,rfl⟩
    | marca => exact ⟨rfl,rfl⟩
    | sitio i G =>
      match i with
      | 0 =>
        rw [cPar0,cPar0,cTipo0,cTipo0]
        refine ⟨?_,if_congr or_comm rfl rfl⟩
        by_cases g1 : G = F
        · rw [if_pos g1,if_pos g1]
        by_cases g2 : G = X
        · rw [if_neg g1,if_neg g1,if_neg (by rw [g2]; exact n3),if_pos g2,if_pos g2]
        · rw [if_neg g1,if_neg g1,if_neg g2,if_neg g2]
      | 1 =>
        rw [cPar1,cPar1,cTipo1,cTipo1]
        refine ⟨?_,if_congr or_comm rfl rfl⟩
        by_cases g1 : G = F
        · rw [if_pos g1,if_pos g1]
        by_cases g2 : G = Y
        · rw [if_neg g1,if_neg g1,if_neg (by rw [g2]; exact n6),if_pos g2,if_pos g2]
        · rw [if_neg g1,if_neg g1,if_neg g2,if_neg g2]
      | i+2 => exact ⟨rfl,rfl⟩
  refine Diagrama.ext rfl (funext fun i => ?_) rfl rfl rfl rfl (funext fun p => (t p).1)
    (funext fun p => (t p).2)
  change (if i = 0 then _ else if i = 1 then _ else ∅) = if i = 0 then _ else if i = 1 then _ else ∅
  split_ifs
  · rw [pair_comm X' X]
  · rw [pair_comm Y' Y]
  · rfl

/-- Una pareja que no es de las doce no está en la lista, en ningún orden. -/
theorem di_noDoce {F X Y X' Y' : Fam} (h : Bueno F X Y X' Y') (hno : ∀ i, cruzado F X Y X' Y' ≠ doce i) :
    ¬ di_enDoce F X Y X' Y' := by
  rintro ⟨i,e | e⟩
  · exact hno i (by unfold doce; rw [e])
  · exact hno i (by unfold doce; rw [e]; exact (di_cruzadoSim h).symm)

/-- La lista de las doce no cambia al cambiar los dos sitios. -/
theorem di_doceVuelta : ∀ F X Y X' Y' : Fam, di_enDoce F Y X Y' X' → di_enDoce F X Y X' Y' := by decide

variable {D : Diagrama} {F : Fam} {ρ : Fin D.q → ℕ} {T : ∀ n, Fin n → Fin n → ℝ} {ma : List (Cara Bool)}

/-! ## 2. Como mucho dos enlaces -/

theorem di_enlacesLinea (h : di_DeForma D (.linea F) ρ) (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) :
    D.k ≤ 2 := by
  obtain ⟨r0,h0⟩ := h.todas 0 (by simp [Forma.raices])
  obtain ⟨r1,h1'⟩ := h.todas 1 (by simp [Forma.raices])
  have hr : (r0:ℕ) ≠ r1 := fun e => by rw [Fin.ext e,h1'] at h0; cases h0
  have a := r0.isLt
  have b := r1.isLt
  have e := di_exponente h hv hc h1 (by omega)
  have hl : Fintype.card (di_L D) = 0 := Fintype.card_eq_zero_iff.mpr (h.libres (by simp))
  rw [Fintype.card_sum,hl] at e
  change _ = Fintype.card (Fin 3) + 0 + 1 at e
  rw [Fintype.card_fin] at e
  omega

theorem di_casiMovil (h : di_DeForma D (.linea F) ρ) (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) :
    (di_armazon (di_carta (.linea F) ρ) T ma).CasiMovil := by
  intro S hS
  have hk := di_enlacesLinea h hv hc h1
  have e : Fintype.card {p // p ∈ di_campos D} = D.k := by rw [Fintype.card_coe,di_camposCuantos]
  have a : S.card < Fintype.card {p // p ∈ di_campos D} := card_lt_univ_of_not_mem
    (Classical.not_forall.mp fun a => hS (eq_univ_iff_forall.mpr a)).choose_spec
  exact (di_firmeSolo h hv (by omega)).mueve (Subset.refl _)

/-! ## 3. Los dos cruces de una pareja que no es de las doce -/

/-- Un cruce entre dos raíces conserva su paridad si la conserva la suma de sus dos líneas. -/
theorem di_cruceParDe {p : Raya (di_V (di_carta (.linea F) ρ)) × Raya (di_V (di_carta (.linea F) ρ))}
    {X Y : Fam} (hx : di_Cruza (.linea F) ρ p X Y) {w : Fin 4 → ℤ} (hw : di_okCruce (.linea F) X Y w) :
    crucePar p (di_ext (.linea F) ρ w) := by
  intro _ o1 o2
  obtain ⟨hne,-,⟨e1,e2,k1,k2⟩ | ⟨e1,e2,k1,k2⟩⟩ := hx
  · rw [k1.1,k2.1,e1,e2]
    rw [e1] at o1
    rw [e2] at o2
    exact Int.dvd_of_emod_eq_zero (hw hne o1 o2)
  · rw [k1.1,k2.1,e1,e2,add_comm]
    rw [e1] at o1
    rw [e2] at o2
    exact Int.dvd_of_emod_eq_zero (hw hne o2 o1)

/-- Si todo enlace da uno de los dos cruces, y no son de las doce, todos a la vez se mueven. -/
theorem di_mueveDos (h : di_DeForma D (.linea F) ρ) (hv : D.Valido) {X Y X' Y' : Fam} (hb : Bueno F X Y X' Y')
    (hn : X ≠ Y) (hn' : X' ≠ Y') (hno : ¬ di_enDoce F X Y X' Y')
    (hp : ∀ p : {p // p ∈ di_campos D}, di_Cruza (.linea F) ρ (di_enlace (di_carta (.linea F) ρ) p.1) X Y ∨
      di_Cruza (.linea F) ρ (di_enlace (di_carta (.linea F) ρ) p.1) X' Y') :
    (di_armazon (di_carta (.linea F) ρ) T ma).Mueve univ := by
  let A := di_armazon (di_carta (.linea F) ρ) T ma
  -- cada cara a la vista sale de uno de los dos cruces, o de una raíz
  have vis {C : Cara (di_V (di_carta (.linea F) ρ))} (hC : A.aLaVista univ C) :
      (∃ a ∈ di_vistas (.linea F) [(X,Y)] [],di_EsVista (.linea F) ρ C a) ∨
        ∃ a ∈ di_vistas (.linea F) [(X',Y')] [],di_EsVista (.linea F) ρ C a := by
    have una (X₀ Y₀ : Fam) (S : Finset {p // p ∈ di_campos D})
        (hS : ∀ p ∈ S, di_Cruza (.linea F) ρ (di_enlace (di_carta (.linea F) ρ) p.1) X₀ Y₀)
        (hC : A.aLaVista S C) : ∃ a ∈ di_vistas (.linea F) [(X₀,Y₀)] [],di_EsVista (.linea F) ρ C a :=
      di_vista h hv (fun l => ((h.libres (by simp)).false l).elim)
        (fun p hp => Or.inr (Or.inr ⟨X₀,Y₀,List.mem_singleton.mpr rfl,hS p hp⟩)) hC
    rcases hC with hC | ⟨p,-,hC⟩
    · exact Or.inl (una X Y ∅ (fun p hp => absurd hp (not_mem_empty _)) (Or.inl hC))
    · rcases hp p with hx | hx
      · exact Or.inl (una X Y {p} (fun p' hp' => by rw [mem_singleton.mp hp']; exact hx)
          (Or.inr ⟨p,mem_singleton_self _,hC⟩))
      · exact Or.inr (una X' Y' {p} (fun p' hp' => by rw [mem_singleton.mp hp']; exact hx)
          (Or.inr ⟨p,mem_singleton_self _,hC⟩))
  -- un desplazamiento con todas las oblicuas pares vale
  have fuerte {C C' : Cara (di_V (di_carta (.linea F) ρ))} (h' : ∃ w, di_ok (.linea F) w ∧
      C.sube (di_ext (.linea F) ρ w) = 0 ∧ C'.sube (di_ext (.linea F) ρ w) = 0) : ∃ s, A.red.licito s ∧
        (∀ i ∈ (univ : Finset A.I), crucePar (A.enlace i) s) ∧
          (∀ i ∉ (univ : Finset A.I), (A.enlace i).1.par s ∧ (A.enlace i).2.par s) ∧
            C.sube s = 0 ∧ C'.sube s = 0 := by
    obtain ⟨w,h1,h2,h3⟩ := h'
    refine ⟨di_ext _ ρ w,di_licito _,fun i _ => ?_,fun i hi => absurd (mem_univ i) hi,h2,h3⟩
    obtain ⟨p1,k1,p2,k2,e,-⟩ := di_extremos (K := di_carta (.linea F) ρ) hv i
    change crucePar (di_enlace (di_carta (.linea F) ρ) i.1) _
    rw [e]
    exact fun _ o1 o2 => dvd_add (di_okPar h hv h1 k1 o1) (di_okPar h hv h1 k2 o2)
  -- una cara de cada cruce
  have mixto {C C' : Cara (di_V (di_carta (.linea F) ρ))} {a b : di_Vista}
      (ha : a ∈ di_vistas (.linea F) [(X,Y)] []) (hb' : b ∈ di_vistas (.linea F) [(X',Y')] [])
      (e : di_EsVista (.linea F) ρ C a) (e' : di_EsVista (.linea F) ρ C' b) (hl : Libres C C') :
      ∃ s, A.red.licito s ∧ (∀ i ∈ (univ : Finset A.I), crucePar (A.enlace i) s) ∧
          (∀ i ∉ (univ : Finset A.I), (A.enlace i).1.par s ∧ (A.enlace i).2.par s) ∧
            C.sube s = 0 ∧ C'.sube s = 0 := by
    have raiz {X₀ Y₀ X₁ Y₁ : Fam} {a : di_Vista} (ha : a ∈ di_vistas (.linea F) [(X₀,Y₀)] []) :
        a ∈ di_vistas (.linea F) [(X₁,Y₁)] [] ∨ a ∈ di_deCruce (.linea F) X₀ Y₀ := by
      rcases List.mem_append.mp ha with ha | ha
      · exact Or.inl (List.mem_append_left _ ha)
      · obtain ⟨p,hp,ha⟩ := List.mem_flatMap.mp ha
        rw [List.mem_singleton.mp hp] at ha
        exact Or.inr ha
    rcases raiz (X₁ := X') (Y₁ := Y') ha with ha | ha
    · exact fuerte (di_usaJunta (di_movilLinea F X' Y' a ha b hb') e e' hl)
    rcases raiz (X₁ := X) (Y₁ := Y) hb' with hb' | hb'
    · exact fuerte (di_usaJunta (di_movilLinea F X Y a (List.mem_append_right _
        (List.mem_flatMap.mpr ⟨(X,Y),List.mem_singleton.mpr rfl,ha⟩)) b hb') e e' hl)
    obtain ⟨w,⟨h1,h1'⟩,h2,h3⟩ := di_usaJunta (di_movilCruces F X Y X' Y' hb hn hn' hno a ha b hb') e e' hl
    refine ⟨di_ext _ ρ w,di_licito _,fun i _ => ?_,fun i hi => absurd (mem_univ i) hi,h2,h3⟩
    rcases hp i with hx | hx
    · exact di_cruceParDe hx h1
    · exact di_cruceParDe hx h1'
  intro C C' hC hC' hl
  rcases vis hC with ⟨a,ha,e⟩ | ⟨a,ha,e⟩ <;> rcases vis hC' with ⟨b,hb',e'⟩ | ⟨b,hb',e'⟩
  · exact fuerte (di_usaJunta (di_movilLinea F X Y a ha b hb') e e' hl)
  · exact mixto ha hb' e e' hl
  · have hl' : Libres C' C := by obtain ⟨v,w,k⟩ := hl; exact ⟨w,v,fun r => k (by linarith)⟩
    obtain ⟨s,s1,s2,s3,s4,s5⟩ := mixto hb' ha e' e hl'
    exact ⟨s,s1,s2,s3,s5,s4⟩
  · exact fuerte (di_usaJunta (di_movilLinea F X' Y' a ha b hb') e e' hl)

end
end ReinasTercero
