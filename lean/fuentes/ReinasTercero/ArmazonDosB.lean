import ReinasTercero.ArmazonDos

/-! # Armazones, 7: el hilo de los dos cruces se puede añadir, y su valor -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {F G G' : Fam} {c : Bool → ℕ × Cambio Bool Bool} {L : List (Cara Bool)}

theorem ar_dosPares {π : (Bool ⊕ Unit → ℤ) × ℤ} : π ∈ (ar_hiloDos F G G' c L).red.pares ↔
    ∃ b, π ∈ (ar_casilla c L b).pares := by
  simp only [ar_hiloDos,ar_une,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.mem_append,
    Bool.exists_bool]

/-- Con los extremos en el tablero, las dos casillas están en él: las caras que faltan son el rango de los
extremos. -/
theorem ar_dosDentro (hc : ∀ b, cruza (ar_fam F G b) G' = some (c b)) {n : ℕ} {z : Bool ⊕ Unit → ℤ}
    (hd : (ar_hiloDos F G G' c L).redT.dentro n z) (b : Bool) : (ar_casilla c L b).dentro n z := by
  obtain ⟨h1,h2,h3⟩ := (ar_redTDentro (ar_hiloDos F G G' c L) n z).mp hd
  have hz (b : Bool) : z (.inl b) ∈ lineasFis n (ar_fam F G b) := by
    cases b
    · exact h2
    · exact h3
  refine ⟨fun C hC => ?_,fun π hπ => h1.2 π (ar_dosPares.mpr ⟨b,hπ⟩)⟩
  obtain ⟨e,t,rfl⟩ := ar_carasCelda.mp hC
  by_cases h : (ar_cara (c b).1 (co_formas (c b).2 (ar_lado b) e) t).c (.inr ()) = 0
  · rw [ar_caraC,ar_formaMedia] at h
    have h : (c b).2.c e true = 0 := by
      cases t
      · simpa using h
      · simpa using h
    obtain ⟨m0,k1,k2⟩ := (ar_cruzaFormas (hc b) e).2.2 h
    obtain ⟨k3,k4⟩ := k2 n _ (hz b)
    rw [ar_caraEn,ar_formaLado,h,k1,m0]
    cases t
    · simpa using k3
    · simpa using k4
  · exact h1.1 _ (ar_dosCaras.mpr ⟨⟨b,e,t,rfl⟩,h⟩)

theorem ar_dosRegular (hc : ∀ b, cruza (ar_fam F G b) G' = some (c b))
    (hT : Regular (redCasilla L) (tablaZ tablaRaiz)) :
    Regular (ar_hiloDos F G G' c L).redT (ar_hiloDos F G G' c L).peso := by
  have k (b : Bool) : Regular (ar_hiloDos F G G' c L).redT fun n (z : Bool ⊕ Unit → ℤ) =>
      cruceM tablaRaiz n (ar_fam F G b,z (.inl b)) (G',z (.inr ())) := by
    have a := co_cruceRegular (T := tablaRaiz) (hc b) hT (ar_lado b)
    simp only [ar_ladoF,ar_ladoT] at a
    refine ar_dentro a (fun n z _ hz => ar_dosDentro hc hz b)
      (fun s hs => (ar_dosLicito s).mp hs b) (fun U hU => ar_dosMuros.mpr ⟨b,hU⟩)
      fun U hU => ar_dosMallas.mpr ⟨b,hU⟩
  have := ((k false).co_mul (k true)).co_escala (-1)
  simp only [neg_one_smul] at this
  exact this

/-- El hilo de los dos cruces se puede añadir a una suma. -/
theorem ar_buenDos (hc : ∀ b, cruza (ar_fam F G b) G' = some (c b)) (hL : ∀ U ∈ L, U.c ≠ 0)
    (hT : Regular (redCasilla L) (tablaZ tablaRaiz)) : ar_Buen (ar_hiloDos F G G' c L) where
  caja := fun n z hn hz v => by
    have r (b : Bool) := ar_celdaRango (hc b) (ar_dosDentro hc hz b)
    simp only [ar_ladoF,ar_ladoT] at r
    rcases v with b | y
    · exact abs_le.mpr (mem_Icc.mp (cajaLinea hn _ (r b).1))
    · exact abs_le.mpr (mem_Icc.mp (cajaLinea hn _ (r false).2))
  regular := ar_dosRegular hc hT
  mueve := fun U hU => by
    have : ∃ b, U ∈ (ar_casilla c L b).muros ++ (ar_casilla c L b).mallas := by
      rcases List.mem_append.mp hU with hU | hU
      · exact (ar_dosMuros.mp hU).imp fun b h => List.mem_append_left _ h
      · exact (ar_dosMallas.mp hU).imp fun b h => List.mem_append_right _ h
    obtain ⟨b,hU⟩ := this
    obtain ⟨a₀,b₀,k⟩ := ar_celdaMueve (hc b) hL hU
    obtain ⟨g1,g2⟩ := ar_dosGlobal (F := F) (G := G) (G' := G') (c := c) (L := L) a₀ b₀
    exact ⟨a₀,b₀,k _ (by rw [ar_ladoF]; exact g1 b) (by rw [ar_ladoT]; exact g2)⟩
  quieto := fun s h0 h1 h2 => (ar_dosLicito s).mpr fun b => by
    refine (ar_celdaLicito (hc b) s).mpr fun o _ => ?_
    rw [ar_ladoF,ar_ladoT,h0 (),add_zero]
    cases b
    · exact h1 o
    · exact h2 o
  una := fun C hC u v => ar_dosUna hc hC u v
  dos := fun C hC C' hC' l => (ar_dosDos hc hC hC' l).imp id Or.inr
  muro := fun U hU => by
    obtain ⟨b,hU⟩ := ar_dosMuros.mp hU
    obtain ⟨a₀,ha,b₀,hb,k⟩ := ar_muroQuieto (hc b) hU
    obtain ⟨g1,g2⟩ := ar_dosGlobal (F := F) (G := G) (G' := G') (c := c) (L := L) a₀ b₀
    exact ⟨a₀,ha,b₀,hb,k _ (by rw [ar_ladoF]; exact g1 b) (by rw [ar_ladoT]; exact g2)⟩

/-- Su valor. -/
theorem ar_dosValor (hc : ∀ b, cruza (ar_fam F G b) G' = some (c b)) {n : ℕ} (hn : 0 < n) (l m : ℤ) :
    (ar_hiloDos F G G' c L).valor n l m = -((1/(n:ℝ)) *
      ∑ v ∈ lineasFis n G', cruceM tablaRaiz n (F,l) (G',v) * cruceM tablaRaiz n (G',v) (G,m)) := by
  let x : Bool → ℤ := fun b => if b then m else l
  let f : ℤ → ℝ := fun v => cruceM tablaRaiz n (F,l) (G',v) * cruceM tablaRaiz n (G,m) (G',v)
  -- si el producto no es cero, las dos casillas están en el tablero
  have k (v : ℤ) (hv : f v ≠ 0) (b : Bool) : (ar_casilla c L b).dentro n (Sum.elim x fun _ => v) := by
    by_contra a
    have := co_cruceFuera (T := tablaRaiz) (hc b) hn (ar_lado b) L _ a
    rw [ar_ladoF,ar_ladoT] at this
    cases b
    · exact hv (mul_eq_zero_of_left this _)
    · exact hv (mul_eq_zero_of_right _ this)
  have e (y : Unit → ℤ) : (if (ar_hiloDos F G G' c L).red.dentro n (Sum.elim x y) then
      (ar_hiloDos F G G' c L).peso n (Sum.elim x y) else 0) = -f (y ()) := by
    split_ifs with a
    · rfl
    · by_contra b
      have b : f (y ()) ≠ 0 := fun h => b (by rw [h,neg_zero])
      have k := k _ b
      refine a ⟨fun C hC => ?_,fun π hπ => ?_⟩
      · obtain ⟨⟨b,e,t,rfl⟩,_⟩ := ar_dosCaras.mp hC
        exact (k b).1 _ (ar_carasCelda.mpr ⟨e,t,rfl⟩)
      · obtain ⟨b,hπ⟩ := ar_dosPares.mp hπ
        exact (k b).2 π hπ
  have s : (ar_hiloDos F G G' c L).valor n l m = (1/(n:ℝ)) * ∑ y ∈ cajaT Unit 2 n, -f (y ()) := by
    have : (ar_hiloDos F G G' c L).valor n l m = (1/(n:ℝ))^Fintype.card Unit * ∑ y ∈ cajaT Unit 2 n,
      if (ar_hiloDos F G G' c L).red.dentro n (Sum.elim x y) then
        (ar_hiloDos F G G' c L).peso n (Sum.elim x y) else 0 := rfl
    rw [this,Fintype.card_unit,pow_one]
    simp only [e]
  let i : ℤ ↪ (Unit → ℤ) := ⟨fun v _ => v,fun a b e => congrFun e ()⟩
  have t : ∑ y ∈ cajaT Unit 2 n, -f (y ()) = ∑ v ∈ lineasFis n G', -f v := by
    have : ∑ v ∈ lineasFis n G', -f v = ∑ y ∈ (lineasFis n G').map i, -f (y ()) := by rw [sum_map]; rfl
    rw [this]
    refine (sum_subset (fun y hy => ?_) fun y _ hy => ?_).symm
    · obtain ⟨v,hv,rfl⟩ := mem_map.mp hy
      exact enCajaT.mpr fun _ => cajaLinea hn G' hv
    · refine Classical.byContradiction fun b => ?_
      have b : f (y ()) ≠ 0 := fun h => b (by rw [h,neg_zero])
      have := (ar_celdaRango (hc false) (k _ b false)).2
      rw [ar_ladoT] at this
      exact hy (mem_map.mpr ⟨y (),this,rfl⟩)
  rw [s,t,sum_neg_distrib,mul_neg]
  congr 2
  exact sum_congr rfl fun v _ => by rw [co_cruceSim (G',v) (G,m)]

end
end ReinasTercero
