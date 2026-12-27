import ReinasTercero.Diagramas3I

/-! # Los diagramas como armazones, 10: caras quietas y extremos alcanzables

Con las comprobaciones finitas de cada forma, el armazón de un diagrama cumple `Firme` en todo conjunto de
enlaces que no tenga dos cruces distintos entre dos raíces de una misma línea. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-! ## 1. Las caras de un cruce -/

theorem di_carasCruce {V : Type} [Fintype V] {p : Raya V × Raya V} {C : Cara V} (hC : C ∈ carasCruce p) :
    p.1.fam ≠ p.2.fam ∧ ∃ (m : ℕ) (τ : Bool → V → ℤ) (F : Cara Bool), F ∈ (redCasilla []).caras ∧
      C = co_trae m τ F ∧ (di_cel p.1.fam p.2.fam 0 0).1 = (m:ℤ)+1 ∧
      (∀ z, lleva τ z false = (di_cel p.1.fam p.2.fam (co_val p.1.c z) (co_val p.2.c z)).2.1 ∧
        lleva τ z true = (di_cel p.1.fam p.2.fam (co_val p.1.c z) (co_val p.2.c z)).2.2) ∧
      ∀ v, τ false v = (di_cel p.1.fam p.2.fam (p.1.c v) (p.2.c v)).2.1 ∧
        τ true v = (di_cel p.1.fam p.2.fam (p.1.c v) (p.2.c v)).2.2 := by
  unfold carasCruce at hC
  cases h : cruza p.1.fam p.2.fam with
  | none => rw [h] at hC; exact absurd hC List.not_mem_nil
  | some q =>
    obtain ⟨m,s⟩ := q
    rw [h] at hC
    obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hC
    have hf : p.1.fam ≠ p.2.fam := fun e => by rw [cruzaNada.mpr e] at h; cases h
    refine ⟨hf,m,_,F,hF,rfl,by rw [di_celVale h],fun z => ?_,fun v => ?_⟩
    · have hs := co_cruzaCero h
      have e (b : Bool) : lleva (co_formas s fun b => if b then p.2.c else p.1.c) z b =
          s.c b false * co_val p.1.c z + s.c b true * co_val p.2.c z := by
        rw [co_formasVale s hs _ 0]
        unfold Cambio.forma afin
        obtain ⟨h1,h2⟩ := hs b
        rw [h1,h2,Fintype.sum_bool]
        simp only [if_true,Bool.false_eq_true,if_false,zero_mul,add_zero]
        ring
      rw [e,e,di_celVale h]
      exact ⟨rfl,rfl⟩
    · have e (b : Bool) : co_formas s (fun b => if b then p.2.c else p.1.c) b v =
          s.c b false * p.1.c v + s.c b true * p.2.c v := by
        unfold co_formas
        rw [Fintype.sum_bool]
        simp only [if_true,Bool.false_eq_true,if_false]
        ring
      rw [e,e,di_celVale h]
      exact ⟨rfl,rfl⟩

variable {D : Diagrama} {φ : Forma} {ρ : Fin D.q → ℕ}

/-- El enlace une la línea X de la raíz 0 con la línea Y de la raíz 1, de familias distintas. -/
def di_Cruza (φ : Forma) (ρ : Fin D.q → ℕ) (p : Raya (di_V (di_carta φ ρ)) × Raya (di_V (di_carta φ ρ)))
    (X Y : Fam) : Prop := X ≠ Y ∧ (φ = .una → ∃ l : di_L D, Y = di_famL l) ∧
  ((p.1.fam = X ∧ p.2.fam = Y ∧ di_EsEje φ ρ p.1 0 ∧ di_EsEje φ ρ p.2 1) ∨
    (p.1.fam = Y ∧ p.2.fam = X ∧ di_EsEje φ ρ p.1 1 ∧ di_EsEje φ ρ p.2 0))

/-- El cruce de dos líneas de la misma raíz es la casilla de esa raíz. -/
theorem di_vistaMisma {p : Raya (di_V (di_carta φ ρ)) × Raya (di_V (di_carta φ ρ))} {k : ℕ}
    (hk : ¬(φ = .una ∧ k = 1)) (h1 : di_EsEje φ ρ p.1 k) (h2 : di_EsEje φ ρ p.2 k)
    {C : Cara (di_V (di_carta φ ρ))} (hC : C ∈ carasCruce p) : ∃ a ∈ di_deRaiz φ k, di_EsVista φ ρ C a := by
  obtain ⟨hf,m,τ,F,hF,rfl,hq,a1,a2⟩ := di_carasCruce hC
  have e (w) (F) : di_eje φ k F w = idx F (φ.casilla k w).1 (φ.casilla k w).2 := if_neg hk
  refine di_vistaCasilla (c := (m:ℤ)+1) (by simp) (fun w => ?_) (fun w => ?_) (fun v => ?_) (fun v => ?_) hF
  · rw [(a1 _).1,h1.1,h2.1,e,e,di_celMisma hf _ _ 0 0,hq]
  · rw [(a1 _).2,h1.1,h2.1,e,e,di_celMisma hf _ _ 0 0,hq]
  · rw [(a2 v).1,h1.2,h2.2,e,e,di_celMisma hf _ _ 0 0,hq]
  · rw [(a2 v).2,h1.2,h2.2,e,e,di_celMisma hf _ _ 0 0,hq]

/-- El cruce de una línea de la raíz 0 con otra de la raíz 1. -/
theorem di_vistaCruza {p : Raya (di_V (di_carta φ ρ)) × Raya (di_V (di_carta φ ρ))} {X Y : Fam}
    (h : di_Cruza φ ρ p X Y) {C : Cara (di_V (di_carta φ ρ))} (hC : C ∈ carasCruce p) :
    ∃ a ∈ di_deCruce φ X Y, di_EsVista φ ρ C a := by
  obtain ⟨hf,m,τ,F,hF,rfl,hq,a1,a2⟩ := di_carasCruce hC
  obtain ⟨-,-,⟨rfl,rfl,h1,h2⟩ | ⟨rfl,rfl,h1,h2⟩⟩ := h
  · refine di_vistaCasilla (c := 1) (by rw [hq,one_mul]) (fun w => ?_) (fun w => ?_) (fun v => ?_)
      (fun v => ?_) hF
    · rw [(a1 _).1,h1.1,h2.1,one_mul]
    · rw [(a1 _).2,h1.1,h2.1,one_mul]
    · rw [(a2 v).1,h1.2,h2.2,one_mul]
    · rw [(a2 v).2,h1.2,h2.2,one_mul]
  · rw [di_celSim] at hq
    refine di_vistaCasilla (c := 1) (by rw [hq,one_mul]) (fun w => ?_) (fun w => ?_) (fun v => ?_)
      (fun v => ?_) hF
    · rw [(a1 _).1,h1.1,h2.1,one_mul,di_celSim]
    · rw [(a1 _).2,h1.1,h2.1,one_mul,di_celSim]
    · rw [(a2 v).1,h1.2,h2.2,one_mul,di_celSim]
    · rw [(a2 v).2,h1.2,h2.2,one_mul,di_celSim]

/-- Un enlace cuyo cruce, si lo tiene, es una raíz o uno de los de la lista `cr`. -/
def di_Cubre (φ : Forma) (ρ : Fin D.q → ℕ) (cr : List (Fam × Fam))
    (p : Raya (di_V (di_carta φ ρ)) × Raya (di_V (di_carta φ ρ))) : Prop :=
  p.1.fam = p.2.fam ∨ (∃ k < φ.raices, ¬(φ = .una ∧ k = 1) ∧ di_EsEje φ ρ p.1 k ∧ di_EsEje φ ρ p.2 k) ∨
    ∃ X Y, (X,Y) ∈ cr ∧ di_Cruza φ ρ p X Y

section Forma
variable (h : di_DeForma D φ ρ) (hv : D.Valido)
include h hv

/-- La raíz de cada extremo de un enlace: 0 o 1 si hay dos raíces como mucho. -/
theorem di_puertoRaiz (h2 : φ.raices ≤ 2) {p : Puerto} (hp : p ∈ D.Puertos) :
    ∃ k < 2, di_EsEje φ ρ (di_raya (di_carta φ ρ) p) k ∧
      (φ = .una → k = 1 → ∃ l : di_L D, (di_raya (di_carta φ ρ) p).fam = di_famL l) ∧
      (¬(φ = .una ∧ k = 1) → ∃ i, ρ i = k) := by
  rcases di_puertoEje h hv hp with ⟨i,e⟩ | ⟨l,e1,e⟩
  · have hi := h.menor i
    refine ⟨ρ i,by omega,e,fun hu hk => ?_,fun _ => ⟨i,rfl⟩⟩
    rw [hu,hk] at hi
    exact absurd hi (by decide)
  · exact ⟨1,by omega,e,fun _ _ => ⟨l,e1⟩,fun hn => absurd ⟨di_unaDe h l,rfl⟩ hn⟩

/-- Un enlace une dos líneas de la misma familia, dos de la misma raíz, o una de cada raíz. -/
theorem di_cubreTodo (h2 : φ.raices ≤ 2) (p : {p // p ∈ di_campos D}) {cr : List (Fam × Fam)}
    (hcr : ∀ X Y, di_Cruza φ ρ (di_enlace (di_carta φ ρ) p.1) X Y → (X,Y) ∈ cr) :
    di_Cubre φ ρ cr (di_enlace (di_carta φ ρ) p.1) := by
  obtain ⟨a,ha,b,hb,e,-⟩ := di_extremos (K := di_carta φ ρ) hv p
  rw [e] at hcr ⊢
  obtain ⟨k,hk,e1,u1,r1⟩ := di_puertoRaiz h hv h2 ha
  obtain ⟨l,hl,e2,u2,r2⟩ := di_puertoRaiz h hv h2 hb
  by_cases hf : (di_raya (di_carta φ ρ) a).fam = (di_raya (di_carta φ ρ) b).fam
  · exact Or.inl hf
  by_cases hkl : k = l
  · subst hkl
    by_cases hu : φ = .una ∧ k = 1
    · obtain ⟨m,hm⟩ := u1 hu.1 hu.2
      obtain ⟨m',hm'⟩ := u2 hu.1 hu.2
      exact absurd (by rw [hm,hm',(h.una hu.1).elim m m']) hf
    · obtain ⟨i,hi⟩ := r1 hu
      exact Or.inr (Or.inl ⟨k,hi ▸ h.menor i,hu,e1,e2⟩)
  · refine Or.inr (Or.inr ?_)
    rcases (show (k = 0 ∧ l = 1) ∨ (k = 1 ∧ l = 0) by omega) with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have hx : di_Cruza φ ρ (di_raya (di_carta φ ρ) a,di_raya (di_carta φ ρ) b) _ _ :=
        ⟨hf,fun hu => u2 hu rfl,Or.inl ⟨rfl,rfl,e1,e2⟩⟩
      exact ⟨_,_,hcr _ _ hx,hx⟩
    · have hx : di_Cruza φ ρ (di_raya (di_carta φ ρ) a,di_raya (di_carta φ ρ) b) _ _ :=
        ⟨fun e => hf e.symm,fun hu => u1 hu rfl,Or.inr ⟨rfl,rfl,e1,e2⟩⟩
      exact ⟨_,_,hcr _ _ hx,hx⟩

variable {T : ∀ n, Fin n → Fin n → ℝ} {ma : List (Cara Bool)}

/-- Cada cara a la vista es una de las vistas de la forma. -/
theorem di_vista {S : Finset {p // p ∈ di_campos D}} {cr : List (Fam × Fam)} {ra : List di_Vista}
    (hra : ∀ l : di_L D, di_deRango (di_famL l) ⊆ ra)
    (hcr : ∀ p ∈ S, di_Cubre φ ρ cr (di_enlace (di_carta φ ρ) p.1))
    {C : Cara (di_V (di_carta φ ρ))} (hC : (di_armazon (di_carta φ ρ) T ma).aLaVista S C) :
    ∃ a ∈ di_vistas φ cr ra, di_EsVista φ ρ C a := by
  have raiz {k : ℕ} (hk : k < φ.raices) {a : di_Vista} (ha : a ∈ di_deRaiz φ k) : a ∈ di_vistas φ cr ra :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨k,List.mem_range.mpr hk,ha⟩))
  rcases hC with hC | ⟨p,hp,hC⟩
  · rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨i,-,hC⟩ := List.mem_flatMap.mp hC
      obtain ⟨F,hF,rfl⟩ := List.mem_map.mp hC
      obtain ⟨a,ha,e⟩ := di_vistaSitio h i hF
      exact ⟨a,raiz (h.menor i) ha,e⟩
    · obtain ⟨l,-,hC⟩ := List.mem_flatMap.mp hC
      obtain ⟨a,ha,e⟩ := di_vistaRango h l hC
      exact ⟨a,List.mem_append_left _ (List.mem_append_right _ (hra l ha)),e⟩
  · rcases hcr p hp with hf | ⟨k,hk,hu,e1,e2⟩ | ⟨X,Y,hm,hx⟩
    · exact absurd hf (di_carasCruce hC).1
    · obtain ⟨a,ha,e⟩ := di_vistaMisma hu e1 e2 hC
      exact ⟨a,raiz hk ha,e⟩
    · obtain ⟨a,ha,e⟩ := di_vistaCruza hx hC
      exact ⟨a,List.mem_append_right _ (List.mem_flatMap.mpr ⟨(X,Y),hm,ha⟩),e⟩

/-- Si las vistas se juntan de dos en dos, los enlaces de S son firmes. -/
theorem di_firme {S : Finset {p // p ∈ di_campos D}} {cr : List (Fam × Fam)}
    {ra : List di_Vista} {cand : List (Fin 4 → ℤ)} (hra : ∀ l : di_L D, di_deRango (di_famL l) ⊆ ra)
    (hcr : ∀ p ∈ S, di_Cubre φ ρ cr (di_enlace (di_carta φ ρ) p.1))
    (hj : ∀ a ∈ di_vistas φ cr ra, ∀ b ∈ di_vistas φ cr ra, di_junta (di_ok φ) cand a b) :
    (di_armazon (di_carta φ ρ) T ma).Firme S := by
  intro C C' hC hC' hl
  obtain ⟨a,ha,e⟩ := di_vista h hv hra hcr hC
  obtain ⟨b,hb,e'⟩ := di_vista h hv hra hcr hC'
  obtain ⟨w,h1,h3,h4⟩ := di_usaJunta (hj a ha b hb) e e' hl
  refine ⟨di_ext φ ρ w,di_licito _,fun p => ?_,h3,h4⟩
  obtain ⟨p1,k1,p2,k2,e,-⟩ := di_extremos (K := di_carta φ ρ) hv p
  change (di_enlace (di_carta φ ρ) p.1).1.par _ ∧ (di_enlace (di_carta φ ρ) p.1).2.par _
  rw [e]
  exact ⟨di_okPar h hv h1 k1,di_okPar h hv h1 k2⟩

end Forma

variable {T : ∀ n, Fin n → Fin n → ℝ} {ma : List (Cara Bool)}

/-- Con una raíz, todos los enlaces a la vez son firmes. -/
theorem di_firmeUna (h : di_DeForma D .una ρ) (hv : D.Valido) (S : Finset {p // p ∈ di_campos D}) :
    (di_armazon (di_carta .una ρ) T ma).Firme S := by
  have hG : ∃ G, ∀ l : di_L D, di_famL l = G := by
    by_cases hl : Nonempty (di_L D)
    · obtain ⟨l⟩ := hl
      exact ⟨di_famL l,fun l' => by rw [(h.una rfl).elim l' l]⟩
    · exact ⟨.R,fun l => absurd ⟨l⟩ hl⟩
  obtain ⟨G,hG⟩ := hG
  refine di_firme h hv (cr := di_crUna G) (fun l => by rw [hG l]; exact List.Subset.refl _)
    (fun p _ => di_cubreTodo h hv (by decide) p fun X Y hx => ?_) (di_movilUna G)
  obtain ⟨l,hl⟩ := hx.2.1 rfl
  rw [hl,hG]
  cases X <;> simp [di_crUna]

/-- Con dos raíces libres, también. -/
theorem di_firmeDos (h : di_DeForma D .dos ρ) (hv : D.Valido) (S : Finset {p // p ∈ di_campos D}) :
    (di_armazon (di_carta .dos ρ) T ma).Firme S :=
  di_firme h hv (fun l => ((h.libres (by simp)).false l).elim)
    (fun p _ => di_cubreTodo h hv (by decide) p fun X Y hx => di_enCrDos X Y hx.1) di_movilDos

/-- Con dos raíces en una línea, si los enlaces de S no dan más que un cruce entre las dos. -/
theorem di_firmeLinea {F : Fam} (h : di_DeForma D (.linea F) ρ) (hv : D.Valido)
    {S : Finset {p // p ∈ di_campos D}} (X Y : Fam)
    (hS : ∀ p ∈ S, di_Cubre (.linea F) ρ [(X,Y)] (di_enlace (di_carta (.linea F) ρ) p.1)) :
    (di_armazon (di_carta (.linea F) ρ) T ma).Firme S :=
  di_firme h hv (fun l => ((h.libres (by simp)).false l).elim) hS (di_movilLinea F X Y)

/-- Un solo enlace, con dos raíces en una línea. -/
theorem di_firmeSolo {F : Fam} (h : di_DeForma D (.linea F) ρ) (hv : D.Valido)
    {S : Finset {p // p ∈ di_campos D}} (hS : S.card ≤ 1) :
    (di_armazon (di_carta (.linea F) ρ) T ma).Firme S := by
  rcases S.eq_empty_or_nonempty with rfl | ⟨p,hp⟩
  · exact di_firmeLinea h hv .R .R fun p hp => absurd hp (not_mem_empty _)
  · have u : ∀ p' ∈ S, p' = p := fun p' hp' => card_le_one.mp hS p' hp' p hp
    by_cases hx : ∃ X Y, di_Cruza (.linea F) ρ (di_enlace (di_carta (.linea F) ρ) p.1) X Y
    · obtain ⟨X,Y,hx⟩ := hx
      refine di_firmeLinea h hv X Y fun p' hp' => ?_
      rw [u p' hp']
      exact Or.inr (Or.inr ⟨X,Y,List.mem_singleton.mpr rfl,hx⟩)
    · refine di_firmeLinea h hv .R .R fun p' hp' => ?_
      rw [u p' hp']
      exact di_cubreTodo h hv (by simp [Forma.raices]) p fun X Y hx' => absurd ⟨X,Y,hx'⟩ hx

/-- Con cuatro raíces no hay enlaces. -/
theorem di_firmeCuatro {t : Bool} (h : di_DeForma D (.cuatro t) ρ) (hv : D.Valido) (hk : D.k = 0)
    (S : Finset {p // p ∈ di_campos D}) : (di_armazon (di_carta (.cuatro t) ρ) T ma).Firme S := by
  have hn : di_campos D = ∅ := card_eq_zero.mp ((di_camposCuantos D).trans hk)
  exact di_firme h hv (cr := []) (fun l => ((h.libres (by simp)).false l).elim)
    (fun p _ => absurd p.2 (eq_empty_iff_forall_not_mem.mp hn p.1)) (di_movilCuatro t)

end
end ReinasTercero
