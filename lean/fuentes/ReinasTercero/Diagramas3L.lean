import ReinasTercero.Diagramas3K

/-! # Los diagramas como armazones, 12: el exponente

El rango de las identidades más las etiquetas de las raíces da 2q. Por un lado, la carta mete las etiquetas
reales en las soluciones; por otro está la cota de rango, con uno, dos o cuatro grupos. Con el coste uno, el
exponente de n es entonces el número de etiquetas libres. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {D : Diagrama} {φ : Forma} {ρ : Fin D.q → ℕ}

/-! ## 1. A lo sumo 2q menos las etiquetas -/

/-- Las coordenadas de los sitios con etiquetas reales. -/
def di_real (K : di_Carta D) : (Fin K.d → ℝ) →ₗ[ℝ] (D.Coord → ℝ) where
  toFun := fun x a => ∑ j, ((if a.2 = 0 then K.fil a.1 j else K.col a.1 j : ℤ) : ℝ) * x j
  map_add' := fun x y => funext fun a => by simp only [Pi.add_apply,mul_add,sum_add_distrib]
  map_smul' := fun c x => funext fun a => by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_sum]
    exact sum_congr rfl fun j _ => by ring

theorem di_realSolucion {K : di_Carta D} (hK : K.Buena) (x : Fin K.d → ℝ) :
    di_real K x ∈ ct_W (Submodule.span ℝ D.Ecu) := by
  refine fo_orto fun v hv => ?_
  obtain ⟨F,i,i',hu,rfl⟩ := hv
  have e (i : Fin D.q) : fo_idx F (di_real K x (i,0)) (di_real K x (i,1)) =
      ∑ j, ((idx F (K.fil i j) (K.col i j) : ℤ) : ℝ) * x j := by
    unfold fo_idx
    simp only [di_real,LinearMap.coe_mk,AddHom.coe_mk]
    rw [mul_sum,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    rw [← fo_idx_entero]
    unfold fo_idx
    simp
    ring
  rw [fo_suma,e,e,sum_congr rfl fun j _ => by rw [hK.une F i i' hu j],sub_self]

/-- Las etiquetas reales se leen en las casillas de las dos primeras raíces. -/
theorem di_realUna (h : di_DeForma D φ ρ) {x : Fin (di_dim φ) → ℝ} (h0 : di_real (di_carta φ ρ) x = 0) :
    x = 0 := by
  have r (k : ℕ) (hk : k < φ.raices) : ∑ j, (((φ.casilla k (di_e (di_hueco φ j))).1 : ℤ) : ℝ) * x j = 0 ∧
      ∑ j, (((φ.casilla k (di_e (di_hueco φ j))).2 : ℤ) : ℝ) * x j = 0 := by
    obtain ⟨i,rfl⟩ := h.todas k hk
    exact ⟨by simpa [di_real,di_carta] using congrFun h0 (i,0),
      by simpa [di_real,di_carta] using congrFun h0 (i,1)⟩
  have h2 (f : Fin 2 → ℝ) : ∑ j, f j = f 0 + f 1 := Fin.sum_univ_two f
  have h3 (f : Fin 3 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 := Fin.sum_univ_three f
  have h4 (f : Fin 4 → ℝ) : ∑ j, f j = f 0 + f 1 + f 2 + f 3 := Fin.sum_univ_four f
  have r0 := r 0 (by cases φ <;> simp [Forma.raices])
  have e (i j : Fin 4) : di_e i j = if j = i then 1 else 0 := rfl
  rcases φ with _ | _ | F | t
  · have a := (h2 _).symm.trans r0.1
    have b := (h2 _).symm.trans r0.2
    simp only [Forma.casilla,e] at a b
    simp (decide := true) only [di_hueco,Fin.castLE] at a b
    norm_num at a b
    have k : ∀ j : Fin 2, x j = 0 := fun j => by fin_cases j <;> assumption
    exact funext k
  · have a := (h4 _).symm.trans r0.1
    have b := (h4 _).symm.trans r0.2
    have r1 := r 1 (by decide)
    have c := (h4 _).symm.trans r1.1
    have d := (h4 _).symm.trans r1.2
    simp only [Forma.casilla,e] at a b c d
    simp (decide := true) only [di_hueco,Fin.castLE] at a b c d
    norm_num at a b c d
    have k : ∀ j : Fin 4, x j = 0 := fun j => by fin_cases j <;> assumption
    exact funext k
  · have a := (h3 _).symm.trans r0.1
    have b := (h3 _).symm.trans r0.2
    have r1 := r 1 (by simp [Forma.raices])
    have c := (h3 _).symm.trans r1.1
    have d := (h3 _).symm.trans r1.2
    simp only [Forma.casilla,e] at a b c d
    simp (decide := true) only [di_hueco,Fin.castLE] at a b c d
    norm_num at a b
    rw [a,b] at c d
    have t : x (2 : Fin 3) = 0 := by
      cases F <;> simp [rumbo,Fin.ext_iff] at c d <;> assumption
    have k : ∀ j : Fin 3, x j = 0 := fun j => by fin_cases j <;> assumption
    exact funext k
  · have a := (h3 _).symm.trans r0.1
    have b := (h3 _).symm.trans r0.2
    have r1 := r 1 (by simp [Forma.raices])
    have c := (h3 _).symm.trans r1.1
    have d := (h3 _).symm.trans r1.2
    cases t <;> simp only [Forma.casilla,e] at a b c d <;>
      simp (decide := true) only [di_hueco,Fin.castLE] at a b c d <;> norm_num at a b <;> rw [a,b] at c d
    · have t : x (2 : Fin 3) = 0 := by simp [Fin.ext_iff] at c; exact c
      have k : ∀ j : Fin 3, x j = 0 := fun j => by fin_cases j <;> assumption
      exact funext k
    · have t : x (2 : Fin 3) = 0 := by simp [Fin.ext_iff] at d; exact d
      have k : ∀ j : Fin 3, x j = 0 := fun j => by fin_cases j <;> assumption
      exact funext k

/-- El rango es a lo sumo 2q menos el número de etiquetas de las raíces. -/
theorem di_rangoCota (h : di_DeForma D φ ρ) : D.rango + di_dim φ ≤ 2 * D.q := by
  let L : (Fin (di_dim φ) → ℝ) →ₗ[ℝ] ct_W (Submodule.span ℝ D.Ecu) :=
    (di_real (di_carta φ ρ)).codRestrict _ (di_realSolucion (di_cartaBuena h))
  have hi : Function.Injective L := by
    rw [injective_iff_map_eq_zero]
    exact fun x hx => di_realUna h (congrArg Subtype.val hx)
  have a := LinearMap.finrank_le_finrank_of_injective hi
  have b := ct_W_dim (Submodule.span ℝ D.Ecu)
  have c : Fintype.card D.Coord = 2 * D.q := by
    simp only [Coord,Fintype.card_prod,Fintype.card_fin]
    ring
  rw [Module.finrank_fintype_fun_eq_card,Fintype.card_fin] at a
  rw [c] at b
  unfold Diagrama.rango
  omega

/-! ## 2. Al menos 2q menos las etiquetas -/

/-- Dos raíces distintas están en casillas distintas cuando sólo se mueve la tercera coordenada. -/
theorem di_separa (φ : Forma) (k l : ℕ) (hk : k < φ.raices) (hl : l < φ.raices) (hkl : k ≠ l) :
    φ.casilla k (di_e 2) ≠ φ.casilla l (di_e 2) := by
  rcases φ with _ | _ | (_ | _ | _ | _) | (_ | _) <;> simp only [Forma.raices] at hk hl <;>
    interval_cases k <;> interval_cases l <;> first
      | exact absurd rfl hkl
      | decide

/-- Con las raíces en k y l distintas, los sitios no son del mismo grupo. -/
theorem di_noMismo (h : di_DeForma D φ ρ) {i j : Fin D.q} (hij : ρ i ≠ ρ j) : ¬ D.Mismo i j := by
  intro hm
  have := fo_cumple_mismo ((h.cumple _).mpr ⟨di_e 2,fun _ => rfl⟩) hm
  exact di_separa φ _ _ (h.menor i) (h.menor j) hij this

theorem di_mu (b : ℕ) : 0 ≤ ReinasPF.mu20 b := by rcases b with _ | _ | _ | _ | m <;> simp [ReinasPF.mu20]

/-- El rango es exactamente 2q menos el número de etiquetas de las raíces. -/
theorem di_rangoBien (h : di_DeForma D φ ρ) (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hq : 0 < D.q) :
    D.rango + di_dim φ = 2 * D.q := by
  have hs := di_rangoCota h
  have hi : 2 * ((D.q:ℤ) - D.p) ≤ D.rango := rangoInterno D
  have hdos : 2 ≤ di_dim φ := by cases φ <;> simp [di_dim]
  -- con más de un grupo hay más de una raíz
  have una (s t : Fin D.q) (hu : φ = .una) : ρ s = ρ t := by
    have a := h.menor s
    have b := h.menor t
    rw [hu] at a b
    simp only [Forma.raices] at a b
    omega
  rcases fo_numero hv hc h1 hq with hp | hp | hp
  · rw [hp] at hi; omega
  · obtain ⟨s,t,hn,hcub⟩ := fo_mitades hq hp
    rw [hp] at hi
    -- dos casillas cualesquiera, una por grupo, si no hay enlace entre ellos
    let pos : ℤ × ℤ → Fin D.q → ℤ × ℤ := fun z i => if D.Mismo s i then (0,0) else z
    have ps (z) : pos z s = (0,0) := if_pos (mismo_refl D s)
    have pt (z) : pos z t = z := if_neg hn
    have cum (z : ℤ × ℤ) (hz : ∀ F, fo_E D F s t → idx F 0 0 = idx F z.1 z.2) : Cumple D (pos z) := by
      rw [fo_cumpleDos hcub]
      refine ⟨fun i hi => by rw [ps]; exact if_pos hi,fun i hi => ?_,fun F hF => by rw [ps,pt]; exact hz F hF⟩
      rw [pt]
      exact if_neg fun hs => hn (mismo_trans hs (mismo_symm hi))
    by_cases hE : ∃ F, fo_E D F s t
    · obtain ⟨F,hF⟩ := hE
      -- hay enlace: el rango gana uno
      have r3 : 2 * (D.q:ℤ) - 3 ≤ D.rango := by
        obtain ⟨i,j,hu,hi,hj⟩ := fo_cruza hv hn hcub hF
        have hR := ReinasCoste.rango D hv hc
        have hb : 0 < D.b (D.clase s) := by
          rw [cb_b]
          exact card_pos.mpr ⟨F,mem_filter.mpr ⟨mem_univ _,i,(mem_clase D s i).mpr hi,j,
            fun h => hn (mismo_trans ((mem_clase D s j).mp h) (mismo_symm hj)),hu⟩⟩
        have hm : 0 < ReinasPF.mu20 (D.b (D.clase s)) := by
          rcases hh : D.b (D.clase s) with _ | _ | _ | _ | m <;> rw [hh] at hb <;> simp [ReinasPF.mu20] at hb ⊢
        have hg := single_le_sum (f := fun g => ReinasPF.mu20 (D.b g)) (fun g _ => di_mu (D.b g))
          (mem_image_of_mem D.clase (mem_univ s))
        rw [hp] at hR
        change ReinasPF.mu20 (D.b (D.clase s)) ≤ ∑ g ∈ D.grupos, ReinasPF.mu20 (D.b g) at hg
        push_cast at hR
        omega
      have hc3 : di_dim φ ≠ 2 := by
        intro hd
        have hu : φ = .una := by cases φ <;> simp [di_dim] at hd ⊢
        obtain ⟨x,hx⟩ := (h.cumple _).mp (cum (rumbo F) fun G hG => by
          obtain rfl := fo_E_unica hn hF hG
          cases F <;> rfl)
        have e := (hx s).trans ((congrArg (fun k => φ.casilla k x) (una s t hu)).trans (hx t).symm)
        rw [ps,pt] at e
        revert e
        cases F <;> decide
      omega
    · -- sin enlace, cuatro etiquetas
      have hd : di_dim φ = 4 := by
        obtain ⟨x,hx⟩ := (h.cumple _).mp (cum (1,2) fun F hF => absurd ⟨F,hF⟩ hE)
        have es := (ps (1,2)).symm.trans (hx s)
        have et := (pt (1,2)).symm.trans (hx t)
        have ms := h.menor s
        have mt := h.menor t
        rcases φ with _ | _ | F | t'
        · exact absurd (es.trans ((congrArg (fun k => Forma.una.casilla k x) (una s t rfl)).trans et.symm))
            (by decide)
        · rfl
        · exfalso
          simp only [Forma.raices] at ms mt
          generalize ρ s = k at es ms
          generalize ρ t = l at et mt
          interval_cases k <;> interval_cases l <;> cases F <;>
            simp only [Forma.casilla,rumbo,Prod.mk.injEq] at es et <;> omega
        · exfalso
          obtain ⟨a,ha⟩ := h.todas 0 (by simp [Forma.raices])
          obtain ⟨b,hb⟩ := h.todas 1 (by simp [Forma.raices])
          obtain ⟨c,hc'⟩ := h.todas 2 (by simp [Forma.raices])
          have nab := di_noMismo h (i := a) (j := b) (by omega)
          have nac := di_noMismo h (i := a) (j := c) (by omega)
          have nbc := di_noMismo h (i := b) (j := c) (by omega)
          rcases hcub a with ka | ka <;> rcases hcub b with kb | kb <;> rcases hcub c with kc | kc <;> first
            | exact nab (mismo_trans (mismo_symm ka) kb)
            | exact nac (mismo_trans (mismo_symm ka) kc)
            | exact nbc (mismo_trans (mismo_symm kb) kc)
      omega
  · obtain ⟨hf,hm,hk,hq4,hg⟩ := fo_cuatro hv hc h1 hp
    have hr : D.rango = 5 := by
      have hx := (xb_xd_none hm).1
      unfold Diagrama.coste at h1
      omega
    have hd : di_dim φ ≠ 2 := by
      intro hd
      have hu : φ = .una := by cases φ <;> simp [di_dim] at hd ⊢
      obtain ⟨t,ρ',r1,r2,r3⟩ := fo_vertices (fo_red hq4 hg) hq4
      obtain ⟨i,hi⟩ := r2 0 (by decide)
      obtain ⟨j,hj⟩ := r2 1 (by decide)
      have hcu := (r3 _).mpr ⟨di_e 2,fun _ => rfl⟩
      obtain ⟨x,hx⟩ := (h.cumple _).mp hcu
      have e := (hx i).trans ((congrArg (fun k => φ.casilla k x) (una i j hu)).trans (hx j).symm)
      rw [hi,hj] at e
      exact di_separa (.cuatro t) 0 1 (by simp [Forma.raices]) (by simp [Forma.raices]) (by decide) e
    omega

/-! ## 3. El exponente y las etiquetas libres -/

/-- Con coste uno, q + k y la marca suman las etiquetas libres más uno. -/
theorem di_exponente (h : di_DeForma D φ ρ) (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hq : 0 < D.q) :
    D.q + D.k + (if D.marca.isSome then 1 else 0) = Fintype.card (di_V (di_carta φ ρ)) + 1 := by
  have hr := di_rangoBien h hv hc h1 hq
  have hx := xb_xd D
  have e : Fintype.card (di_V (di_carta φ ρ)) = di_dim φ + (D.f + D.xd) := by
    rw [Fintype.card_sum,Fintype.card_fin,di_cuantas]; rfl
  rw [e]
  unfold Diagrama.coste at h1
  split_ifs at hx ⊢ <;> omega

/-- Lo que da la ley de la forma. -/
theorem di_deForma (hF : LeyForma) (hv : D.Valido) (hc : D.Conexo) (h1 : D.coste = 1) (hq : 0 < D.q) :
    ∃ (φ : Forma) (ρ : Fin D.q → ℕ), di_DeForma D φ ρ ∧ ((∃ t, φ = .cuatro t) → D.k = 0) ∧
      ((∃ F, φ = .linea F) → D.k = 2 → D.q = 2 ∧ D.m = 0 ∧ ∀ i < 2, (D.dirs i).card = 3) ∧
        (φ ≠ .una → D.marca = none) := by
  obtain ⟨φ,ρ,a1,a2,a3,a4,a5,a6,a7⟩ := hF D hv hc h1 hq
  have hx := xb_xd D
  refine ⟨φ,ρ,⟨a1,a2,a3,fun hu => ?_,fun hu => ?_⟩,a6,a7,fun hu => (a4 hu).2⟩
  · rw [← Fintype.card_eq_zero_iff,di_cuantas,(a4 hu).1,(xb_xd_none (a4 hu).2).2]
  · rw [← Fintype.card_le_one_iff_subsingleton,di_cuantas]
    have := a5 hu
    split_ifs at hx this <;> omega

end
end ReinasTercero
