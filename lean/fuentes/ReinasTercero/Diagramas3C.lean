import ReinasTercero.Diagramas3B

/-! # Los diagramas como armazones, 3: el valor como suma en etiquetas libres -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {D : Diagrama} {K : di_Carta D} {n : ℕ} {T : ∀ n, Fin n → Fin n → ℝ} {dd : Fam × ℤ → Fam × ℤ → ℝ}

/-! ## 1. Las configuraciones que cumplen las identidades son los puntos de la región -/

/-- Las configuraciones de la suma. -/
def di_todas (D : Diagrama) (T : ∀ n, Fin n → Fin n → ℝ) (dd : Fam × ℤ → Fam × ℤ → ℝ) (n : ℕ) :
    Finset (di_Conf D n) :=
  univ ×ˢ (Fintype.piFinset (fun κ : Fin D.m => lineasFis n (D.fam κ)) ×ˢ D.lineasMarca (di_tab T dd n))

theorem di_enTodas {c : di_Conf D n} : c ∈ di_todas D T dd n ↔
    (∀ κ : Fin D.m, c.2.1 κ ∈ lineasFis n (D.fam κ)) ∧ c.2.2 ∈ D.lineasMarca (di_tab T dd n) := by
  unfold di_todas
  rw [mem_product,mem_product,Fintype.mem_piFinset]
  exact ⟨fun h => h.2,fun h => ⟨mem_univ _,h⟩⟩

section Punto
variable (hv : D.Valido) (hK : K.Buena)
include hv hK

/-- Un punto de la región da una configuración que cumple las identidades. -/
theorem di_confBien (hn : 0 < n) {x : di_V K → ℤ} (h1 : ∀ i, di_enTablero n (K.cas i (di_base K x)))
    (h2 : ∀ l : di_L D, x (.inr l) ∈ lineasFis n (di_famL l)) :
    di_conf K hn x ∈ di_todas D T dd n ∧ di_cumple T dd (di_conf K hn x) := by
  refine ⟨di_enTodas.mpr ⟨fun κ => di_nudoDentro hv h1 h2 κ,?_⟩,fun p hp ht => ?_⟩
  · unfold Diagrama.lineasMarca
    change co_val (di_marca K) x ∈ _
    cases hm : D.marca with
    | some F =>
      have := di_puertoDentro hv h1 h2 (p := .marca) ((marca_mem D).mpr (by rw [hm]; rfl))
      rw [di_puertoMarca] at this
      simpa [famP,hm] using this
    | none =>
      have hp : Puerto.marca ∉ D.Puertos := by rw [marca_mem,hm]; simp
      rw [di_marcaFija K (v_fuera hv hp).2,(v_fuera hv hp).1]
      exact mem_singleton.mpr (di_ceroVale K x)
  · rw [di_confLinea K hn h1,di_confLinea K hn h1]
    unfold di_raya Raya.en
    rw [di_igual hv hK hp ht,(v_ident hv hp ht).1]

/-- Dos puntos con la misma configuración son el mismo. -/
theorem di_confUna (hn : 0 < n) {x x' : di_V K → ℤ} (h1 : ∀ i, di_enTablero n (K.cas i (di_base K x)))
    (h1' : ∀ i, di_enTablero n (K.cas i (di_base K x'))) (h : di_conf K hn x = di_conf K hn x') : x = x' := by
  have e1 := congrFun (congrArg Prod.fst h)
  have e2 := congrFun (congrArg (fun c => c.2.1) h)
  have e3 := congrArg (fun c : di_Conf D n => c.2.2) h
  have b : di_base K x = di_base K x' := hK.unica _ _ fun i => by
    have a := e1 i
    unfold di_conf at a
    rw [Prod.mk.injEq] at a
    have a1 := congrArg (fun a : Fin n => ((a:ℕ):ℤ)) a.1
    have a2 := congrArg (fun a : Fin n => ((a:ℕ):ℤ)) a.2
    dsimp only at a1 a2
    rw [di_dedoVale hn (h1 i).1,di_dedoVale hn (h1' i).1] at a1
    rw [di_dedoVale hn (h1 i).2,di_dedoVale hn (h1' i).2] at a2
    exact Prod.ext a1 a2
  funext v
  rcases v with j | ⟨κ | u,hl⟩
  · exact congrFun b j
  · have := e2 κ
    change co_val (di_nudo K κ) x = co_val (di_nudo K κ) x' at this
    rwa [di_nudo,dif_pos hl,di_solaVale,di_solaVale] at this
  · change co_val (di_marca K) x = co_val (di_marca K) x' at e3
    have hl' : di_libre D (.inr ()) := hl
    rwa [di_marca,dif_pos hl',di_solaVale,di_solaVale] at e3

/-- Toda configuración que cumple las identidades viene de un punto. -/
theorem di_confTodas (hn : 0 < n) {c : di_Conf D n} (h1 : c ∈ di_todas D T dd n) (h2 : di_cumple T dd c) :
    ∃ x : di_V K → ℤ, (∀ i, di_enTablero n (K.cas i (di_base K x))) ∧
      (∀ l : di_L D, x (.inr l) ∈ lineasFis n (di_famL l)) ∧ di_conf K hn x = c := by
  obtain ⟨pos,lam,mu⟩ := c
  obtain ⟨hl,hm⟩ := di_enTodas.mp h1
  dsimp only at hl hm
  let pz : Fin D.q → ℤ × ℤ := fun i => (((pos i).1:ℤ),((pos i).2:ℤ))
  -- la línea de un sitio y la de un nudo en la configuración
  have ls (i : Fin D.q) (F : Fam) : D.lineaP (di_tab T dd n) pos lam mu (.sitio i F) =
      (F,idx F (pz i).1 (pz i).2) := dif_pos i.isLt
  have ln (κ : Fin D.m) (t : ℕ) : D.lineaP (di_tab T dd n) pos lam mu (.nudo κ t) = (D.fam κ,lam κ) :=
    dif_pos κ.isLt
  have hc : Cumple D pz := by
    intro F i i' hu
    obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := hu
    have k1 := h2 (.sitio i F) ((sitio_mem D i F).mpr ⟨a1,a3⟩) a5
    have k2 := h2 (.sitio i' F) ((sitio_mem D i' F).mpr ⟨a2,a4⟩) a6
    dsimp only at k1 k2
    rw [ls] at k1 k2
    rcases a7 with a7 | ⟨κ,t,t',a7,a8⟩
    · rw [a7,ls] at k1
      exact (Prod.mk.inj k1).2
    · have hκ : κ < D.m := ((nudo_mem D κ t).mp (a7 ▸ (v_par hv ((sitio_mem D i F).mpr ⟨a1,a3⟩)).1)).1
      rw [a7,ln ⟨κ,hκ⟩ t] at k1
      rw [a8,ln ⟨κ,hκ⟩ t'] at k2
      exact (Prod.mk.inj (k1.trans k2.symm)).2
  obtain ⟨y,hy⟩ := hK.llega pz hc
  let x : di_V K → ℤ := Sum.elim y fun l => match l.1 with
    | .inl κ => lam κ
    | .inr _ => mu
  have hb : di_base K x = y := rfl
  have ht (i : Fin D.q) : di_enTablero n (K.cas i (di_base K x)) := by
    rw [hb,← hy i]
    have a := (pos i).1.isLt
    have b := (pos i).2.isLt
    unfold di_enTablero
    simp only [pz]
    omega
  have en (κ : Fin D.m) : co_val (di_nudo K κ) x = lam κ := by
    by_cases h : di_libre D (.inl κ)
    · rw [di_nudo,dif_pos h,di_solaVale]; rfl
    · obtain ⟨i,t,a1,a2,a3,a4⟩ := di_nudoPegado K hv h
      have k := h2 (.sitio i (D.fam κ)) ((sitio_mem D i _).mpr ⟨i.isLt,a1⟩) a2
      dsimp only at k
      rw [a3,ls,ln κ t] at k
      rw [a4,di_linVale,hb,← hy i]
      exact (Prod.mk.inj k).2
  have em : co_val (di_marca K) x = mu := by
    by_cases h : di_libre D (.inr ())
    · rw [di_marca,dif_pos h,di_solaVale]; rfl
    by_cases hp : Puerto.marca ∈ D.Puertos
    · have hi : D.tipo .marca = .identidad := by
        cases e : D.tipo .marca with
        | identidad => rfl
        | campo => exact absurd ⟨(marca_mem D).mp hp,e⟩ h
      have k := h2 .marca hp hi
      obtain ⟨b1,-,b2,-⟩ := v_par hv hp
      rw [di_marcaFija K hi]
      change (D.marca.getD .R,mu) = _ at k
      dsimp only at k
      cases e : D.par .marca with
      | marca => exact absurd e b2
      | sitio i F =>
        rw [e] at k b1
        have hi := ((sitio_mem D i F).mp b1).1
        rw [ls ⟨i,hi⟩ F] at k
        rw [di_pieSitio K ⟨i,hi⟩ F,di_linVale,hb,← hy]
        exact (Prod.mk.inj k).2.symm
      | nudo κ t =>
        rw [e] at k b1
        have hκ := ((nudo_mem D κ t).mp b1).1
        rw [ln ⟨κ,hκ⟩ t] at k
        have : di_pie K (.nudo κ t) = di_nudo K ⟨κ,hκ⟩ := dif_pos hκ
        rw [this,en]
        exact (Prod.mk.inj k).2.symm
    · rw [di_marcaFija K (v_fuera hv hp).2,(v_fuera hv hp).1]
      have hn : D.marca = none := by
        rw [marca_mem] at hp
        exact Option.not_isSome_iff_eq_none.mp hp
      unfold Diagrama.lineasMarca at hm
      rw [hn] at hm
      exact (di_ceroVale K x).trans (mem_singleton.mp hm).symm
  refine ⟨x,ht,fun l => ?_,Prod.ext (funext fun i => ?_) (Prod.ext (funext en) em)⟩
  · rcases l with ⟨κ | u,hl'⟩
    · exact hl κ
    · obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp hl'.1
      unfold Diagrama.lineasMarca at hm
      rw [hF] at hm
      change mu ∈ lineasFis n (D.marca.getD .R)
      rw [hF]
      exact hm
  · have t1 := di_dedoVale hn (ht i).1
    have t2 := di_dedoVale hn (ht i).2
    refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
    · have : (((di_dedo hn (K.cas i (di_base K x)).1:ℕ)):ℤ) = (((pos i).1:ℕ):ℤ) := by
        rw [t1,hb,← hy i]
      exact_mod_cast this
    · have : (((di_dedo hn (K.cas i (di_base K x)).2:ℕ)):ℤ) = (((pos i).2:ℕ):ℤ) := by
        rw [t2,hb,← hy i]
      exact_mod_cast this

/-- La suma en las configuraciones, para una función que se anula si falla una identidad, es la suma en los
puntos de la región. -/
theorem di_suma (hn : 0 < n) (ma : List (Cara Bool)) (Φ : di_Conf D n → ℝ)
    (hΦ : ∀ c, Φ c ≠ 0 → di_cumple T dd c) : ∑ c ∈ di_todas D T dd n, Φ c =
      ∑ x ∈ cajaT (di_V K) 2 n, if (di_red K ma).dentro n x then Φ (di_conf K hn x) else 0 := by
  rw [← sum_filter,← sum_filter_of_ne (p := di_cumple T dd) fun c _ h => hΦ c h]
  symm
  refine sum_nbij (di_conf K hn) (fun x hx => ?_) (fun x hx x' hx' h => ?_) (fun c hc => ?_) fun _ _ => rfl
  · obtain ⟨h1,h2⟩ := (di_dentro K ma x).mp (mem_filter.mp hx).2
    exact mem_filter.mpr (di_confBien hv hK hn h1 h2)
  · exact di_confUna hv hK hn ((di_dentro K ma x).mp (mem_filter.mp hx).2).1
      ((di_dentro K ma x').mp (mem_filter.mp hx').2).1 h
  · obtain ⟨h1,h2⟩ := mem_filter.mp (mem_coe.mp hc)
    obtain ⟨x,a,b,e⟩ := di_confTodas hv hK hn h1 h2
    refine ⟨x,mem_coe.mpr (mem_filter.mpr ⟨enCajaT.mpr fun v => ?_,(di_dentro K ma x).mpr ⟨a,b⟩⟩),e⟩
    rcases v with j | l
    · exact mem_Icc.mpr (abs_le.mp (hK.caja n (di_base K x) a j))
    · exact cajaLinea hn _ (b l)

end Punto

end
end ReinasTercero
