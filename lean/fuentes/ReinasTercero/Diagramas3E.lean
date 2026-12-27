import ReinasTercero.Diagramas3D

/-! # Los diagramas como armazones, 5: el armazón está bien formado

Todo sale de la carta menos una cosa: que los dos extremos de cada enlace se pueden llevar cualquier número par,
que se comprueba aparte para cada forma. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {D : Diagrama} {K : di_Carta D} {T : ∀ n, Fin n → Fin n → ℝ} {ma : List (Cara Bool)}

/-! ## 1. Cada puerto es la línea de un sitio o una etiqueta libre -/

theorem di_clase (hv : D.Valido) {p : Puerto} (hp : p ∈ D.Puertos) :
    (∃ i F, di_raya K p = ⟨F,di_lin K i F⟩) ∨ ∃ l : di_L D, di_raya K p = ⟨di_famL l,di_sola K l⟩ := by
  have pie {p : Puerto} (hp : p ∈ D.Puertos) (hm : p ≠ .marca) :
      (∃ i F, (⟨D.famP p,di_pie K p⟩ : Raya (di_V K)) = ⟨F,di_lin K i F⟩) ∨
        ∃ l : di_L D, (⟨D.famP p,di_pie K p⟩ : Raya (di_V K)) = ⟨di_famL l,di_sola K l⟩ := by
    cases p with
    | sitio i F =>
      have hi := ((sitio_mem D i F).mp hp).1
      exact Or.inl ⟨⟨i,hi⟩,F,by rw [di_pieSitio K ⟨i,hi⟩ F]; rfl⟩
    | nudo κ t =>
      have hκ := ((nudo_mem D κ t).mp hp).1
      have e : di_pie K (.nudo κ t) = di_nudo K ⟨κ,hκ⟩ := dif_pos hκ
      by_cases h : di_libre D (.inl ⟨κ,hκ⟩)
      · exact Or.inr ⟨⟨_,h⟩,by rw [e,di_nudo,dif_pos h]; rfl⟩
      · obtain ⟨i,-,-,-,-,e'⟩ := di_nudoPegado K hv h
        exact Or.inl ⟨i,D.fam κ,by rw [e,e']; rfl⟩
    | marca => exact absurd rfl hm
  unfold di_raya
  by_cases hm : p = .marca
  · subst hm
    rw [di_puertoMarca]
    by_cases h : di_libre D (.inr ())
    · exact Or.inr ⟨⟨_,h⟩,by rw [di_marca,dif_pos h]; rfl⟩
    · have ht : D.tipo .marca = .identidad := by
        cases e : D.tipo .marca with
        | identidad => rfl
        | campo => exact absurd ⟨(marca_mem D).mp hp,e⟩ h
      obtain ⟨a,-,b,-⟩ := v_par hv hp
      rw [di_marcaFija K ht,← (v_ident hv hp ht).1]
      exact pie a b
  · have e : di_puerto K p = di_pie K p := if_neg hm
    rw [e]
    exact pie hp hm

/-- Los dos extremos de un enlace son puertos del diagrama. -/
theorem di_extremos (hv : D.Valido) (p : {p // p ∈ di_campos D}) : ∃ a ∈ D.Puertos, ∃ b ∈ D.Puertos,
    di_enlace K p.1 = (di_raya K a,di_raya K b) ∧ ((a = p.1 ∧ b = D.par p.1) ∨ (a = D.par p.1 ∧ b = p.1)) := by
  have hp := (di_enCampos p.2).1
  have hq := (v_par hv hp).1
  unfold di_enlace
  split_ifs
  · exact ⟨_,hq,_,hp,rfl,Or.inr ⟨rfl,rfl⟩⟩
  · exact ⟨_,hp,_,hq,rfl,Or.inl ⟨rfl,rfl⟩⟩

/-! ## 2. El desplazamiento en bloque -/

theorem di_sigue (F : Fam) (a b : ℤ) : a * sigue F 1 0 + b * sigue F 0 1 = sigue F a b := by
  cases F <;> simp only [sigue] <;> ring

theorem di_casLineal (i : Fin D.q) (a b : ℤ) (y z : Fin K.d → ℤ) : K.cas i (fun j => a * y j + b * z j) =
    (a * (K.cas i y).1 + b * (K.cas i z).1,a * (K.cas i y).2 + b * (K.cas i z).2) := by
  unfold di_Carta.cas
  refine Prod.ext ?_ ?_ <;> dsimp only <;> rw [mul_sum,mul_sum,← sum_add_distrib] <;>
    exact sum_congr rfl fun j _ => by ring

section Bloque
variable (hK : K.Buena) (a b : ℤ)
include hK

theorem di_bloqueCas (i : Fin D.q) : K.cas i (di_base K ((di_armazon K T ma).bloque a b)) = (a,b) := by
  have e : di_base K ((di_armazon K T ma).bloque a b) = fun j => a * K.sube j + b * K.corre j := rfl
  rw [e,di_casLineal,(hK.bloque i).1,(hK.bloque i).2]
  simp

theorem di_bloqueSitio (i : Fin D.q) (t : Bool) :
    lleva (di_sitio K i) ((di_armazon K T ma).bloque a b) t = if t then b else a := by
  rw [di_sitioVale,di_bloqueCas hK]

theorem di_bloqueLibre (l : di_L D) : (di_armazon K T ma).bloque a b (.inr l) = sigue (di_famL l) a b :=
  di_sigue _ a b

theorem di_bloqueRaya (hv : D.Valido) {p : Puerto} (hp : p ∈ D.Puertos) :
    co_val (di_raya K p).c ((di_armazon K T ma).bloque a b) = sigue (di_raya K p).fam a b := by
  rcases di_clase hv (K := K) hp with ⟨i,F,e⟩ | ⟨l,e⟩
  · rw [e]
    change co_val (di_lin K i F) _ = sigue F a b
    rw [di_linVale,di_bloqueCas hK]
    cases F <;> rfl
  · rw [e]
    exact (di_solaVale K l _).trans (di_bloqueLibre hK a b l)

end Bloque

/-! ## 3. Caras y muros quietos en bloque -/

/-- Las cuatro caras de una casilla se dejan quietas en bloque. -/
theorem di_quietaCaras {C : Cara Bool} (hC : C ∈ (redCasilla []).caras) :
    ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.sube (fun t => if t then b else a) = 0 := by
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl
  · exact ⟨0,by simp,0,by simp,by simp [Cara.sube]⟩
  · exact ⟨2,by simp,0,by simp,by simp [Cara.sube]⟩
  · exact ⟨0,by simp,0,by simp,by simp [Cara.sube]⟩
  · exact ⟨0,by simp,2,by simp,by simp [Cara.sube]⟩

/-- Los seis muros, también. -/
theorem di_quietaMuros {C : Cara Bool} (hC : C ∈ (redCasilla []).muros) :
    (∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.sube (fun t => if t then b else a) = 0) ∧ C.c ≠ 0 := by
  have no {c : Bool → ℤ} (h : c false = 1) : c ≠ 0 := fun e => by rw [e] at h; simp at h
  simp only [redCasilla,List.mem_cons,List.not_mem_nil,or_false] at hC
  rcases hC with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨⟨0,by simp,0,by simp,by simp [Cara.sube]⟩,no (by simp)⟩
  · exact ⟨⟨2,by simp,0,by simp,by simp [Cara.sube]⟩,no (by simp)⟩
  · exact ⟨⟨0,by simp,2,by simp,by simp [Cara.sube]⟩,no (by simp)⟩
  · exact ⟨⟨2,by simp,0,by simp,by simp [Cara.sube]⟩,no (by simp)⟩
  · exact ⟨⟨0,by simp,0,by simp,by simp [Cara.sube]⟩,no (by simp)⟩
  · exact ⟨⟨2,by simp,2,by simp,by simp [Cara.sube]⟩,no (by simp)⟩

theorem di_rangoSube {V : Type} [Fintype V] (v : V) (k a b : ℤ) (s : V → ℤ) :
    (⟨Pi.single v k,a,b⟩ : Cara V).sube s = k * s v + 2*a := by
  simp [Cara.sube,Pi.single_apply]

/-- Las dos caras del rango de una etiqueta se dejan quietas en bloque. -/
theorem di_quietaRango {V : Type} [Fintype V] {F : Fam} {v : V} {C : Cara V} (hC : C ∈ rangoCaras F v)
    (z : ℤ → ℤ → V → ℤ) (hz : ∀ a b, z a b v = sigue F a b) :
    ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.sube (z a b) = 0 := by
  cases F <;> simp only [rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hC <;> rcases hC with rfl | rfl
  · exact ⟨0,by simp,0,by simp,by rw [di_rangoSube,hz]; simp [sigue]⟩
  · exact ⟨2,by simp,0,by simp,by rw [di_rangoSube,hz]; simp [sigue]⟩
  · exact ⟨0,by simp,0,by simp,by rw [di_rangoSube,hz]; simp [sigue]⟩
  · exact ⟨0,by simp,2,by simp,by rw [di_rangoSube,hz]; simp [sigue]⟩
  · exact ⟨0,by simp,2,by simp,by rw [di_rangoSube,hz]; simp [sigue]⟩
  · exact ⟨2,by simp,0,by simp,by rw [di_rangoSube,hz]; simp [sigue]⟩
  · exact ⟨0,by simp,0,by simp,by rw [di_rangoSube,hz]; simp [sigue]⟩
  · exact ⟨2,by simp,2,by simp,by rw [di_rangoSube,hz]; simp [sigue]⟩

/-! ## 4. Bien formado -/

/-- Los dos extremos de cada enlace se pueden llevar cualquier número par, moviendo un número par todas las
rayas oblicuas, o son la misma raya. -/
def di_Alcanza (A : Armazon) : Prop := ∀ i, (A.enlace i).1 = (A.enlace i).2 ∨ ∀ u v, ∃ s, A.red.licito s ∧
  (∀ j, (A.enlace j).1.par s ∧ (A.enlace j).2.par s) ∧
    co_val (A.enlace i).1.c s = 2*u ∧ co_val (A.enlace i).2.c s = 2*v

theorem di_licito (s : di_V K → ℤ) : (di_red K ma).licito s := fun π hπ => by cases hπ

theorem di_bien (hv : D.Valido) (hK : K.Buena) (hma : ∀ W ∈ ma, W.c ≠ 0)
    (hR : Regular (redCasilla ma) (tablaZ T)) (hA : di_Alcanza (di_armazon K T ma)) :
    (di_armazon K T ma).Bien where
  caja := fun n x hn hx => by
    obtain ⟨a,b⟩ := (di_dentro K ma x).mp hx
    intro v
    rcases v with j | l
    · exact hK.caja n (di_base K x) a j
    · exact abs_le.mpr (mem_Icc.mp (cajaLinea hn _ (b l)))
  regular := co_regularProd univ fun i _ => hR.trae (R' := di_red K ma) (di_sitio K i) (fun n y hy => by
      have h := ((di_dentro K ma y).mp hy).1 i
      rw [dentroCasilla,di_sitioVale,di_sitioVale]
      exact h) (fun s _ π hπ => by cases hπ)
    (fun W hW => List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨W,hW,rfl⟩⟩)
    fun W hW => List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨W,hW,rfl⟩⟩
  rango := fun n x _ hx p => by
    obtain ⟨a,b⟩ := (di_dentro K ma x).mp hx
    obtain ⟨p1,h1,p2,h2,e,-⟩ := di_extremos (K := K) hv p
    change co_val (di_enlace K p.1).1.c x ∈ lineasFis n (di_enlace K p.1).1.fam ∧
      co_val (di_enlace K p.1).2.c x ∈ lineasFis n (di_enlace K p.1).2.fam
    rw [e]
    exact ⟨di_puertoDentro hv a b h1,di_puertoDentro hv a b h2⟩
  rayas := fun p a b => by
    obtain ⟨p1,h1,p2,h2,e,-⟩ := di_extremos (K := K) hv p
    change co_val (di_enlace K p.1).1.c _ = sigue (di_enlace K p.1).1.fam a b ∧
      co_val (di_enlace K p.1).2.c _ = sigue (di_enlace K p.1).2.fam a b
    rw [e]
    exact ⟨di_bloqueRaya hK a b hv h1,di_bloqueRaya hK a b hv h2⟩
  licito := fun a _ b _ => di_licito _
  caras := fun C hC => by
    rcases List.mem_append.mp hC with hC | hC
    · obtain ⟨i,-,hC⟩ := List.mem_flatMap.mp hC
      obtain ⟨C',hC',rfl⟩ := List.mem_map.mp hC
      obtain ⟨a,ha,b,hb,e⟩ := di_quietaCaras hC'
      refine ⟨a,ha,b,hb,?_⟩
      rw [Cara.traeSube,show lleva (di_sitio K i) ((di_armazon K T ma).bloque a b) =
        fun t => if t then b else a from funext fun t => di_bloqueSitio hK a b i t]
      exact e
    · obtain ⟨l,-,hC⟩ := List.mem_flatMap.mp hC
      exact di_quietaRango hC _ fun a b => di_bloqueLibre hK a b l
  muros := fun W hW => by
    obtain ⟨i,-,hW⟩ := List.mem_flatMap.mp hW
    obtain ⟨W',hW',rfl⟩ := List.mem_map.mp hW
    obtain ⟨⟨a,ha,b,hb,e⟩,-⟩ := di_quietaMuros hW'
    refine ⟨a,ha,b,hb,?_⟩
    rw [Cara.traeSube,show lleva (di_sitio K i) ((di_armazon K T ma).bloque a b) =
      fun t => if t then b else a from funext fun t => di_bloqueSitio hK a b i t]
    exact e
  noNulos := fun W hW h0 => by
    have key (i : Fin D.q) (W' : Cara Bool) (hW' : W'.c ≠ 0) : (W'.trae (di_sitio K i)).c ≠ 0 := by
      intro h
      have e (a b : ℤ) : W'.c false * a + W'.c true * b = 0 := by
        have k := traeSuma (di_sitio K i) W'.c ((di_armazon K T ma).bloque a b)
        change ∑ w, (W'.trae (di_sitio K i)).c w * _ = _ at k
        rw [h,Fintype.sum_bool,di_bloqueSitio hK,di_bloqueSitio hK] at k
        simp only [Pi.zero_apply,zero_mul,sum_const_zero,if_true,Bool.false_eq_true,if_false] at k
        linarith
      refine hW' (funext fun t => ?_)
      cases t
      · simpa using e 1 0
      · simpa using e 0 1
    rcases List.mem_append.mp hW with hW | hW
    · obtain ⟨i,-,hW⟩ := List.mem_flatMap.mp hW
      obtain ⟨W',hW',rfl⟩ := List.mem_map.mp hW
      exact key i W' (di_quietaMuros hW').2 h0
    · obtain ⟨i,-,hW⟩ := List.mem_flatMap.mp hW
      obtain ⟨W',hW',rfl⟩ := List.mem_map.mp hW
      exact key i W' (hma W' hW') h0
  extremos := hA

end
end ReinasTercero
