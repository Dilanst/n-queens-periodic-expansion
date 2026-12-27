import ReinasTercero.Diagramas3C

/-! # Los diagramas como armazones, 4: el armazón de un diagrama y su cuenta

n por el valor de un diagrama en un tablero con un campo cualquiera es una constante por la suma normalizada en
las etiquetas libres, con las masas de los sitios y n por el campo en cada enlace. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-- Un puerto de cada enlace del campo. -/
def di_campos (D : Diagrama) : Finset Puerto := D.primeros.filter fun p => D.tipo p = .campo

theorem di_camposCuantos (D : Diagrama) : (di_campos D).card = D.k := by
  unfold di_campos Diagrama.primeros Diagrama.k
  rw [filter_filter]
  exact congrArg card (filter_congr fun p _ => and_comm)

theorem di_enCampos {D : Diagrama} {p : Puerto} (h : p ∈ di_campos D) : p ∈ D.Puertos ∧ D.tipo p = .campo :=
  ⟨(mem_filter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩

variable {D : Diagrama} (K : di_Carta D) (T : ∀ n, Fin n → Fin n → ℝ)

/-- El producto de las masas de los sitios. -/
def di_peso (n : ℕ) (x : di_V K → ℤ) : ℝ := ∏ i, tablaZ T n (lleva (di_sitio K i) x)

/-- El armazón de un diagrama, con una carta de sus sitios. -/
def di_armazon (ma : List (Cara Bool)) : Armazon where
  V := di_V K
  I := {p // p ∈ di_campos D}
  red := di_red K ma
  radio := 2
  peso := di_peso K T
  enlace := fun p => di_enlace K p.1
  fila := Sum.elim K.sube fun l => sigue (di_famL l) 1 0
  columna := Sum.elim K.corre fun l => sigue (di_famL l) 0 1

/-- El signo de un par en la tabla de pares. -/
def di_signo (D : Diagrama) (p : Puerto) : ℝ := match D.tipo p,p.esNudo,(D.par p).esNudo with
  | .identidad,false,false => -1
  | .identidad,_,_ => 1
  | .campo,false,true => -1
  | .campo,true,false => -1
  | .campo,_,_ => 1

/-- La constante de un diagrama. -/
def di_cte (D : Diagrama) : ℝ :=
  1/((D.q.factorial:ℝ) * D.m.factorial) * ((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
    (if D.marca.isSome then 1/2 else 1) * ∏ p ∈ D.primeros, di_signo D p)

variable {K T} {n : ℕ} {dd : Fam × ℤ → Fam × ℤ → ℝ}

/-- La entrada de un par en la configuración de un punto. -/
theorem di_entrada (hv : D.Valido) (hK : K.Buena) (hn : 0 < n) {x : di_V K → ℤ}
    (h1 : ∀ i, di_enTablero n (K.cas i (di_base K x))) {p : Puerto} (hp : p ∈ D.Puertos) :
    D.entrada (di_tab T dd n) (di_conf K hn x).1 (di_conf K hn x).2.1 (di_conf K hn x).2.2 p =
      di_signo D p * if D.tipo p = .campo then dd ((di_enlace K p).1.en x) ((di_enlace K p).2.en x) else 1 := by
  unfold Diagrama.entrada di_signo di_enlace
  rw [di_confLinea K hn h1,di_confLinea K hn h1]
  cases ht : D.tipo p with
  | identidad =>
    have e : (di_raya K p).en x = (di_raya K (D.par p)).en x := by
      unfold di_raya Raya.en
      rw [di_igual hv hK hp ht,(v_ident hv hp ht).1]
    have hno := (v_ident hv hp ht).2
    rw [e]
    cases a : p.esNudo <;> cases b : (D.par p).esNudo <;> simp [delta]
    exact hno ⟨a,b⟩
  | campo =>
    cases a : p.esNudo <;> cases b : (D.par p).esNudo <;> simp [di_tab,tableroDe]

/-- Si el producto de las entradas no se anula, se cumplen todas las identidades. -/
theorem di_noCero (hv : D.Valido) {c : di_Conf D n}
    (h : ∏ p ∈ D.primeros, D.entrada (di_tab T dd n) c.1 c.2.1 c.2.2 p ≠ 0) : di_cumple T dd c := by
  have key (p : Puerto) (hp : p ∈ D.primeros) (ht : D.tipo p = .identidad) :
      D.lineaP (di_tab T dd n) c.1 c.2.1 c.2.2 p = D.lineaP (di_tab T dd n) c.1 c.2.1 c.2.2 (D.par p) := by
    have a := prod_ne_zero_iff.mp h p hp
    unfold Diagrama.entrada at a
    rw [ht] at a
    by_contra hne
    cases b : p.esNudo <;> cases b' : (D.par p).esNudo <;> rw [b,b'] at a <;> simp [delta,hne] at a
  intro p hp ht
  obtain ⟨h1,h2,h3,h4⟩ := v_par hv hp
  rcases lt_trichotomy p.orden (D.par p).orden with o | o | o
  · exact key p (mem_filter.mpr ⟨hp,o⟩) ht
  · exact absurd (orden_inj o).symm h3
  · have := key (D.par p) (mem_filter.mpr ⟨h1,by rwa [h2]⟩) (h4.trans ht)
    rw [h2] at this
    exact this.symm

/-- La tabla leída en dos enteros que son índices. -/
theorem di_tablaEn {u : Bool → ℤ} {a b : Fin n} (ha : ((a:ℕ):ℤ) = u false) (hb : ((b:ℕ):ℤ) = u true) :
    tablaZ T n u = T n a b := by
  have h1 := a.isLt
  have h2 := b.isLt
  unfold tablaZ
  rw [dif_pos (by omega)]
  have e1 : (⟨(u false).toNat,by omega⟩ : Fin n) = a := Fin.ext (by dsimp only; omega)
  have e2 : (⟨(u true).toNat,by omega⟩ : Fin n) = b := Fin.ext (by dsimp only; omega)
  rw [e1,e2]

theorem di_masas (hn : 0 < n) {x : di_V K → ℤ} (h1 : ∀ i, di_enTablero n (K.cas i (di_base K x))) :
    ∏ i, (di_tab T dd n).x ((di_conf K hn x).1 i).1 ((di_conf K hn x).1 i).2 =
      (1/(n:ℝ))^D.q * di_peso K T n x := by
  unfold di_peso
  rw [show (1/(n:ℝ))^D.q = ∏ _i : Fin D.q, 1/(n:ℝ) by rw [prod_const,card_univ,Fintype.card_fin],
    ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have e : tablaZ T n (lleva (di_sitio K i) x) = T n ((di_conf K hn x).1 i).1 ((di_conf K hn x).1 i).2 := by
    refine di_tablaEn ?_ ?_
    · rw [di_sitioVale]; exact di_dedoVale hn (h1 i).1
    · rw [di_sitioVale]; exact di_dedoVale hn (h1 i).2
  rw [e,one_div,inv_mul_eq_div]
  rfl

/-- La cuenta. El exponente es exactamente el número de etiquetas libres. -/
theorem di_cuenta (hv : D.Valido) (hK : K.Buena) (ma : List (Cara Bool))
    (hex : D.q + D.k + (if D.marca.isSome then 1 else 0) = Fintype.card (di_V K) + 1) (hn : 0 < n)
    (dd : ℕ → Fam × ℤ → Fam × ℤ → ℝ) :
    (n:ℝ) * valor (di_tab T (dd n) n) D = di_cte D * (di_red K ma).suma 2 (fun n x => di_peso K T n x *
      ∏ p : {p // p ∈ di_campos D}, (n:ℝ) * dd n ((di_enlace K p.1).1.en x) ((di_enlace K p.1).2.en x)) n := by
  have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  let Φ : di_Conf D n → ℝ := fun c => (∏ i, (di_tab T (dd n) n).x (c.1 i).1 (c.1 i).2) *
    (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) * D.pesoMarca (di_tab T (dd n) n) *
      ∏ p ∈ D.primeros, D.entrada (di_tab T (dd n) n) c.1 c.2.1 c.2.2 p
  have e1 : valor (di_tab T (dd n) n) D =
      1/((D.q.factorial:ℝ) * D.m.factorial) * ∑ c ∈ di_todas D T (dd n) n, Φ c := by
    unfold valor
    congr 1
    symm
    unfold di_todas
    rw [sum_product]
    refine sum_congr rfl fun pos _ => ?_
    rw [sum_product]
    rfl
  have e2 : D.pesoMarca (di_tab T (dd n) n) = (1/(n:ℝ))^(if D.marca.isSome then 1 else 0) *
      if D.marca.isSome then 1/2 else 1 := by
    unfold Diagrama.pesoMarca
    split_ifs
    · change 1/(2*(n:ℝ)) = _
      rw [pow_one]; field_simp; ring
    · simp
  have e3 (x : di_V K → ℤ) (hx : (di_red K ma).dentro n x) : (n:ℝ) * Φ (di_conf K hn x) =
      (1/(n:ℝ))^Fintype.card (di_V K) * (((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
        (if D.marca.isSome then 1/2 else 1) * ∏ p ∈ D.primeros, di_signo D p) * (di_peso K T n x *
          ∏ p : {p // p ∈ di_campos D},
            (n:ℝ) * dd n ((di_enlace K p.1).1.en x) ((di_enlace K p.1).2.en x))) := by
    have h1 := ((di_dentro K ma x).mp hx).1
    have a : ∏ p ∈ D.primeros, D.entrada (di_tab T (dd n) n) (di_conf K hn x).1 (di_conf K hn x).2.1
        (di_conf K hn x).2.2 p = (∏ p ∈ D.primeros, di_signo D p) *
          ∏ p ∈ di_campos D, dd n ((di_enlace K p).1.en x) ((di_enlace K p).2.en x) := by
      unfold di_campos
      rw [prod_filter,← prod_mul_distrib]
      exact prod_congr rfl fun p hp => di_entrada hv hK hn h1 (mem_filter.mp hp).1
    have b : ∏ p : {p // p ∈ di_campos D},
        (n:ℝ) * dd n ((di_enlace K p.1).1.en x) ((di_enlace K p.1).2.en x) =
          (n:ℝ)^D.k * ∏ p ∈ di_campos D, dd n ((di_enlace K p).1.en x) ((di_enlace K p).2.en x) := by
      rw [prod_mul_distrib,prod_const,card_univ,Fintype.card_coe,di_camposCuantos,
        ← prod_coe_sort (di_campos D)]
    have c : (n:ℝ) * ((1/(n:ℝ))^D.q * (1/(n:ℝ))^(if D.marca.isSome then 1 else 0)) =
        (1/(n:ℝ))^Fintype.card (di_V K) * (n:ℝ)^D.k := by
      have k1 : (1/(n:ℝ))^D.k * (n:ℝ)^D.k = 1 := by rw [← mul_pow,one_div_mul_cancel h0,one_pow]
      have k2 : (1/(n:ℝ))^D.q * (1/(n:ℝ))^(if D.marca.isSome then 1 else 0) * (1/(n:ℝ))^D.k =
          (1/(n:ℝ))^Fintype.card (di_V K) * (1/(n:ℝ)) := by
        rw [← pow_add,← pow_add,← pow_succ]
        congr 1
        omega
      have k3 : (n:ℝ) * (1/(n:ℝ)) = 1 := mul_one_div_cancel h0
      generalize (1/(n:ℝ))^D.q * (1/(n:ℝ))^(if D.marca.isSome then 1 else 0) = A at k2 ⊢
      generalize (1/(n:ℝ))^Fintype.card (di_V K) = W at k2 ⊢
      generalize (1/(n:ℝ))^D.k = B at k1 k2
      generalize (n:ℝ)^D.k = N at k1 ⊢
      linear_combination (-(n:ℝ)*A) * k1 + (n:ℝ)*N * k2 + W*N * k3
    simp only [Φ]
    rw [di_masas hn h1,e2,a,b]
    linear_combination (di_peso K T n x * (∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
      (if D.marca.isSome then 1/2 else 1) * (∏ p ∈ D.primeros, di_signo D p) *
        ∏ p ∈ di_campos D, dd n ((di_enlace K p).1.en x) ((di_enlace K p).2.en x)) * c
  rw [e1,di_suma hv hK hn ma Φ fun c h => di_noCero hv (right_ne_zero_of_mul h)]
  have e4 : (n:ℝ) * ∑ x ∈ cajaT (di_V K) 2 n, (if (di_red K ma).dentro n x then Φ (di_conf K hn x) else 0) =
      (1/(n:ℝ))^Fintype.card (di_V K) * (((∏ κ : Fin D.m, pesoNudo (D.puertos κ)) *
        (if D.marca.isSome then 1/2 else 1) * ∏ p ∈ D.primeros, di_signo D p) *
          ∑ x ∈ cajaT (di_V K) 2 n, if (di_red K ma).dentro n x then di_peso K T n x *
            ∏ p : {p // p ∈ di_campos D},
              (n:ℝ) * dd n ((di_enlace K p.1).1.en x) ((di_enlace K p.1).2.en x) else 0) := by
    rw [mul_sum,mul_sum,mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : (di_red K ma).dentro n x
    · rw [if_pos hx,if_pos hx,e3 x hx]
    · rw [if_neg hx,if_neg hx,mul_zero,mul_zero,mul_zero]
  unfold Red.suma di_cte
  linear_combination 1/((D.q.factorial:ℝ) * D.m.factorial) * e4

end
end ReinasTercero
