import ReinasTercero.Diagramas3O

/-! # Los diagramas como armazones, 16: el resto de las doce parejas

El armazón de cada pareja es casi móvil, y con todos los cruces directos su valor es la parte principal: es la
misma cuenta del diagrama con el campo cambiado por el cruce directo por n. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {F X Y X' Y' : Fam}

/-- Los primeros puertos de `cruzado` son los del primer sitio. -/
theorem di_primerosCruzado (hb : Bueno F X Y X' Y') :
    (cruzado F X Y X' Y').primeros = {.sitio 0 F,.sitio 0 X,.sitio 0 X'} := by
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := hb
  have k1 (G H : Fam) : ¬ (Puerto.orden (.sitio 1 G) < Puerto.orden (.sitio 0 H)) := by
    cases G <;> cases H <;> decide
  have k0 (G H : Fam) : Puerto.orden (.sitio 0 G) < Puerto.orden (.sitio 1 H) := by
    cases G <;> cases H <;> decide
  ext p
  unfold Diagrama.primeros
  rw [mem_filter,mem_insert,mem_insert,mem_singleton,enPuertos]
  constructor
  · rintro ⟨⟨G,hG,rfl⟩ | ⟨G,hG,rfl⟩,ho⟩
    · rcases hG with rfl | rfl | rfl <;> simp
    · exfalso
      rcases hG with rfl | rfl | rfl
      · rw [cPar1,if_pos rfl] at ho; exact k1 _ _ ho
      · rw [cPar1,if_neg n4.symm,if_pos rfl] at ho; exact k1 _ _ ho
      · rw [cPar1,if_neg n5.symm,if_neg n6.symm,if_pos rfl] at ho; exact k1 _ _ ho
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inl ⟨F,Or.inl rfl,rfl⟩,by rw [cPar0,if_pos rfl]; exact k0 _ _⟩
    · exact ⟨Or.inl ⟨X,Or.inr (Or.inl rfl),rfl⟩,by rw [cPar0,if_neg n1.symm,if_pos rfl]; exact k0 _ _⟩
    · exact ⟨Or.inl ⟨X',Or.inr (Or.inr rfl),rfl⟩,by
        rw [cPar0,if_neg n2.symm,if_neg n3.symm,if_pos rfl]; exact k0 _ _⟩

/-- El valor de `cruzado` en un tablero con un campo cualquiera. -/
theorem di_valorCruzado (hb : Bueno F X Y X' Y') (T : ∀ n, Fin n → Fin n → ℝ) (dd : Fam × ℤ → Fam × ℤ → ℝ)
    (n : ℕ) :
    valor (di_tab T dd n) (cruzado F X Y X' Y') = 1/2 * ∑ e : Fin n × Fin n, ∑ e' : Fin n × Fin n,
      T n e.1 e.2/n * (T n e'.1 e'.2/n) * (-delta (lineaC n F e) (lineaC n F e') *
        (dd (lineaC n X e) (lineaC n Y e') * dd (lineaC n X' e) (lineaC n Y' e'))) := by
  have hb' := hb
  obtain ⟨n1,n2,n3,n4,n5,n6⟩ := hb'
  have hs (f : (Fin 2 → Fin n × Fin n) → ℝ) : ∑ pos, f pos = ∑ e, ∑ e', f ![e,e'] := by
    rw [← Fintype.sum_prod_type' fun e e' => f ![e,e']]
    exact Fintype.sum_equiv (finTwoArrowEquiv _) _ _ fun pos => by
      congr 1
      funext j
      fin_cases j <;> rfl
  have hfac : ((cruzado F X Y X' Y').q.factorial : ℝ) * ((cruzado F X Y X' Y').m.factorial : ℝ) = 2 := by
    change ((Nat.factorial 2 : ℕ) : ℝ) * ((Nat.factorial 0 : ℕ) : ℝ) = 2
    norm_num [Nat.factorial]
  unfold valor
  rw [hfac]
  congr 1
  refine (hs _).trans (sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_)
  have hv : ∀ κ : Fin (cruzado F X Y X' Y').m, False := fun κ => Nat.not_lt_zero _ κ.isLt
  refine (sum_eq_single (fun _ => (0:ℤ)) (fun b _ h => absurd (funext fun κ => (hv κ).elim) h)
    fun h => absurd (Fintype.mem_piFinset.mpr fun κ => (hv κ).elim) h).trans ?_
  refine (sum_singleton _ (0:ℤ)).trans ?_
  have h1 : ∏ i : Fin (cruzado F X Y X' Y').q, (di_tab T dd n).x ((![e,e'] : Fin 2 → Fin n × Fin n) i).1
      ((![e,e'] : Fin 2 → Fin n × Fin n) i).2 = T n e.1 e.2/n * (T n e'.1 e'.2/n) :=
    Fin.prod_univ_two (fun i : Fin 2 => (di_tab T dd n).x ((![e,e'] : Fin 2 → Fin n × Fin n) i).1
      ((![e,e'] : Fin 2 → Fin n × Fin n) i).2)
  have h2 : ∏ κ : Fin (cruzado F X Y X' Y').m, pesoNudo ((cruzado F X Y X' Y').puertos κ) = 1 :=
    prod_eq_one fun κ _ => (hv κ).elim
  have h3 : (cruzado F X Y X' Y').pesoMarca (di_tab T dd n) = 1 := if_neg (by simp [cruzado])
  have l0 (G : Fam) : (cruzado F X Y X' Y').lineaP (di_tab T dd n) ![e,e'] (fun _ => 0) 0 (.sitio 0 G) =
      lineaC n G e := rfl
  have l1 (G : Fam) : (cruzado F X Y X' Y').lineaP (di_tab T dd n) ![e,e'] (fun _ => 0) 0 (.sitio 1 G) =
      lineaC n G e' := rfl
  have a1 : (cruzado F X Y X' Y').entrada (di_tab T dd n) ![e,e'] (fun _ => 0) 0 (.sitio 0 F) =
      -delta (lineaC n F e) (lineaC n F e') := by
    unfold Diagrama.entrada
    rw [cPar0,cTipo0,if_pos rfl,if_neg (by simp [n1,n2]),l0,l1]
    rfl
  have a2 : (cruzado F X Y X' Y').entrada (di_tab T dd n) ![e,e'] (fun _ => 0) 0 (.sitio 0 X) =
      dd (lineaC n X e) (lineaC n Y e') := by
    unfold Diagrama.entrada
    rw [cPar0,cTipo0,if_neg n1.symm,if_pos rfl,if_pos (Or.inl rfl),l0,l1]
    rfl
  have a3 : (cruzado F X Y X' Y').entrada (di_tab T dd n) ![e,e'] (fun _ => 0) 0 (.sitio 0 X') =
      dd (lineaC n X' e) (lineaC n Y' e') := by
    unfold Diagrama.entrada
    rw [cPar0,cTipo0,if_neg n2.symm,if_neg n3.symm,if_pos rfl,if_pos (Or.inr rfl),l0,l1]
    rfl
  rw [di_primerosCruzado hb,prod_insert (by simp [n1,n2]),prod_insert (by simp [n3]),prod_singleton,a1,a2,a3,
    h2,h3,mul_one,mul_one]
  exact congrArg (· * _) h1

/-- Con el cruce directo por n en lugar del campo, el diagrama es la parte principal. -/
theorem di_principal (i : Fin 12) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * valor (di_tab tablaRaiz (fun l l' => cruceM tablaRaiz n l l'/n) n) (doce i) =
      principalDoce i n := by
  have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold doce principalDoce
  rw [di_valorCruzado (buenosDoce i),mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun e' _ => ?_
  unfold delta
  have hd : (lineaC n (datosDoce i).1 e = lineaC n (datosDoce i).1 e') ↔
      idx (datosDoce i).1 e.1 e.2 = idx (datosDoce i).1 e'.1 e'.2 := by
    unfold lineaC
    rw [Prod.mk.injEq]
    exact ⟨fun h => h.2,fun h => ⟨rfl,h⟩⟩
  by_cases h : idx (datosDoce i).1 e.1 e.2 = idx (datosDoce i).1 e'.1 e'.2
  · rw [if_pos (hd.mpr h),if_pos h]
    field_simp
    ring
  · rw [if_neg fun k => h (hd.mp k),if_neg h]
    simp

/-- La misma cuenta, con el cruce directo en cada enlace. -/
theorem di_valorDirecto {D : Diagrama} {K : di_Carta D} {ma : List (Cara Bool)} (hv : D.Valido) (hK : K.Buena)
    (hex : D.q + D.k + (if D.marca.isSome then 1 else 0) = Fintype.card (di_V K) + 1) {n : ℕ} (hn : 0 < n) :
    (n:ℝ) * valor (di_tab tablaRaiz (fun l l' => cruceM tablaRaiz n l l'/n) n) D =
      di_cte D * (di_armazon K tablaRaiz ma).directo n := by
  have h0 : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [di_cuenta hv hK ma hex hn fun n l l' => cruceM tablaRaiz n l l'/n]
  unfold Armazon.directo
  refine congrArg (di_cte D * ·) (co_sumaIgual fun x _ => ?_)
  exact congrArg (di_peso K tablaRaiz n x * ·) (prod_congr rfl fun p _ => mul_div_cancel₀ _ h0)

/-- Todo diagrama de coste uno con sitios y un armazón casi móvil: sin el término directo sólo ve la paridad. -/
theorem di_restoDe {D : Diagrama} (hA : LeyArmazon) (hM : LeyMasasRegular) (hv : D.Valido) (hc : D.Conexo)
    (h1 : D.coste = 1) (hq : 0 < D.q) : Pares 3 fun n => valorN 1 D n -
      (n:ℝ) * valor (di_tab tablaRaiz (fun l l' => cruceM tablaRaiz n l l'/n) n) D := by
  obtain ⟨φ,ρ,h,h4,h5,h6⟩ := di_deForma leyForma hv hc h1 hq
  obtain ⟨ma,hma,hR⟩ := hM
  have hmov : (di_armazon (di_carta φ ρ) tablaRaiz ma).CasiMovil := by
    cases φ with
    | una => exact fun S _ => (di_firmeUna h hv S).mueve (Subset.refl _)
    | dos => exact fun S _ => (di_firmeDos h hv S).mueve (Subset.refl _)
    | linea F => exact di_casiMovil h hv hc h1
    | cuatro t => exact fun S _ => (di_firmeCuatro h hv (h4 ⟨t,rfl⟩) S).mueve (Subset.refl _)
  have hb := di_bien hv (di_cartaBuena h) hma hR (di_alcanza h hv h4)
  have hex := di_exponente h hv hc h1 hq
  refine ((hA.2 _ hb hmov).escala (di_cte D)).desde (N := 1) fun n hn => ?_
  rw [di_valorTotal (ma := ma) hv (di_cartaBuena h) hex hn,
    di_valorDirecto (ma := ma) hv (di_cartaBuena h) hex hn]
  ring

/-- El resto de cada una de las doce parejas sólo ve la paridad. -/
theorem reduccionRestoArmazon : ReduccionRestoArmazon := by
  intro hA hM i
  obtain ⟨hv,hc,-,h1⟩ := doceBien i
  exact (di_restoDe hA hM hv hc h1 (show 0 < 2 from Nat.two_pos)).desde (N := 1) fun n hn => by
    rw [di_principal i hn]

end
end ReinasTercero
#print axioms ReinasTercero.reduccionRestoArmazon
