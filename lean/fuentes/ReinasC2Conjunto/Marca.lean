import ReinasC2Comparacion.Catalogo

/-! Expansión común de los dos momentos axiales en listas ordenadas. -/
namespace ReinasC2Conjunto.Marca
open Finset PowerSeries ReinasMarca ReinasCoste ReinasCoste.Diagrama ReinasConjunto
open ReinasC2Comparacion.Catalogo (signo)
open ReinasC2Radios.Wick (forma)
open ReinasC2Campo.Marca (centro abierta abreCentro)
open ReinasComponentes (brutoW)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2600

abbrev Nudo := ℕ × Bool
abbrev Lista (m : ℕ) := Fin m → Nudo

def familia (b : Bool) : Fam := if b then .R else .C
def aridad (i : Nudo) := i.1 + 3
def exceso (i : Nudo) := i.1 + 1
def pol (i : Nudo) := forma (signo (familia i.2)) ^ aridad i
def pieza (i : Nudo) := escP (pesoNudo (aridad i)) * pol i
def mon (i : Nudo) : Formal := C PolVW (pieza i) * X ^ exceso i
def letras (n : ℕ) : Finset Nudo := range n ×ˢ univ
def corta (n : ℕ) := ∑ i ∈ letras n, mon i

def grado {m : ℕ} (x : Lista m) := ∑ i, exceso (x i)
def precio {m : ℕ} (x : Lista m) := ∏ i, pesoNudo (aridad (x i))
def ejes {m : ℕ} (x : Lista m) := ∏ i, pol (x i)
def listas (m n : ℕ) : Finset (Lista m) :=
  (Fintype.piFinset (fun _ : Fin m => letras n)).filter (fun x => grado x = n)

theorem peso (k : ℕ) :
    pesoNudo (k+3) = (-1:ℝ)^(k+2) * (((k+3:ℕ):ℝ)⁻¹) := by
  unfold pesoNudo
  rw [show k+3-1 = k+2 by omega, Nat.factorial_succ (k+2), Nat.cast_mul]
  have h : ((k+2).factorial:ℝ) ≠ 0 := by positivity
  have hp : ((k+3:ℕ):ℝ) ≠ 0 := by positivity
  change _ / (((k+3:ℕ):ℝ) * _) = _
  field_simp
  ring

theorem ladoNudo (k : ℕ) (P : PolVW) :
    coeff PolVW (k+1) (ReinasMarca.lado P) =
      escP (pesoNudo (k+3)) * P^(k+3) := by
  rw [ReinasMarca.lado, coeff_mk, peso, map_mul, map_pow, map_neg, map_one]
  change -(escP (((k+3:ℕ):ℝ)⁻¹) * (-P)^(k+3)) = _
  rw [show -P = (-1:PolVW) * P by ring, mul_pow, pow_succ (-1:PolVW) (k+2)]
  ring

theorem accion (k : ℕ) :
    coeff PolVW (k+1) accionVW = pieza (k,true) + pieza (k,false) := by
  rw [accionVW,map_add,ladoNudo,ladoNudo]
  simp [pieza,pol,aridad,forma,signo,familia,varV,varW,show Fam.C ≠ Fam.R by decide,
    sub_eq_add_neg]

theorem coincide {k n : ℕ} (h : k ≤ n) :
    coeff PolVW k (corta n) = coeff PolVW k accionVW := by
  rw [corta,letras,Finset.sum_product,map_sum]
  simp only [Fintype.sum_bool,map_add,mon,coeff_C_mul_X_pow,exceso]
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff_apply,inicialAccion]
  | succ k =>
    rw [Finset.sum_eq_single_of_mem k (mem_range.mpr (by omega)),accion]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]

theorem potencia {n : ℕ} (m k : ℕ) (h : k ≤ n) :
    coeff PolVW k (corta n ^ m) = coeff PolVW k (accionVW ^ m) := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
    rw [pow_succ,pow_succ,coeff_mul,coeff_mul]
    refine sum_congr rfl fun p hp => ?_
    have he : p.1 + p.2 = k := Finset.mem_antidiagonal.mp hp
    rw [ih _ (by omega),coincide (by omega : p.2 ≤ n)]

theorem listaMon {m : ℕ} (x : Lista m) :
    (∏ i, mon (x i)) = C PolVW (escP (precio x) * ejes x) * X ^ grado x := by
  unfold mon pieza precio grado ejes
  rw [prod_mul_distrib,← map_prod,prod_mul_distrib,← map_prod,Finset.prod_pow_eq_pow_sum]

theorem orden (n m : ℕ) :
    coeff PolVW n (accionVW ^ m) = ∑ x ∈ listas m n, escP (precio x) * ejes x := by
  rw [← potencia m n le_rfl,corta,Finset.sum_pow',map_sum,listas,sum_filter]
  exact sum_congr rfl fun x _ => by rw [listaMon,coeff_C_mul_X_pow]; simp [eq_comm]

theorem coef (n : ℕ) :
    coeff PolVW n (expFis accionVW) =
      ∑ m ∈ range (n+1), ∑ x ∈ listas m n,
        escP ((m.factorial:ℝ)⁻¹ * precio x) * ejes x := by
  rw [expFis,coeff_mk,parcialExp,map_sum]
  refine sum_congr rfl fun m _ => ?_
  change coeff PolVW n (C PolVW (escP ((m.factorial:ℝ)⁻¹)) * accionVW^m) = _
  rw [coeff_C_mul,orden,mul_sum]
  exact sum_congr rfl fun x _ => by rw [map_mul,mul_assoc]

theorem escalaW (c : ℝ) (P : PolVW) : wick (escP c * P) = c * wick P := by
  unfold wick
  change gaussFormal (1/2:ℝ) (gaussFormal (Polynomial.C (1/4:ℝ)) (Polynomial.C (Polynomial.C c) * P)) = _
  rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,← Polynomial.smul_eq_C_mul,
    map_smul,smul_eq_mul]

def momento (P : PolVW) (n : ℕ) : ℝ :=
  ∑ m ∈ range (n+1), (∑ x ∈ listas m n, precio x * wick (P * ejes x)) / m.factorial

theorem expande (P : PolVW) (n : ℕ) :
    wick (P * coeff PolVW n (expFis accionVW)) = momento P n := by
  have aux {ι : Type} (s : Finset ι) (f : ι → PolVW) :
      wick (∑ i ∈ s, f i) = ∑ i ∈ s, wick (f i) := map_sum wickLineal f s
  rw [coef,mul_sum,aux,momento]
  refine sum_congr rfl fun m _ => ?_
  rw [mul_sum,aux,Finset.sum_div]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_left_comm,escalaW]
  ring

theorem conMarca (g : ℕ) : (abierta g : ℂ) = (momento varV (2*g+1) : ℂ) := by
  rw [← abreCentro,centro,expande]

theorem sinMarca (g : ℕ) : brutoW 0 g = (momento 1 (2*g) : ℂ) := by
  rw [← expande,one_mul,brutoW,pow_zero,mul_one,leeW]

end
end ReinasC2Conjunto.Marca

/-! Puertos de una lista y extracción de la componente de la marca. -/
namespace ReinasC2Conjunto.Marca
open Finset ReinasMarca ReinasC2Radios
open ReinasC2Comparacion.Catalogo (signo)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 2600
variable {m : ℕ} (x : Lista m)

/-- El tipo permite retornos. La marca es el único puerto sin nudo. -/
abbrev Puertos := Option (Σ i : Fin m, Fin (aridad (x i)))
abbrev tam := Fintype.card (Puertos x)
def num : Puertos x ≃ Fin (tam x) := Fintype.equivFin _
def clase (p : Fin (tam x)) : Option (Fin m) := ((num x).symm p).map Sigma.fst
def pendiente (p : Fin (tam x)) : ℝ :=
  ((clase x p).map fun i => signo (familia (x i).2)).getD 0

theorem todos : Function.Surjective (clase x) := by
  rintro (_|i)
  · exact ⟨num x none, by simp [clase]⟩
  · exact ⟨num x (some ⟨i,⟨0,by unfold aridad; omega⟩⟩),by simp [clase]⟩

theorem marcaUnica : clase x (num x none) = none := by simp [clase]

theorem cardinal : tam x = 1 + grado x + 2*m := by
  have e (i : Nudo) : aridad i = exceso i + 2 := rfl
  simp only [tam,Puertos,Fintype.card_option,Fintype.card_sigma,Fintype.card_fin,
    e,Finset.sum_add_distrib,Finset.sum_const,card_univ,smul_eq_mul,grado]
  ring

theorem polinomio :
    Wick.lista (pendiente x) univ = varV * ejes x := by
  unfold Wick.lista
  rw [← (num x).prod_comp (fun p => Wick.forma (pendiente x p)),Fintype.prod_option,
      Fintype.prod_sigma]
  have hz : Wick.forma 0 = varV := by simp [Wick.forma,varV]
  simp [pendiente,clase,hz,ejes,pol]

def soporte (S : Finset (Fin m)) := Wick.eleva (clase x) S
def ligados (S : Finset (Fin m)) :=
  Wick.conexos (Wick.mismo (clase x)) (num x none) (soporte x S)
def masa (S : Finset (Fin m)) :=
  ∑ σ ∈ ligados x S,
    Wick.valor (fun p q => Wick.cruce (pendiente x p) (pendiente x q)) (soporte x S) σ
def resto (S : Finset (Fin m)) := ∏ i ∈ univ \ S, pol (x i)
def coste (S : Finset (Fin m)) := ∑ i ∈ S, exceso (x i)

theorem queda (S : Finset (Fin m)) :
    Wick.lista (pendiente x) (univ \ soporte x S) = resto x S := by
  have h : univ \ soporte x S =
      univ.filter (fun p => ¬ (∀ i, clase x p = some i → i ∈ S)) := by
    ext p
    simp [soporte,Wick.eleva]
  have hs : univ \ S = univ.filter (fun i => i ∉ S) := by ext i; simp
  rw [h,Wick.lista,Finset.prod_filter,
      ← (num x).prod_comp (fun p => if ¬ (∀ i, clase x p = some i → i ∈ S)
        then Wick.forma (pendiente x p) else 1),
      Fintype.prod_option,Fintype.prod_sigma,resto,hs,Finset.prod_filter]
  simp [clase,pendiente,pol,ite_pow]

theorem puertos (S : Finset (Fin m)) :
    (soporte x S).card = 1 + coste x S + 2*S.card := by
  have hh : (soporte x S).card = 1 + ∑ i ∈ S, aridad (x i) := by
    have hs : S = univ.filter (fun i => i ∈ S) := by ext i; simp
    rw [Finset.card_eq_sum_ones,soporte,Wick.eleva,Finset.sum_filter,
      ← (num x).sum_comp (fun p => if (∀ i, clase x p = some i → i ∈ S)
        then (1:ℕ) else 0), Fintype.sum_option,Fintype.sum_sigma]
    conv_rhs => rw [hs,Finset.sum_filter]
    simp [clase,mul_ite]
  have he (i : Nudo) : aridad i = exceso i + 2 := rfl
  simp only [hh,he,Finset.sum_add_distrib,Finset.sum_const,smul_eq_mul,coste]
  ring

theorem par (S : Finset (Fin m)) (h : (ligados x S).Nonempty) :
    ∃ j : ℕ, 1 ≤ j ∧ 1 + coste x S = 2*j := by
  obtain ⟨σ,hσ⟩ := h
  obtain ⟨p,hp⟩ := Wick.paridad _ _ (mem_filter.mp hσ).1
  rw [puertos] at hp
  exact ⟨p-S.card,by omega,by omega⟩

theorem total (S : Finset (Fin m)) : coste x S + coste x (univ \ S) = grado x := by
  rw [add_comm]
  exact sum_sdiff (subset_univ S)

theorem indices {g : ℕ} (hx : grado x = 2*g+1)
    (S : Finset (Fin m)) (h : (ligados x S).Nonempty) :
    ∃ j ∈ range (g+2), 1 ≤ j ∧ 1 + coste x S = 2*j ∧
      coste x (univ \ S) = 2*(g+1-j) := by
  obtain ⟨j,hj,hc⟩ := par x S h
  have ht := total x S
  exact ⟨j,mem_range.mpr (by omega),hj,hc,by omega⟩

theorem separa (S : Finset (Fin m)) :
    Wick.abierta (clase x) (num x none) (pendiente x) S = masa x S * wick (resto x S) := by
  rw [← queda]
  rfl

theorem porComponente : wick (varV * ejes x) =
    ∑ S ∈ (univ : Finset (Fin m)).powerset, masa x S * wick (resto x S) := by
  rw [← polinomio, Wick.porNudos (clase x) (todos x) (marcaUnica x)]
  exact sum_congr rfl fun S _ => separa x S

theorem media : wick (varV * ejes x) / m.factorial =
    ∑ k ∈ range (m+1),
      ((∑ S ∈ powersetCard k (univ : Finset (Fin m)), masa x S * wick (resto x S)) /
        (m.choose k : ℝ)) / ((k.factorial:ℝ) * (m-k).factorial) := by
  rw [porComponente,Wick.factorial]

theorem desarrollo (g : ℕ) : (ReinasC2Campo.Marca.abierta g : ℂ) =
    ((∑ m ∈ range (2*g+1+1), (∑ x ∈ listas m (2*g+1),
      precio x * ∑ S ∈ (univ : Finset (Fin m)).powerset,
        masa x S * wick (resto x S)) / m.factorial : ℝ) : ℂ) := by
  rw [conMarca,ReinasC2Conjunto.Marca.momento]
  simp_rw [porComponente]

end
end ReinasC2Conjunto.Marca

/-! La intercalación conserva el orden dentro de ambas listas. -/
namespace ReinasC2Conjunto.Marca
open Finset ReinasMarca ReinasCoste
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 2600
variable {m : ℕ}

theorem enLista {x : Lista m} {n : ℕ} : x ∈ listas m n ↔ grado x = n := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  apply Fintype.mem_piFinset.mpr
  intro i
  have hi : exceso (x i) ≤ grado x :=
    single_le_sum (f:=fun j => exceso (x j)) (fun _ _ => Nat.zero_le _) (mem_univ i)
  unfold exceso at hi
  exact mem_product.mpr ⟨mem_range.mpr (by omega),mem_univ _⟩

def sublista (S : Finset (Fin m)) (x : Lista m) : Lista S.card :=
  fun i => x (S.orderIsoOfFin rfl i)

def intercala (S : Finset (Fin m)) :
    Fin S.card ⊕ Fin (univ \ S).card ≃ Fin m :=
  (Equiv.sumCongr (S.orderIsoOfFin rfl).toEquiv
    (((univ \ S).orderIsoOfFin rfl).toEquiv.trans
      (Equiv.subtypeEquivRight (q:=fun i => i ∉ S) (fun i => by simp)))).trans
        (Equiv.sumCompl (fun i => i ∈ S))

def divide (S : Finset (Fin m)) : Lista m ≃ Lista S.card × Lista (univ \ S).card :=
  (Equiv.arrowCongr (intercala S).symm (Equiv.refl Nudo)).trans
    (Equiv.sumArrowEquivProdArrow _ _ _)

theorem divide_eq (S : Finset (Fin m)) (x : Lista m) :
    divide S x = (sublista S x, sublista (univ \ S) x) := rfl

theorem sumaSub (S : Finset (Fin m)) (x : Lista m) :
    grado (sublista S x) = coste x S := by
  unfold coste
  rw [← Finset.sum_coe_sort S,← (S.orderIsoOfFin rfl).toEquiv.sum_comp
    (fun i : S => exceso (x i))]
  rfl

theorem prodSub {α : Type} [CommMonoid α] (f : Nudo → α) (S : Finset (Fin m)) (x : Lista m) :
    (∏ i, f (sublista S x i)) = ∏ i ∈ S, f (x i) := by
  rw [← Finset.prod_coe_sort S,← (S.orderIsoOfFin rfl).toEquiv.prod_comp
    (fun i : S => f (x i))]
  rfl

theorem dividePrecio (S : Finset (Fin m)) (x : Lista m) :
    precio (sublista S x) * precio (sublista (univ \ S) x) = precio x := by
  unfold precio
  rw [prodSub (fun i => pesoNudo (aridad i)) S x,
      prodSub (fun i => pesoNudo (aridad i)) (univ \ S) x]
  rw [mul_comm]
  exact prod_sdiff (subset_univ S)

theorem divideListas (b c : ℕ) (S : Finset (Fin m)) (x : Lista m) :
    x ∈ (listas m (b+c)).filter (fun z => coste z S = b) ↔
    divide S x ∈ listas S.card b ×ˢ listas (univ \ S).card c := by
  rw [mem_filter,divide_eq,mem_product]
  simp only [enLista,sumaSub]
  have he := total x S
  omega

theorem distribuye (b c : ℕ) (S : Finset (Fin m)) (F : Lista S.card → ℝ) :
    (∑ x ∈ listas m (b+c) with coste x S = b,
      precio x * F (sublista S x) * wick (resto x S)) =
    (∑ u ∈ listas S.card b, precio u * F u) *
    (∑ v ∈ listas (univ \ S).card c, precio v * wick (ejes v)) := by
  rw [sum_mul_sum,← sum_product']
  refine sum_bij' (fun x _ => divide S x) (fun y _ => (divide S).symm y)
    (fun x hx => (divideListas b c S x).mp hx) ?_
    (fun x _ => (divide S).symm_apply_apply x)
    (fun y _ => (divide S).apply_symm_apply y) ?_
  · intro y hy
    rw [divideListas,(divide S).apply_symm_apply]
    exact hy
  intro x _
  have he : ejes (sublista (univ \ S) x) = resto x S := prodSub pol _ _
  simp only [divide_eq,he]
  rw [← dividePrecio S x]
  ring

end
end ReinasC2Conjunto.Marca
