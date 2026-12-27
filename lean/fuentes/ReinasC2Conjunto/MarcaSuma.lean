import ReinasC2Conjunto.Marca
/-! Recomposición de la convolución desde pesos conexos en listas ordenadas. -/
namespace ReinasC2Conjunto.Marca
open Finset ReinasMarca ReinasC2Radios
open ReinasC2Campo.Marca (abierta Componentes firma)
open ReinasComponentes (brutoW)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

abbrev Lectura := ∀ m : ℕ, Lista m → ℝ
def bruto : Lectura := fun _ x => wick (ejes x)
def conexa : Lectura := fun _ x => masa x univ
def marcada : Lectura := fun _ x => wick (varV * ejes x)
def pesoTotal (F : Lectura) (m n : ℕ) : ℝ :=
  ∑ x ∈ listas m n, precio x * F m x
def bloque (F : Lectura) (m n : ℕ) : ℝ := pesoTotal F m n / m.factorial
def suma (F : Lectura) (n : ℕ) : ℝ := ∑ m ∈ range (n+1), bloque F m n

theorem sin (g : ℕ) : brutoW 0 g = (suma bruto (2*g) : ℂ) := by
  rw [sinMarca]
  simp only [ReinasC2Conjunto.Marca.momento,one_mul,suma,bloque,pesoTotal,bruto]

theorem con (g : ℕ) : (abierta g : ℂ) = (suma marcada (2*g+1) : ℂ) := conMarca g

theorem longitud {m n : ℕ} {x : Lista m} (h : x ∈ listas m n) : m ≤ n := by
  rw [← enLista.mp h]
  have e : (∑ _ : Fin m, (1:ℕ)) = m := by simp
  unfold grado
  exact e.ge.trans (sum_le_sum fun i _ => by unfold exceso; omega)

theorem largo (F : Lectura) {m n : ℕ} (h : n < m) : bloque F m n = 0 := by
  have e : listas m n = ∅ := eq_empty_of_forall_not_mem fun x hx =>
    (not_le.mpr h) (longitud hx)
  simp [bloque,pesoTotal,e]

theorem triangulo (F H : Lectura) (b c : ℕ) :
    (∑ m ∈ range (b+c+1), ∑ k ∈ range (m+1),
      bloque F k b * bloque H (m-k) c) = suma F b * suma H c := by
  rw [suma,suma,sum_mul_sum,← sum_product',Finset.sum_sigma']
  let P := fun p : Σ _ : ℕ, ℕ => p.2 ≤ b ∧ p.1-p.2 ≤ c
  have z (p : Σ _ : ℕ, ℕ) (h : bloque F p.2 b * bloque H (p.1-p.2) c ≠ 0) : P p := by
    constructor
    · by_contra! e
      exact h (by rw [largo F e,zero_mul])
    · by_contra! e
      exact h (by rw [largo H e,mul_zero])
  rw [← Finset.sum_filter_of_ne (p:=P) (f:=fun p => bloque F p.2 b * bloque H (p.1-p.2) c) (fun p _ => z p)]
  refine sum_bij' (fun p _ => (p.2,p.1-p.2))
    (fun q _ => (⟨q.1+q.2,q.1⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro p hp
    simp only [mem_filter,mem_sigma,mem_range,P] at hp
    simp only [mem_product,mem_range]
    omega
  · intro q hq
    simp only [mem_product,mem_range] at hq
    simp only [mem_filter,mem_sigma,mem_range,P]
    omega
  · rintro ⟨a,k⟩ h
    simp only [mem_filter,mem_sigma,mem_range,P] at h
    dsimp only
    rw [show k+(a-k) = a by omega]
  · rintro ⟨a,k⟩ _
    simp
  · intro p _
    rfl

/-- Conservar el peso conexo al renumerar los nudos de la componente. -/
def Compatible (F : Lectura) : Prop :=
  ∀ {m : ℕ} (x : Lista m) (S : Finset (Fin m)), masa x S = F S.card (sublista S x)

variable {F : Lectura} {m : ℕ}

theorem porGrado (h : Compatible F) (S : Finset (Fin m)) (g : ℕ) :
    (∑ x ∈ listas m (2*g+1), precio x * (masa x S * wick (resto x S))) =
    ∑ j ∈ range (g+1), pesoTotal F S.card (2*j+1) *
      pesoTotal bruto (univ \ S).card (2*(g-j)) := by
  have aux (j : ℕ) (hj : j ∈ range (g+1)) :
      pesoTotal F S.card (2*j+1) * pesoTotal bruto (univ \ S).card (2*(g-j)) =
      ∑ x ∈ listas m (2*g+1),
        if coste x S = 2*j+1 then precio x * (masa x S * wick (resto x S)) else 0 := by
    have := mem_range.mp hj
    simp only [pesoTotal,bruto]
    rw [← distribuye (2*j+1) (2*(g-j)) S (F S.card),show 2*j+1+2*(g-j) = 2*g+1 by omega,sum_filter]
    exact sum_congr rfl fun x _ => by simp only [h x S,mul_assoc]
  rw [sum_congr rfl aux,sum_comm]
  refine sum_congr rfl fun x hx => ?_
  by_cases he : (ligados x S).Nonempty
  · obtain ⟨j,hj,hp,hc,_⟩ := indices x (enLista.mp hx) S he
    have := mem_range.mp hj
    rw [sum_eq_single_of_mem (j-1) (mem_range.mpr (by omega)),if_pos (by omega)]
    intro i _ hi
    rw [if_neg (by omega)]
  · simp [masa,not_nonempty_iff_eq_empty.mp he]

theorem porLongitud (h : Compatible F) (m g : ℕ) :
    bloque marcada m (2*g+1) =
    ∑ j ∈ range (g+1), ∑ k ∈ range (m+1), bloque F k (2*j+1) * bloque bruto (m-k) (2*(g-j)) := by
  rw [bloque,pesoTotal]
  simp only [marcada,porComponente,mul_sum]
  rw [sum_comm]
  simp_rw [porGrado h]
  rw [sum_comm,Finset.sum_div]
  refine sum_congr rfl fun j _ => ?_
  rw [Wick.factorial]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := by have := mem_range.mp hk; omega
  have hc : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  have aux (S : Finset (Fin m)) (hS : S ∈ powersetCard k univ) :
      pesoTotal F S.card (2*j+1) * pesoTotal bruto (univ \ S).card (2*(g-j)) =
      pesoTotal F k (2*j+1) * pesoTotal bruto (m-k) (2*(g-j)) := by
    rw [Finset.card_sdiff (subset_univ S),card_univ,Fintype.card_fin,(mem_powersetCard.mp hS).2]
  rw [sum_congr rfl aux,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc]
  unfold bloque
  rw [div_mul_div_comm]

theorem convolucion (h : Compatible F) (g : ℕ) :
    suma marcada (2*g+1) =
      ∑ j ∈ range (g+1), suma F (2*j+1) * suma bruto (2*(g-j)) := by
  rw [suma]
  simp_rw [porLongitud h]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [← triangulo F bruto (2*j+1) (2*(g-j)),show 2*j+1+2*(g-j) = 2*g+1 by omega]

open ReinasC2Comparacion.Catalogo (modelos amplitud firmaAxial)
open ReinasC2Campo.Marca (abreCentro observa)
open ReinasComponentes (brutoInicial)

/-- En coste uno la lectura conexa está determinada por el único momento
de grado uno. No interviene el recuento de perfiles de coste dos. -/
theorem primero (h : Compatible F) : (suma F 1 : ℂ) = firma 1 := by
  have ht := con 0
  rw [convolucion h,sum_range_one,Complex.ofReal_mul,← sin,brutoInicial,mul_one,
    ← abreCentro,← observa,ReinasDiscos.valorUno] at ht
  simpa [firma] using ht.symm

def Catalogada (F : Lectura) : Prop :=
  ∀ l : ℕ, suma F (2*(l+1)+1) = ∑ D ∈ modelos (l+2), amplitud D / 4

theorem aporte (h : Compatible F) (hf : Catalogada F) (j : ℕ) :
    (suma F (2*j+1) : ℂ) = firma (j+1) := by
  cases j with
  | zero => exact primero h
  | succ j => rw [hf j,firmaAxial]

theorem componentes (h : Compatible F) (hf : Catalogada F) (G : ℕ) : Componentes G := by
  intro g _ _
  have hz : firma 0 = 0 := rfl
  rw [con,convolucion h,Complex.ofReal_sum]
  conv_rhs => rw [sum_range_succ' _ (g+1),hz,zero_mul,add_zero]
  refine sum_congr rfl fun j _ => ?_
  rw [Complex.ofReal_mul,aporte h hf,← sin,Nat.succ_sub_succ_eq_sub]

end
end ReinasC2Conjunto.Marca

/-! La masa conexa se caracteriza por extracción recursiva de los subconjuntos
propios. Esta caracterización evita elegir orientaciones nuevas al renumerar. -/
namespace ReinasC2Conjunto.Marca
open Finset ReinasMarca ReinasC2Radios
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
set_option maxRecDepth 3000
variable {m l : ℕ} (x : Lista m)

def trozo (S : Finset (Fin m)) := ∏ i ∈ S, pol (x i)

theorem dentro (S : Finset (Fin m)) :
    Wick.lista (pendiente x) (soporte x S) = varV * trozo x S := by
  have hs : (univ : Finset (Fin m)).filter (fun i => i ∈ S) = S := by ext i; simp
  have hz : Wick.forma 0 = varV := by simp [Wick.forma,varV]
  rw [soporte,Wick.eleva,Wick.lista,Finset.prod_filter,
      ← (num x).prod_comp (fun p => if (∀ i, clase x p = some i → i ∈ S)
        then Wick.forma (pendiente x p) else 1),
      Fintype.prod_option,Fintype.prod_sigma]
  have he : (∏ i : Fin m, if i ∈ S then pol (x i) else 1) = trozo x S := by
    rw [← Finset.prod_filter,hs,trozo]
  rw [← he]
  simp [clase,pendiente,pol,ite_pow,hz]

theorem diferencia (S T : Finset (Fin m)) :
    Wick.lista (pendiente x) (soporte x S \ soporte x T) = trozo x (S \ T) := by
  have h : soporte x S \ soporte x T =
      univ.filter (fun p => (∀ i, clase x p = some i → i ∈ S) ∧
                           ¬ (∀ i, clase x p = some i → i ∈ T)) := by
    ext p
    simp [soporte,Wick.eleva]
  rw [h,Wick.lista,Finset.prod_filter,
      ← (num x).prod_comp (fun p => if (∀ i, clase x p = some i → i ∈ S) ∧
          ¬ (∀ i, clase x p = some i → i ∈ T) then Wick.forma (pendiente x p) else 1),
      Fintype.prod_option,Fintype.prod_sigma]
  have he : (∏ i : Fin m, if i ∈ S ∧ i ∉ T then pol (x i) else 1) = trozo x (S \ T) := by
    have hf : univ.filter (fun i => i ∈ S ∧ i ∉ T) = S \ T := by ext i; simp
    rw [← Finset.prod_filter,hf,trozo]
  rw [← he]
  simp [clase,pendiente,pol,ite_pow]

theorem extrae (S : Finset (Fin m)) :
    wick (varV * trozo x S) =
    ∑ T ∈ S.powerset, masa x T * wick (trozo x (S \ T)) := by
  have hs : num x none ∈ soporte x S ∧ Wick.entero (Wick.mismo (clase x)) (soporte x S) :=
    (mem_filter.mp (Wick.alza (clase x) (marcaUnica x) S)).2
  rw [← dentro,Wick.abiertaConexa (pendiente x) hs.2 hs.1]
  symm
  refine sum_bij' (fun T _ => soporte x T) (fun v _ => Wick.baja (clase x) v)
    ?_ ?_ (fun T _ => Wick.desciende (clase x) (todos x) T) ?_ ?_
  · intro T hT
    have ht := (mem_filter.mp (Wick.alza (clase x) (marcaUnica x) T)).2
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_,ht⟩
    intro p hp
    exact mem_filter.mpr ⟨mem_univ _,fun i hi =>
      (mem_powerset.mp hT) ((mem_filter.mp hp).2 i hi)⟩
  · intro v hv
    have hh : v ⊆ soporte x S := mem_powerset.mp (mem_filter.mp hv).1
    refine mem_powerset.mpr fun i hi => ?_
    obtain ⟨p,hp,he⟩ := mem_image.mp (mem_filter.mp hi).2
    exact (mem_filter.mp (hh hp)).2 i he
  · intro v hv
    exact Wick.reconstruye (clase x) (marcaUnica x)
      (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ v),(mem_filter.mp hv).2⟩)
  intro T _
  rw [← diferencia x S T]
  rfl

variable (y : Lista l) (e : Fin m → Fin l) (he : Function.Injective e)
    (hx : ∀ i, y (e i) = x i)

include he hx in
theorem prodImagen (S : Finset (Fin m)) :
    trozo y (S.image e) = trozo x S := by
  rw [trozo,prod_image he.injOn,trozo]
  exact prod_congr rfl fun i _ => by rw [hx]

theorem potencias (S : Finset (Fin m)) :
    (S.image e).powerset = S.powerset.image (Finset.image e) := by
  ext U
  rw [mem_powerset,mem_image]
  constructor
  · intro hu
    refine ⟨S.filter (fun i => e i ∈ U),mem_powerset.mpr (filter_subset _ _),?_⟩
    ext j
    constructor
    · intro hj
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
      exact (mem_filter.mp hi).2
    intro hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp (hu hj)
    exact mem_image.mpr ⟨i,mem_filter.mpr ⟨hi,hj⟩,rfl⟩
  rintro ⟨U,hU,rfl⟩
  exact image_subset_image (mem_powerset.mp hU)

include he hx in
theorem renumera (S : Finset (Fin m)) : masa y (S.image e) = masa x S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    have hy := extrae y (S.image e)
    rw [prodImagen x y e he hx,potencias e,sum_image (Finset.image_injective he).injOn] at hy
    have h : (∑ T ∈ S.powerset,
        (masa y (T.image e) - masa x T) * wick (trozo x (S \ T))) = 0 := by
      simp only [sub_mul,sum_sub_distrib]
      rw [← extrae,hy,sub_eq_zero]
      refine sum_congr rfl fun T _ => ?_
      rw [← Finset.image_sdiff S T he,prodImagen x y e he hx]
    rw [sum_eq_single_of_mem S (mem_powerset.mpr (Subset.rfl))] at h
    · simpa [trozo,wick_uno,sub_eq_zero] using h
    intro T hT hn
    have ht := mem_powerset.mp hT
    rw [ih T ⟨ht,fun h' => hn (Subset.antisymm ht h')⟩,sub_self,zero_mul]

theorem conserva : Compatible conexa := by
  intro m x S
  let e : Fin S.card → Fin m := fun i => (S.orderIsoOfFin rfl i).val
  have he : Function.Injective e := fun i j h =>
    (S.orderIsoOfFin rfl).injective (Subtype.ext h)
  have hs : univ.image e = S := by
    ext i
    constructor
    · intro hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact (S.orderIsoOfFin rfl j).property
    intro hi
    obtain ⟨j,hj⟩ := (S.orderIsoOfFin rfl).surjective ⟨i,hi⟩
    exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩
  have h := renumera (sublista S x) x e he (fun _ => rfl) univ
  rw [hs] at h
  exact h

theorem grafos (h : Catalogada conexa) (G : ℕ) : ReinasC2Campo.Marca.Componentes G :=
  componentes conserva h G

end
end ReinasC2Conjunto.Marca
