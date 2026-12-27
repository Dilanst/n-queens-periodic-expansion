import ReinasC2Campo
import ReinasCatalogo.Piernas

/-! El producto de formas axiales y la recurrencia de puertos.
La pendiente t = 0 abre la marca y las pendientes 1 y -1 dan los dos ejes. -/
namespace ReinasC2Radios.Wick
open Polynomial Finset ReinasMarca
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3000

def forma (x : ℝ) : PolVW := X + C (C x * X)

def eje := gaussFormal (C (1/4:ℝ))

theorem separa (x : ℝ) (p : PolVW) :
    eje (forma x * p) = eje (X * p) + C x * X * eje p := by
  rw [forma,add_mul,eje,map_add,← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]

theorem base (k : ℕ) : eje (X^k) = C (momentoG (1/4:ℝ) k) := by
  have h : (X:PolVW)^k = monomial k 1 := by rw [← C_mul_X_pow_eq_monomial,map_one,one_mul]
  rw [eje,h,gauss_monomio,mul_one,momento_mapa]

variable {ι : Type} [DecidableEq ι] (f : ι → ℝ)

def lista (s : Finset ι) := ∏ i ∈ s, forma (f i)

theorem agrega {i : ι} {s : Finset ι} (hi : i ∉ s) :
    lista f (insert i s) = forma (f i) * lista f s := prod_insert hi

theorem quita {i j : ι} {s : Finset ι} (hi : i ∉ s) (hj : j ∈ s) :
    lista f ((insert i s).erase j) = forma (f i) * lista f (s.erase j) := by
  have h : j ≠ i := fun e => hi (e ▸ hj)
  rw [Finset.erase_insert_of_ne h.symm,agrega f (fun h => hi (mem_of_mem_erase h))]

theorem derivaV (s : Finset ι) :
    Polynomial.derivative (lista f s) = ∑ i ∈ s, lista f (s.erase i) := by
  induction s using Finset.induction_on with
  | empty => simp [lista]
  | @insert i s hi ih =>
    have h : Polynomial.derivative (forma (f i)) = 1 := by simp [forma]
    rw [agrega f hi,derivative_mul,h,one_mul,ih,sum_insert hi,erase_insert hi,mul_sum]
    exact congrArg (_ + ·) (sum_congr rfl fun j hj => (quita f hi hj).symm)

def momento (k : ℕ) (s : Finset ι) := eje (X^k * lista f s)

theorem abre {i : ι} {s : Finset ι} (hi : i ∉ s) (k : ℕ) :
    momento f k (insert i s) = momento f (k+1) s + C (f i) * X * momento f k s := by
  unfold momento
  rw [agrega f hi,mul_left_comm,separa,pow_succ',mul_assoc X]

theorem derivaW (s : Finset ι) (k : ℕ) :
    Polynomial.derivative (momento f k s) = ∑ i ∈ s, C (f i) * momento f k (s.erase i) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp [momento,lista,base]
  | @insert i s hi ih =>
    rw [abre f hi k,map_add,ih,derivative_mul,derivative_mul,derivative_C,derivative_X,
       zero_mul,mul_one,zero_add,ih,sum_insert hi,erase_insert hi,mul_sum]
    rw [add_left_comm,← sum_add_distrib]
    apply congrArg (C (f i) * momento f k s + ·)
    apply sum_congr rfl
    intro j hj
    have h : j ≠ i := fun e => hi (e ▸ hj)
    rw [Finset.erase_insert_of_ne h.symm,abre f (fun h => hi (mem_of_mem_erase h))]
    ring

theorem conW (s : Finset ι) :
    wick (varW * lista f s) = (∑ j ∈ s, f j * wick (lista f (s.erase j))) / 2 := by
  have hx : Polynomial.derivative (eje (lista f s)) =
      ∑ i ∈ s, C (f i) * eje (lista f (s.erase i)) := by
    simpa only [momento,pow_zero,one_mul] using derivaW f s 0
  have h := gauss_ibp (1/2:ℝ) 2 (by norm_num) (eje (lista f s))
  rw [hx,map_sub,map_sum,mul_assoc] at h
  simp only [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul] at h
  unfold wick varW
  rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul]
  unfold eje at h
  linarith

def cruce (x y : ℝ) := 1/4 + x*y/2

theorem abrePuerto (x : ℝ) (s : Finset ι) :
    wick (forma x * lista f s) =
    ∑ j ∈ s, cruce x (f j) * wick (lista f (s.erase j)) := by
  have h : wick (X * lista f s) = (∑ j ∈ s, wick (lista f (s.erase j))) / 4 := by
    change wick (varV * lista f s) = _
    rw [ReinasC2Campo.Marca.extraeV,derivaV]
    exact congrArg (· / 4) (map_sum wickLineal _ s)
  have hc (p : PolVW) : wick (C (C x) * p) = x * wick p := by
    unfold wick
    rw [← Polynomial.smul_eq_C_mul,map_smul,smul_eq_mul,← Polynomial.smul_eq_C_mul,
        map_smul,smul_eq_mul]
  rw [forma,add_mul,map_mul,mul_assoc,wick_suma,h,hc]
  change _ + x * wick (varW * lista f s) = _
  rw [conW,Finset.sum_div,Finset.sum_div,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun j _ => by unfold cruce; ring

omit [DecidableEq ι] in
theorem impar (s : Finset ι) (hp : Odd s.card) :
    wick (lista f s) = 0 := by
  apply wick_anula_impar
  have he (x : ℝ) : reflejo (forma x) = (-1:PolVW) * forma x := by
    rw [forma,map_add,reflejo_v,show C (C x * X) = (C (C x) : PolVW) * C X from map_mul _ _ _,
      map_mul,reflejo_real,reflejo_w]
    ring
  unfold lista
  rw [map_prod]
  have hpow : (-1:PolVW)^s.card = -1 := by
    rcases hp with ⟨k,hk⟩
    rw [hk,pow_succ,pow_mul]
    norm_num
  simp_rw [he]
  rw [prod_mul_distrib,prod_const,hpow]
  ring

variable {d : ℕ}

theorem lee (f : Fin d → ℝ) (p : ℕ) (u : Finset (Fin d)) (h : u.card = 2*p) :
    wick (lista f u) = ReinasCatalogo.Piernas.wick (fun i j => cruce (f i) (f j)) p u := by
  induction p generalizing u with
  | zero =>
    have hu : u = ∅ := card_eq_zero.mp (by omega)
    simp [hu,lista,wick_uno,ReinasCatalogo.Piernas.wick]
  | succ p ih =>
    have ha : u.Nonempty := card_pos.mp (by omega)
    let i := u.min' ha
    have hi : i ∈ u := min'_mem u ha
    have he : lista f u = forma (f i) * lista f (u.erase i) := by
      simpa only [insert_erase hi] using (agrega f (not_mem_erase i u))
    rw [he,abrePuerto,ReinasCatalogo.Piernas.wick,dif_pos ha]
    dsimp only
    apply sum_congr rfl
    intro j hj
    rw [ih _ (by rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega)]

theorem conMarca (f : Fin d → ℝ) (p : ℕ) (u : Finset (Fin d)) (h : u.card = 2*p+1) :
    wick (varV * lista f u) =
    (∑ j ∈ u, ReinasCatalogo.Piernas.wick (fun i j => cruce (f i) (f j)) p (u.erase j)) / 4 := by
  have hf : forma 0 = varV := by simp [forma,varV]
  rw [← hf,abrePuerto,Finset.sum_div]
  refine sum_congr rfl fun j hj => ?_
  rw [lee f p _ (by rw [card_erase_of_mem hj]; omega),cruce]
  ring

theorem especial :
    cruce 1 1 = 3/4 ∧ cruce (-1) (-1) = 3/4 ∧
    cruce 1 (-1) = -(1/4) ∧ cruce (-1) 1 = -(1/4) ∧
    ∀ t, cruce 0 t = 1/4 := by
  norm_num [cruce]


section Involuciones

/-- Los puertos ajenos al soporte quedan fijos, como en el catálogo. -/
def pareos (u : Finset (Fin d)) : Finset (Fin d → Fin d) :=
  univ.filter fun σ => ∀ x, σ (σ x) = x ∧ (σ x ≠ x ↔ x ∈ u)

def factor (F : Fin d → Fin d → ℝ) (σ : Fin d → Fin d) (x : Fin d) :=
  if x < σ x then F x (σ x) else 1

def valor (F : Fin d → Fin d → ℝ) (u : Finset (Fin d)) (σ : Fin d → Fin d) :=
  ∏ x ∈ u, factor F σ x

def pon (i j : Fin d) (σ : Fin d → Fin d) (x : Fin d) :=
  if x = i then j else if x = j then i else σ x

def borra (i j : Fin d) (σ : Fin d → Fin d) (x : Fin d) :=
  if x = i then i else if x = j then j else σ x

variable {u : Finset (Fin d)} {σ : Fin d → Fin d} {i j : Fin d}

theorem test : σ ∈ pareos u ↔ ∀ x, σ (σ x) = x ∧ (σ x ≠ x ↔ x ∈ u) := by
  simp [pareos]

theorem companero (hσ : σ ∈ pareos u) (hi : i ∈ u) : σ i ∈ u.erase i := by
  have h := test.mp hσ
  have hne := (h i).2.mpr hi
  exact mem_erase.mpr ⟨hne,(h (σ i)).2.mp (by rw [(h i).1]; exact hne.symm)⟩

theorem borraBien (hσ : σ ∈ pareos u) (he : σ i = j) :
    borra i j σ ∈ pareos ((u.erase i).erase j) := by
  have h := test.mp hσ
  have hj : σ j = i := he ▸ (h i).1
  refine test.mpr fun x => ?_
  by_cases hx : x = i
  · subst x
    simp [borra]
  by_cases hy : x = j
  · subst x
    simp [borra,hx]
  have a : σ x ≠ i := by
    intro hxi
    exact hy ((h x).1.symm.trans (by rw [hxi,he]))
  have b : σ x ≠ j := by
    intro hxj
    exact hx ((h x).1.symm.trans (by rw [hxj,hj]))
  simp only [borra,if_neg hx,if_neg hy,if_neg a,if_neg b,(h x).1,mem_erase]
  exact ⟨trivial,by simpa [hx,hy] using (h x).2⟩

theorem fuera (hσ : σ ∈ pareos ((u.erase i).erase j)) : σ i = i ∧ σ j = j := by
  have h := test.mp hσ
  constructor
  · by_contra hh
    exact (not_mem_erase i u) (mem_erase.mp ((h i).2.mp hh)).2
  by_contra hh
  exact (not_mem_erase j _) ((h j).2.mp hh)

theorem ponBien (hσ : σ ∈ pareos ((u.erase i).erase j)) (hi : i ∈ u)
    (hj : j ∈ u.erase i) : pon i j σ ∈ pareos u := by
  have h := test.mp hσ
  obtain ⟨hji,hj'⟩ := mem_erase.mp hj
  obtain ⟨h₀,h₁⟩ := fuera hσ
  refine test.mpr fun x => ?_
  by_cases hx : x = i
  · subst x
    simp [pon,hji,hi]
  by_cases hy : x = j
  · subst x
    simp [pon,hji,hji.symm,hj']
  have a : σ x ≠ i := by
    intro hxi
    exact hx ((h x).1.symm.trans (by rw [hxi,h₀]))
  have b : σ x ≠ j := by
    intro hxj
    exact hy ((h x).1.symm.trans (by rw [hxj,h₁]))
  have hm : σ x ≠ x ↔ x ∈ u := by simpa [hx,hy] using (h x).2
  simp only [pon,if_neg hx,if_neg hy,if_neg a,if_neg b,(h x).1]
  exact ⟨trivial,hm⟩

theorem pago (F : Fin d → Fin d → ℝ) (hi : i ∈ u) (hj : j ∈ u.erase i)
    (hij : i < j) (hσ : σ ∈ pareos u) (he : σ i = j) :
    valor F u σ = F i j * valor F ((u.erase i).erase j) (borra i j σ) := by
  have hj' : σ j = i := he ▸ (test.mp hσ i).1
  unfold valor
  rw [← mul_prod_erase _ _ hi,← mul_prod_erase _ _ hj]
  have a : factor F σ i = F i j := by simp [factor,he,hij]
  have b : factor F σ j = 1 := by simp [factor,hj',not_lt_of_ge hij.le]
  rw [a,b,one_mul]
  apply congrArg (F i j * ·)
  refine prod_congr rfl fun x hx => ?_
  have hxj := (mem_erase.mp hx).1
  have hxi := (mem_erase.mp (mem_erase.mp hx).2).1
  simp [factor,borra,hxj,hxi]

theorem fibra (F : Fin d → Fin d → ℝ) (hi : i ∈ u) (hj : j ∈ u.erase i)
    (hij : i < j) :
    (∑ σ ∈ pareos u with σ i = j, valor F u σ) =
    F i j * ∑ τ ∈ pareos ((u.erase i).erase j), valor F ((u.erase i).erase j) τ := by
  rw [mul_sum]
  refine sum_bij' (fun σ _ => borra i j σ) (fun τ _ => pon i j τ)
    (fun σ h => borraBien (mem_filter.mp h).1 (mem_filter.mp h).2)
    (fun τ h => mem_filter.mpr ⟨ponBien h hi hj,by simp [pon]⟩) ?_ ?_
    (fun σ h => pago F hi hj hij (mem_filter.mp h).1 (mem_filter.mp h).2)
  · intro σ h
    obtain ⟨hs,he⟩ := mem_filter.mp h
    have hj' : σ j = i := he ▸ (test.mp hs i).1
    funext x
    by_cases h₁ : x = i
    · simp [pon,h₁,he]
    by_cases h₂ : x = j
    · simp [pon,h₂,hj',hij.ne']
    simp [pon,borra,h₁,h₂]
  intro τ ht
  obtain ⟨hi',hj'⟩ := fuera ht
  funext x
  by_cases h₁ : x = i
  · simp [borra,h₁,hi']
  by_cases h₂ : x = j
  · simp [borra,h₂,hj',hij.ne']
  simp [borra,pon,h₁,h₂]

theorem involuciones (F : Fin d → Fin d → ℝ) (p : ℕ) (u : Finset (Fin d)) (h : u.card = 2*p) :
    ReinasCatalogo.Piernas.wick F p u = ∑ σ ∈ pareos u, valor F u σ := by
  induction p generalizing u with
  | zero =>
    have hu : u = ∅ := card_eq_zero.mp (by omega)
    have h0 : pareos (∅ : Finset (Fin d)) = {id} := by
      ext σ
      rw [test,mem_singleton]
      constructor
      · intro he
        funext i
        change σ i = i
        by_contra hn
        exact (not_mem_empty i) ((he i).2.mp hn)
      · rintro rfl
        simp
    rw [hu,h0,sum_singleton]
    simp [valor,ReinasCatalogo.Piernas.wick]
  | succ p ih =>
    have ha : u.Nonempty := card_pos.mp (by omega)
    let i := u.min' ha
    have hi : i ∈ u := min'_mem u ha
    have hh : ∀ σ ∈ pareos u, σ i ∈ u.erase i := fun _ hs => companero hs hi
    rw [ReinasCatalogo.Piernas.wick,dif_pos ha,← sum_fiberwise_of_maps_to (s:=pareos u) (g:=fun σ : Fin d → Fin d => σ i) hh (valor F u)]
    dsimp only
    refine sum_congr rfl fun j hj => ?_
    have hij : i < j := lt_of_le_of_ne (min'_le u j (mem_erase.mp hj).2) (mem_erase.mp hj).1.symm
    rw [fibra F hi hj hij,ih _ (by rw [card_erase_of_mem hj,card_erase_of_mem hi]; omega)]

theorem completa (f : Fin d → ℝ) (p : ℕ) (u : Finset (Fin d)) (h : u.card = 2*p) :
    wick (lista f u) =
      ∑ σ ∈ pareos u, valor (fun i j => cruce (f i) (f j)) u σ :=
  (lee f p u h).trans (involuciones _ _ _ h)


theorem paridad (u : Finset (Fin d)) (σ : Fin d → Fin d) (hσ : σ ∈ pareos u) :
    ∃ p : ℕ, u.card = 2*p := by
  induction u using Finset.strongInductionOn generalizing σ with
  | _ u ih =>
    rcases u.eq_empty_or_nonempty with h|⟨i,hi⟩
    · exact ⟨0,by simp [h]⟩
    have hj := companero hσ hi
    have hh : (u.erase i).erase (σ i) ⊂ u :=
      Finset.ssubset_of_subset_of_ssubset (erase_subset _ _) (erase_ssubset hi)
    obtain ⟨p,hp⟩ := ih _ hh _ (borraBien hσ (rfl : σ i = σ i))
    rw [card_erase_of_mem hj,card_erase_of_mem hi] at hp
    have := card_pos.mpr (show (u.erase i).Nonempty from ⟨_,hj⟩)
    rw [card_erase_of_mem hi] at this
    exact ⟨p+1,by omega⟩

theorem sinCorte (f : Fin d → ℝ) (u : Finset (Fin d)) :
    wick (lista f u) =
      ∑ σ ∈ pareos u, valor (fun i j => cruce (f i) (f j)) u σ := by
  rcases Nat.even_or_odd u.card with he|ho
  · obtain ⟨p,hp⟩ := he
    exact completa f p u (by omega)
  have h : pareos u = ∅ := eq_empty_of_forall_not_mem fun σ hs => by
    obtain ⟨p,hp⟩ := paridad _ _ hs
    obtain ⟨j,hj⟩ := ho
    omega
  rw [h,sum_empty,impar f u ho]

end Involuciones

section Componentes

/- B identifica puertos del mismo nudo. La marca lleva su propia etiqueta.
La saturación exige que los nudos se conserven enteros. -/
variable {B : Fin d → Fin d → Prop} {a : Fin d} {u v : Finset (Fin d)}
  {σ τ : Fin d → Fin d}

def entero (B : Fin d → Fin d → Prop) (v : Finset (Fin d)) :=
  ∀ x ∈ v, ∀ y, B x y → y ∈ v

def estable (σ : Fin d → Fin d) (v : Finset (Fin d)) := ∀ x ∈ v, σ x ∈ v

def parte (B : Fin d → Fin d → Prop) (a : Fin d) (u : Finset (Fin d)) (σ : Fin d → Fin d) :=
  u.filter fun x => ∀ t : Finset (Fin d), a ∈ t → entero B t → estable σ t → x ∈ t

def cabeza (B : Fin d → Fin d → Prop) (a : Fin d) (v : Finset (Fin d))
    (σ : Fin d → Fin d) := ∀ t : Finset (Fin d), t ⊆ v → a ∈ t →
    entero B t → estable σ t → v ⊆ t

def posibles (B : Fin d → Fin d → Prop) (a : Fin d) (u : Finset (Fin d)) :=
  u.powerset.filter fun v => a ∈ v ∧ entero B v

theorem propia (hu : entero B u) (ha : a ∈ u) (σ : Fin d → Fin d) :
    parte B a u σ ∈ posibles B a u := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (filter_subset _ _),
    mem_filter.mpr ⟨ha,fun t ht _ _ => ht⟩,?_⟩
  intro x hx y hxy
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨hu x hx y hxy,fun t ht he hs => he x (hx' t ht he hs) y hxy⟩

theorem interior (hσ : σ ∈ pareos u) (B : Fin d → Fin d → Prop) (a : Fin d) :
    estable σ (parte B a u σ) := by
  intro x hx
  obtain ⟨hx,hx'⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_of_mem_erase (companero hσ hx),
    fun t ht he hs => hs x (hx' t ht he hs)⟩

theorem interna (B : Fin d → Fin d → Prop) (a : Fin d)
    (u : Finset (Fin d)) (σ : Fin d → Fin d) : cabeza B a (parte B a u σ) σ := by
  intro t _ ht he hs x hx
  exact (mem_filter.mp hx).2 t ht he hs

theorem caracteriza (hu : entero B u) (ha : a ∈ u) (hv : v ∈ posibles B a u)
    (hσ : σ ∈ pareos u) :
    parte B a u σ = v ↔ estable σ v ∧ cabeza B a v σ := by
  constructor
  · rintro rfl
    exact ⟨interior hσ B a,interna _ _ _ _⟩
  rintro ⟨hs,hc⟩
  obtain ⟨_,ha',he⟩ := mem_filter.mp hv
  have hw : parte B a u σ ⊆ v := fun _ hx => (mem_filter.mp hx).2 v ha' he hs
  obtain ⟨_,hp,hep⟩ := mem_filter.mp (propia hu ha σ)
  exact Subset.antisymm hw (hc _ hw hp hep (interior hσ B a))

def corta (v : Finset (Fin d)) (σ : Fin d → Fin d) (x : Fin d) :=
  if x ∈ v then σ x else x

def junta (v : Finset (Fin d)) (σ τ : Fin d → Fin d) (x : Fin d) :=
  if x ∈ v then σ x else τ x

theorem fijo (hσ : σ ∈ pareos u) {x : Fin d} (hx : x ∉ u) : σ x = x := by
  by_contra h
  exact hx ((test.mp hσ x).2.mp h)

theorem cortaBien (hσ : σ ∈ pareos u) (hv : v ⊆ u) (hs : estable σ v) :
    corta v σ ∈ pareos v := by
  refine test.mpr fun x => ?_
  by_cases hx : x ∈ v
  · obtain ⟨hh,he⟩ := test.mp hσ x
    simp only [corta,if_pos hx,if_pos (hs x hx),hh]
    exact ⟨trivial,iff_of_true (he.mpr (hv hx)) hx⟩
  simp [corta,hx]

theorem resto (hσ : σ ∈ pareos u) (hs : estable σ v) : estable σ (u \ v) := by
  intro x hx
  obtain ⟨hu,hn⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨mem_of_mem_erase (companero hσ hu), fun h => hn ?_⟩
  simpa only [(test.mp hσ x).1] using hs _ h

theorem juntaBien (hv : v ⊆ u) (hσ : σ ∈ pareos v) (hτ : τ ∈ pareos (u \ v)) :
    junta v σ τ ∈ pareos u := by
  refine test.mpr fun x => ?_
  by_cases hx : x ∈ v
  · have hz : σ x ∈ v := mem_of_mem_erase (companero hσ hx)
    simp only [junta,if_pos hx,if_pos hz,(test.mp hσ x).1]
    exact ⟨trivial,iff_of_true ((test.mp hσ x).2.mpr hx) (hv hx)⟩
  by_cases hy : x ∈ u
  · have hy' := mem_sdiff.mpr ⟨hy,hx⟩
    have hz := (mem_sdiff.mp (mem_of_mem_erase (companero hτ hy'))).2
    simp only [junta,if_neg hx,if_neg hz,(test.mp hτ x).1]
    exact ⟨trivial,iff_of_true ((test.mp hτ x).2.mpr hy') hy⟩
  have hz := fijo hτ (x:=x) (fun h => hy (mem_sdiff.mp h).1)
  simp [junta,hx,hz,hy]

theorem cambiaCabeza (he : cabeza B a v σ) (h : ∀ x ∈ v, τ x = σ x) :
    cabeza B a v τ := by
  intro t ht ha hb hs
  apply he t ht ha hb
  intro x hx
  rw [← h x (ht hx)]
  exact hs x hx

/-- La pertenencia a un nudo y el emparejamiento generan la
componente del puerto a. El resto lleva emparejamientos arbitrarios. -/
def conexos (B : Fin d → Fin d → Prop) (a : Fin d) (v : Finset (Fin d)) :=
  (pareos v).filter (cabeza B a v)

theorem separaPeso (F : Fin d → Fin d → ℝ) (hv : v ⊆ u) (σ : Fin d → Fin d) :
    valor F u σ = valor F v (corta v σ) * valor F (u \ v) (corta (u \ v) σ) := by
  have h (s : Finset (Fin d)) : valor F s (corta s σ) = valor F s σ := by
    apply prod_congr rfl
    intro x hx
    simp only [factor,corta,if_pos hx]
  rw [h,h]
  unfold valor
  rw [mul_comm,prod_sdiff hv]

theorem arma (v : Finset (Fin d)) (hσ : σ ∈ pareos u) :
    junta v (corta v σ) (corta (u \ v) σ) = σ := by
  funext x
  by_cases hx : x ∈ v
  · simp only [junta,corta,if_pos hx]
  by_cases hy : x ∈ u
  · simp [junta,corta,hx,hy]
  simp [junta,corta,hx,hy,fijo hσ hy]

theorem vuelve (hσ : σ ∈ pareos v) (hτ : τ ∈ pareos (u \ v)) :
    (corta v (junta v σ τ), corta (u \ v) (junta v σ τ)) = (σ,τ) := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · by_cases hx : x ∈ v
    · simp [corta,junta,hx]
    simp [corta,hx,fijo hσ hx]
  by_cases hx : x ∈ u \ v
  · have hn := (mem_sdiff.mp hx).2
    simp only [corta,junta,if_pos hx,if_neg hn]
  simp [corta,hx,fijo hτ hx]

theorem unaParte (F : Fin d → Fin d → ℝ) (hu : entero B u) (ha : a ∈ u)
    (hv : v ∈ posibles B a u) :
    (∑ σ ∈ pareos u with parte B a u σ = v, valor F u σ) =
    (∑ τ ∈ conexos B a v, valor F v τ) * ∑ ρ ∈ pareos (u \ v), valor F (u \ v) ρ := by
  have hv' : v ⊆ u := mem_powerset.mp (mem_filter.mp hv).1
  rw [sum_mul_sum,← sum_product']
  refine sum_bij' (fun σ _ => (corta v σ,corta (u \ v) σ))
    (fun στ _ => junta v στ.1 στ.2) ?_ ?_ ?_ ?_ (fun σ _ => separaPeso F hv' σ)
  · intro σ h
    obtain ⟨hs,hvσ⟩ := mem_filter.mp h
    obtain ⟨he,hc⟩ := (caracteriza hu ha hv hs).mp hvσ
    exact mem_product.mpr ⟨mem_filter.mpr ⟨cortaBien hs hv' he,cambiaCabeza hc
        (fun x hx => if_pos hx)⟩,cortaBien hs sdiff_subset (resto hs he)⟩
  · rintro ⟨σ,τ⟩ h
    obtain ⟨hs,hτ⟩ := mem_product.mp h
    obtain ⟨hp,hc⟩ := mem_filter.mp hs
    have hq := juntaBien hv' hp hτ
    refine mem_filter.mpr ⟨hq,(caracteriza hu ha hv hq).mpr ⟨?_,cambiaCabeza hc ?_⟩⟩
    · intro x hx
      simpa only [junta,if_pos hx] using (show σ x ∈ v from mem_of_mem_erase (companero hp hx))
    intro x hx
    exact if_pos hx
  · intro σ h
    exact arma v (mem_filter.mp h).1
  · rintro ⟨σ,τ⟩ h
    obtain ⟨hs,hτ⟩ := mem_product.mp h
    exact vuelve (mem_filter.mp hs).1 hτ

theorem descompone (F : Fin d → Fin d → ℝ) (hu : entero B u) (ha : a ∈ u) :
    (∑ σ ∈ pareos u, valor F u σ) =
    ∑ v ∈ posibles B a u,
    (∑ τ ∈ conexos B a v, valor F v τ) * ∑ ρ ∈ pareos (u \ v), valor F (u \ v) ρ := by
  rw [← sum_fiberwise_of_maps_to (g:=parte B a u) (t:=posibles B a u) (fun σ _ => propia hu ha σ)]
  exact sum_congr rfl fun v hv => unaParte F hu ha hv

theorem marcado (f : Fin d → ℝ) (p : ℕ) (h : u.card = 2*p)
    (hu : entero B u) (ha : a ∈ u) :
    wick (lista f u) =
    ∑ v ∈ posibles B a u,
    (∑ τ ∈ conexos B a v, valor (fun i j => cruce (f i) (f j)) v τ) *
      ∑ ρ ∈ pareos (u \ v), valor (fun i j => cruce (f i) (f j)) (u \ v) ρ :=
  (completa f p u h).trans (descompone _ hu ha)

theorem abiertaConexa (f : Fin d → ℝ) (hu : entero B u) (ha : a ∈ u) :
    wick (lista f u) =
    ∑ v ∈ posibles B a u,
    (∑ τ ∈ conexos B a v, valor (fun i j => cruce (f i) (f j)) v τ) *
      wick (lista f (u \ v)) := by
  rw [sinCorte,descompone _ hu ha]
  refine sum_congr rfl fun v _ => ?_
  rw [sinCorte]

end Componentes

section Nudos
variable {m : ℕ} (ν : Fin d → Option (Fin m)) {a : Fin d}

/-- La marca es la clase none. Una elección de nudos se eleva
a sus puertos junto con la marca. -/
def mismo (x y : Fin d) := ν x = ν y

def eleva (S : Finset (Fin m)) :=
  univ.filter fun x => ∀ i, ν x = some i → i ∈ S

def baja (v : Finset (Fin d)) :=
  univ.filter fun i => some i ∈ v.image ν

theorem alza (ha : ν a = none) (S : Finset (Fin m)) :
    eleva ν S ∈ posibles (mismo ν) a univ := by
  refine mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),?_,?_⟩
  · simp [eleva,ha]
  intro x hx y hxy
  exact mem_filter.mpr ⟨mem_univ _,fun i hi => (mem_filter.mp hx).2 i ((show ν x = ν y from hxy).trans hi)⟩

theorem desciende (hν : Function.Surjective ν) (S : Finset (Fin m)) :
    baja ν (eleva ν S) = S := by
  ext i
  simp only [baja,mem_filter,mem_univ,true_and,mem_image]
  constructor
  · rintro ⟨x,hx,hi⟩
    exact (mem_filter.mp hx).2 i hi
  intro hi
  obtain ⟨x,hx⟩ := hν (some i)
  refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,hx⟩
  intro y hy
  rw [Option.some.inj (hy.symm.trans hx)]
  exact hi

theorem reconstruye (ha : ν a = none) {v : Finset (Fin d)}
    (hv : v ∈ posibles (mismo ν) a univ) :
    eleva ν (baja ν v) = v := by
  obtain ⟨_,hm,hb⟩ := mem_filter.mp hv
  ext x
  constructor
  · intro hx
    cases he : ν x with
    | none => exact hb a hm x (ha.trans he.symm)
    | some i =>
      obtain ⟨y,hy,hi⟩ := mem_image.mp (mem_filter.mp ((mem_filter.mp hx).2 i he)).2
      exact hb y hy x (hi.trans he.symm)
  intro hx
  exact mem_filter.mpr ⟨mem_univ _,fun i hi => mem_filter.mpr ⟨mem_univ _,mem_image.mpr ⟨x,hx,hi⟩⟩⟩

def abierta (a : Fin d) (f : Fin d → ℝ) (S : Finset (Fin m)) :=
  (∑ τ ∈ conexos (mismo ν) a (eleva ν S),
      valor (fun i j => cruce (f i) (f j)) (eleva ν S) τ) *
    wick (lista f (univ \ eleva ν S))

theorem porNudos (hν : Function.Surjective ν) (ha : ν a = none) (f : Fin d → ℝ) :
    wick (lista f univ) = ∑ S ∈ (univ : Finset (Fin m)).powerset, abierta ν a f S := by
  rw [abiertaConexa f (B:=mismo ν) (fun _ _ y _ => mem_univ y) (mem_univ a)]
  symm
  refine sum_bij' (fun S _ => eleva ν S) (fun v _ => baja ν v)
    (fun S _ => alza ν ha S) (fun _ _ => mem_powerset.mpr (subset_univ _))
    (fun S _ => desciende ν hν S) (fun _ h => reconstruye ν ha h) (fun _ _ => rfl)

/-- Conserva la media exacta de todas las posiciones de la componente,
sin suponer que las decoraciones tengan pesos idénticos. -/
theorem factorial (F : Finset (Fin m) → ℝ) :
    (∑ S ∈ (univ : Finset (Fin m)).powerset, F S) / m.factorial =
    ∑ k ∈ range (m+1),
      ((∑ S ∈ powersetCard k (univ : Finset (Fin m)), F S) / (m.choose k : ℝ)) /
      ((k.factorial:ℝ) * (m-k).factorial) := by
  rw [sum_powerset,card_univ,Fintype.card_fin,Finset.sum_div]
  refine sum_congr rfl fun k hk => ?_
  have he : (m.choose k:ℝ) * ((k.factorial:ℝ) * (m-k).factorial) = m.factorial := by
    rw [← mul_assoc]
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt_succ (mem_range.mp hk))
  rw [← div_mul_eq_div_div,he]

theorem componenteMarcada (hν : Function.Surjective ν) (ha : ν a = none) (f : Fin d → ℝ) :
    wick (lista f univ) / m.factorial =
    ∑ k ∈ range (m+1),
      ((∑ S ∈ powersetCard k (univ : Finset (Fin m)), abierta ν a f S) / (m.choose k : ℝ)) /
      ((k.factorial:ℝ) * (m-k).factorial) := by
  rw [porNudos ν hν ha,factorial]

end Nudos

section Firmas

open ReinasC2Campo.Marca (mixta ajuste lineal)
open ReinasC2Gamma.Raiz (Respuesta)

/-- Primero se retira de una respuesta la suma de sus vacantes.
Después se identifica la parte común al compartir los ejes. -/
def axial (R C : Finset ℕ) (e : Finset ℕ) := e ∩ (R ∪ C)

def cambio (R C : Finset ℕ) (F : Respuesta) : Respuesta := fun e a g =>
  F e a g - F (axial R C e) a g - ∑ i ∈ e \ axial R C e, F {i} a g

theorem separaMixta (R C : Finset ℕ) (x y : ℕ) (F : Respuesta)
    (e : Finset ℕ) (a g : ℕ) :
    mixta R C x y F e a g =
    cambio R C F e a g + mixta R C x y F (axial R C e) a g := by
  have h : axial R C e ⊆ e := inter_subset_left
  have he : (∑ i ∈ e \ axial R C e, F {i} a g) =
      ∑ i ∈ e \ axial R C e, ajuste R C x y F i a g := by
    refine sum_congr rfl fun i hi => ?_
    have hn : i ∉ R ∪ C := fun h => (mem_sdiff.mp hi).2 (mem_inter.mpr ⟨(mem_sdiff.mp hi).1,h⟩)
    rw [ajuste,if_neg (fun h => hn (mem_union_left _ h)),if_neg (fun h => hn (mem_union_right _ h))]
  simp only [mixta,Pi.sub_apply,lineal,cambio,he]
  have hs := sum_sdiff h (f:=fun i => ajuste R C x y F i a g)
  rw [← hs]
  ring

theorem dosRespuestas (R C : Finset ℕ) (x y : ℕ) (F : Respuesta)
    (u : Finset (Finset ℕ)) (p : Finset ℕ → ℂ) (a g : ℕ) :
    (∑ e ∈ u, p e * mixta R C x y F e a g) =
      (∑ e ∈ u, p e * cambio R C F e a g) +
      ∑ r ∈ u.image (axial R C),
        (∑ e ∈ u with axial R C e = r, p e) * mixta R C x y F r a g := by
  conv_lhs =>
    arg 2
    ext e
    rw [separaMixta,mul_add]
  rw [sum_add_distrib]
  apply congrArg ((∑ e ∈ u, p e * cambio R C F e a g) + ·)
  rw [← sum_fiberwise_of_maps_to (g:=axial R C) (s:=u) (t:=u.image (axial R C))
    (fun _ he => mem_image_of_mem _ he) (fun e => p e * mixta R C x y F (axial R C e) a g)]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun e he => by rw [(mem_filter.mp he).2]

end Firmas

end
end ReinasC2Radios.Wick
