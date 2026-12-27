import ReinasFormulas.FondoTresE

/-! # El fondo sin marca en el coste tres: suma en las listas -/
namespace ReinasTercero.FondoTres
open Finset ReinasMarca ReinasCoste ReinasCoste.Diagrama ReinasConjunto ReinasC2Radios
open ReinasC2Conjunto.Marca
open ReinasC2Filas.Vacio
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000

variable {m : ℕ}

local notation "ft_p" => ReinasC2Conjunto.Marca.coste

/-! ## 1. Partir una lista en dos trozos -/

/-- La suma en las listas y en sus trozos de coste b es una convolución de bloques. -/
theorem ft_bloque (F : Lectura) (b c m : ℕ) :
    (∑ x ∈ listas m (b+c), precio x * ∑ S ∈ (univ : Finset (Fin m)).powerset,
      if ft_p x S = b then F S.card (sublista S x) * wick (resto x S) else 0) / m.factorial =
    ∑ k ∈ range (m+1), bloque F k b * bloque bruto (m-k) c := by
  have h (S : Finset (Fin m)) : (∑ x ∈ listas m (b+c), precio x *
      if ft_p x S = b then F S.card (sublista S x) * wick (resto x S) else 0) =
      pesoTotal F S.card b * pesoTotal bruto (univ \ S).card c := by
    unfold pesoTotal bruto
    rw [← distribuye b c S (F S.card),sum_filter]
    exact sum_congr rfl fun x _ => by split_ifs <;> ring
  simp only [mul_sum]
  rw [sum_comm]
  simp_rw [h]
  rw [Wick.factorial]
  refine sum_congr rfl fun k hk => ?_
  have hk' : k ≤ m := by have := mem_range.mp hk; omega
  have hc : (m.choose k : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hk').ne'
  have aux (S : Finset (Fin m)) (hS : S ∈ powersetCard k univ) :
      pesoTotal F S.card b * pesoTotal bruto (univ \ S).card c = pesoTotal F k b * pesoTotal bruto (m-k) c := by
    rw [Finset.card_sdiff (subset_univ S),card_univ,Fintype.card_fin,(mem_powersetCard.mp hS).2]
  rw [sum_congr rfl aux,sum_const,card_powersetCard,card_univ,Fintype.card_fin,nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc]
  unfold bloque
  rw [div_mul_div_comm]

theorem ft_convolucion (F : Lectura) (b c : ℕ) :
    ∑ m ∈ range (b+c+1), (∑ x ∈ listas m (b+c), precio x * ∑ S ∈ (univ : Finset (Fin m)).powerset,
      if ft_p x S = b then F S.card (sublista S x) * wick (resto x S) else 0) / m.factorial =
    suma F b * suma bruto c := by
  rw [← triangulo F bruto b c]
  exact sum_congr rfl fun m _ => ft_bloque F b c m

/-! ## 2. Los trozos de un trozo -/

theorem ft_wSub (x : Lista m) (S : Finset (Fin m)) : ft_w x S = wick (ejes (sublista S x)) := by
  unfold ft_w
  rw [show ejes (sublista S x) = trozo x S from prodSub pol _ _]

/-- Leer un trozo Q de la sublista de S es leer su imagen en la lista entera. -/
theorem ft_leeSub {M : Type} [CommMonoid M] (f : Nudo → M) (x : Lista m) (S : Finset (Fin m))
    (Q : Finset (Fin S.card)) :
    ∏ i ∈ Q, f (sublista S x i) = ∏ i ∈ Q.map (S.orderEmbOfFin rfl).toEmbedding, f (x i) := by
  rw [prod_map]; rfl

theorem ft_hSub (x : Lista m) (S : Finset (Fin m)) : ft_h x S = ft_h (sublista S x) univ := by
  let e := (S.orderEmbOfFin rfl).toEmbedding
  have he : (univ : Finset (Fin S.card)).map e = S := by
    ext i
    simp only [e,mem_map,mem_univ,true_and,RelEmbedding.coe_toEmbedding]
    have := Finset.range_orderEmbOfFin S rfl
    constructor
    · rintro ⟨j,rfl⟩; exact Finset.orderEmbOfFin_mem S rfl j
    · intro hi
      have : i ∈ Set.range (S.orderEmbOfFin rfl) := by rw [this]; exact hi
      exact this
  have hp (Q : Finset (Fin S.card)) : ft_p (sublista S x) Q = ft_p x (Q.map e) := by
    unfold ReinasC2Conjunto.Marca.coste
    rw [sum_map]; rfl
  have hw (Q : Finset (Fin S.card)) : ft_w (sublista S x) Q = ft_w x (Q.map e) :=
    congrArg wick (ft_leeSub pol x S Q)
  unfold ft_h
  symm
  refine sum_bij (fun Q _ => Q.map e) ?_ ?_ ?_ ?_
  · intro Q _
    have h := map_subset_map (f := e).mpr (subset_univ Q)
    rw [he] at h
    exact mem_powerset.mpr h
  · intro Q _ R _ h
    exact map_injective e h
  · intro R hR
    rw [mem_powerset] at hR
    refine ⟨univ.filter fun i => e i ∈ R,mem_powerset.mpr (subset_univ _),?_⟩
    ext i
    simp only [mem_map,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨j,h,rfl⟩; exact h
    · intro hi
      have : i ∈ (univ : Finset (Fin S.card)).map e := by rw [he]; exact hR hi
      obtain ⟨j,_,rfl⟩ := mem_map.mp this
      exact ⟨j,hi,rfl⟩
  · intro Q _
    have c : (univ \ Q).map e = S \ Q.map e := by
      ext i
      have q : i ∈ S ↔ ∃ j, e j = i := by
        have q' : i ∈ S ↔ i ∈ (univ : Finset (Fin S.card)).map e := by rw [he]
        rw [q']; simp only [mem_map,mem_univ,true_and]
      rw [mem_sdiff,q]
      simp only [mem_map,mem_sdiff,mem_univ,true_and]
      constructor
      · rintro ⟨j,h,rfl⟩
        exact ⟨⟨j,rfl⟩,fun ⟨k,hk,q⟩ => h (e.injective q ▸ hk)⟩
      · rintro ⟨⟨j,rfl⟩,h⟩
        exact ⟨j,fun hj => h ⟨j,hj,rfl⟩,rfl⟩
    rw [hp,hw,hw,c]

/-! ## 3. El resultado -/

/-- La parte conexa de una lista de coste cuatro. -/
def ft_F : Lectura := fun _ y => wick (ejes y) - ft_h y univ/2

theorem ft_cuatro : suma ft_F 4 = ReinasC2Articulo.Fondo.vacio 2 := by
  rw [porListas]
  unfold suma bloque pesoTotal
  refine sum_congr rfl fun m _ => congrArg (· / (m.factorial:ℝ)) (sum_congr rfl fun y hy => ?_)
  have hy : y ∈ listas m (2*2) := hy
  obtain ⟨a⟩ := existeP y (g := 2) hy (by decide)
  have h := ft_conexa y (a := a) (mem_univ _) (enLista.mp hy)
  rw [← sumaPareos (g := 2) y hy a]
  simp only [conexaP,zonaTotal] at h
  rw [h]
  rfl

theorem ft_vacio : ReinasC2Articulo.Fondo.vacio 3 =
    suma bruto 6 - suma bruto 2 * suma bruto 4 + suma bruto 2^3/3 := by
  have h2 := ft_convolucion bruto 2 4
  have h4 := ft_convolucion ft_F 4 2
  have h (m : ℕ) :
      6 * ((∑ x ∈ listas m 6, precio x * ∑ D ∈ bloqueD 3 x, ReinasPuente.Fondo.coef D) / m.factorial) =
      6 * bloque bruto m 6 -
      2 * ((∑ x ∈ listas m 6, precio x * ∑ S ∈ (univ : Finset (Fin m)).powerset,
        if ft_p x S = 2 then bruto S.card (sublista S x) * wick (resto x S) else 0) / m.factorial) -
      4 * ((∑ x ∈ listas m 6, precio x * ∑ S ∈ (univ : Finset (Fin m)).powerset,
        if ft_p x S = 4 then ft_F S.card (sublista S x) * wick (resto x S) else 0) / m.factorial) := by
    unfold bloque pesoTotal
    simp only [mul_div_assoc',← sub_div,mul_sum (s := listas m 6),← sum_sub_distrib]
    refine congrArg (· / (m.factorial:ℝ)) (sum_congr rfl fun x hx => ?_)
    have k := ft_local x hx
    have g (S : Finset (Fin m)) : (ft_p x S:ℝ) * ft_G x S =
        2 * (if ft_p x S = 2 then bruto S.card (sublista S x) * wick (resto x S) else 0) +
        4 * (if ft_p x S = 4 then ft_F S.card (sublista S x) * wick (resto x S) else 0) := by
      have r : ft_w x (univ \ S) = wick (resto x S) := rfl
      unfold ft_G ft_F bruto
      rw [r,ft_wSub x S,ft_hSub x S]
      split_ifs with h h' h'
      · omega
      · rw [h]; push_cast; ring
      · rw [h']; push_cast; ring
      · ring
    simp only [g,sum_add_distrib,← mul_sum] at k
    simp only [bruto] at k ⊢
    linear_combination precio x * k
  have s : 6 * ReinasC2Articulo.Fondo.vacio 3 = 6 * suma bruto 6 - 2 * (suma bruto 2 * suma bruto 4) -
      4 * (suma ft_F 4 * suma bruto 2) := by
    rw [porListas 3,← h2,← h4,suma,mul_sum,mul_sum,mul_sum,mul_sum,← sum_sub_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun m _ => h m
  rw [ft_cuatro,vacioDos] at s
  linear_combination s/6

end
end ReinasTercero.FondoTres
#print axioms ReinasTercero.FondoTres.ft_vacio
