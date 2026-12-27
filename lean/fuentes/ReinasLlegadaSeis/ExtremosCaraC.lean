import ReinasLlegadaSeis.ExtremosCaraB

/-!
# Extremos de la cara, parte C: los dos encajes que hacen falta

* `ecQuitaMuertas`: añadir oblicuas de masa uno sin casillas con masa no cambia `potBalance`.
* `ecRenombraTorres`: sin casillas de cuatro líneas con masa, `potBalance` sólo depende de la matriz de torres.
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia ReinasComponentes
open ReinasRefina (ejesF ejesC)
open ReinasRamas.Extremos
open ReinasMascara (cuatro)
open ReinasMetas.Exterior (soporte tablero nombre indice pertenece inyectivo recuperaNombre)
open ReinasCoste (Fam idx)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n n₁ n₂ J : ℕ} {U₁ U₂ : Atomos} {L L₁ L₂ : Finset ℕ} {q₁ q₂ : Finset ℕ → ℝ} {e : ℕ → ℕ}

/-- Las cuatro líneas de una casilla, con sus nombres. -/
theorem ecNombreCuatro (F : Fam) (i j : Fin n) :
    ∃ k ∈ cuatro i j, nombre n k = (F,idx F i.val j.val) := by
  have hi := i.isLt
  have hj := j.isLt
  cases F with
  | R => exact ⟨i.val,by simp [cuatro],by simp [nombre,idx]⟩
  | C =>
    refine ⟨n+j.val,by simp [cuatro],?_⟩
    unfold nombre
    rw [if_neg (by omega),if_pos (by omega)]
    simp [idx]
  | D =>
    refine ⟨2*n+(ReinasEnergia.idD i j).val,by simp [cuatro],?_⟩
    simp only [ReinasEnergia.idD,nombre,idx]
    rw [if_neg (by omega),if_neg (by omega),if_pos (by omega)]
    exact Prod.ext rfl (by dsimp only; omega)
  | A =>
    refine ⟨4*n+(ReinasEnergia.idA i j).val,by simp [cuatro],?_⟩
    simp only [ReinasEnergia.idA,nombre,idx]
    rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
    exact Prod.ext rfl (by dsimp only; omega)

theorem ecVivaLinea (s : ℕ) (F : Fam) (a : ℤ) :
    a ∈ (tablero n s L).lineas F ↔ ∃ k ∈ L, nombre n k = (F,a) := by
  rw [show a ∈ (tablero n s L).lineas F ↔ (F,a) ∈ soporte n L from vivaEnTablero (n:=n) (s:=s) (L:=L) (F,a),
    soporte,mem_image]

theorem ecEje (k : ℕ) : eje (nombre n k).1 ↔ k < 2*n := by
  unfold nombre eje
  split_ifs <;> simp <;> omega

/-! ## Oblicuas sin casillas -/

/-- Añadir oblicuas muertas, con su vacante de masa uno, no cambia el potencial. -/
theorem ecQuitaMuertas (E : EcEncaje n U₁ L₁ q₁ n U₂ L₂ q₂ id)
    (H₁ : FondoAxial U₁ L₁ (ejesF n L₁) (ejesC n L₁) (talla n L₁))
    (H₂ : FondoAxial U₂ L₂ (ejesF n L₂) (ejesC n L₂) (talla n L₂)) (hs : 0 < talla n L₁)
    (hd : (ecMat n U₁ L₁ q₁).det ≠ 0)
    (hx : ∀ i j : Fin n, (if cuatro i j ∈ fibrasFila U₂ L₂ then q₂ (cuatro i j) else 0) =
      if cuatro i j ∈ fibrasFila U₁ L₁ then q₁ (cuatro i j) else 0) :
    potBalance J n U₂ L₂ q₂ = potBalance J n U₁ L₁ q₁ := by
  have hsub : L₁ ⊆ L₂ := fun i hi => E.va i hi
  have hresto {v : ℕ} (hv : v ∈ L₂) (h : v ∉ L₁) : 2*n ≤ v := E.resto v hv (by rwa [image_id])
  have hdd (l k : Linea) : aristasMasas n U₂ L₂ q₂ l k 0 = aristasMasas n U₁ L₁ q₁ l k 0 := by
    by_cases hl : l ∈ soporte n L₂
    swap
    · rw [ecFuera _ (.inl hl),ecFuera _ (.inl fun h => hl (ReinasMetas.Exterior.restringe n hsub h))]
    by_cases hk : k ∈ soporte n L₂
    swap
    · rw [ecFuera _ (.inr hk),ecFuera _ (.inr fun h => hk (ReinasMetas.Exterior.restringe n hsub h))]
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hk
    have h2 := ecArista (n:=n) (U:=U₂) q₂ ⟨v,hv⟩ ⟨w,hw⟩ 0
    refine h2.trans ?_
    by_cases hv' : v ∈ L₁
    · by_cases hw' : w ∈ L₁
      · rw [show aristasMasas n U₁ L₁ q₁ (nombre n v) (nombre n w) 0 = _ from
          ecArista (n:=n) (U:=U₁) q₁ ⟨v,hv'⟩ ⟨w,hw'⟩ 0]
        exact congrArg Complex.ofReal (ecCampoViejo E hd ⟨v,hv'⟩ ⟨w,hw'⟩)
      · rw [ecFuera _ (.inr fun h => hw' ((pertenece n w L₁).mp h)),
          (ecCampoNuevo E hd (v:=⟨w,hw⟩) (by rwa [image_id]) ⟨v,hv⟩).2,Complex.ofReal_zero]
    · rw [ecFuera _ (.inl fun h => hv' ((pertenece n v L₁).mp h)),
        (ecCampoNuevo E hd (v:=⟨v,hv⟩) (by rwa [image_id]) ⟨w,hw⟩).1,Complex.ofReal_zero]
  have ht : tableroMasas n U₂ L₂ q₂ =
      ecConLineas (tableroMasas n U₁ L₁ q₁) (tablero n (talla n L₂) L₂).lineas := by
    unfold tableroMasas cambia ecConLineas tablero
    simp only [hx,hdd,ecTalla E]
  refine ecInvariante E H₁ H₂ hs fun j => ?_
  rw [ht]
  refine ecSumas (fun G hv => ecAmplia (T:=tableroMasas n U₁ L₁ q₁) ?_ ?_ ?_ ?_ hv) j
  · intro F a ha
    obtain ⟨k,hk,h⟩ := (ecVivaLinea (talla n L₁) F a).mp ha
    exact (ecVivaLinea _ F a).mpr ⟨k,hsub hk,h⟩
  · intro F hF
    ext a
    change a ∈ (tablero n (talla n L₂) L₂).lineas F ↔ a ∈ (tablero n (talla n L₁) L₁).lineas F
    rw [ecVivaLinea,ecVivaLinea]
    refine ⟨fun ⟨k,hk,h⟩ => ⟨k,?_,h⟩,fun ⟨k,hk,h⟩ => ⟨k,hsub hk,h⟩⟩
    by_contra hn
    have h1 : k < 2*n := (ecEje k).mp (by rw [h]; exact hF)
    have h2 := hresto hk hn
    omega
  · intro l k _ hl
    have hl' : l ∉ soporte n L₁ := fun h => hl ((vivaEnTablero (n:=n) (s:=talla n L₁) (L:=L₁) l).mpr h)
    change (aristasMasas n U₁ L₁ q₁ l k 0).re = 0 ∧ (aristasMasas n U₁ L₁ q₁ k l 0).re = 0
    rw [ecFuera _ (.inl hl'),ecFuera _ (.inr hl')]
    exact ⟨rfl,rfl⟩
  · intro F i j _ hn
    refine if_neg fun h => hn ?_
    obtain ⟨k,hk,he⟩ := ecNombreCuatro F (i : Fin n) j
    exact (ecVivaLinea (talla n L₁) F _).mpr ⟨k,(mem_filter.mp h).2 hk,he⟩

/-! ## Torres sin casillas -/

/-- Cambio de nombre de las líneas de los ejes. -/
def ecNombra (n₁ n₂ : ℕ) (e : ℕ → ℕ) (F : Fam) (a : ℤ) : ℤ := (nombre n₂ (e (indice n₁ (F,a)).toNat)).2

theorem ecNombraEn (E : EcEncaje n₁ U₁ L₁ q₁ n₂ U₂ L₂ q₂ e) {i : ℕ} (hi : i ∈ L₁) (h : i < 2*n₁) :
    ((nombre n₁ i).1,ecNombra n₁ n₂ e (nombre n₁ i).1 (nombre n₁ i).2) = nombre n₂ (e i) := by
  have h1 : (indice n₁ ((nombre n₁ i).1,(nombre n₁ i).2)).toNat = i := by
    rw [Prod.mk.eta,recuperaNombre]
    exact Int.toNat_ofNat i
  refine Prod.ext ?_ (by simp only [ecNombra,h1])
  have h2 := E.fila i hi
  have h3 := (E.col i hi).mpr h
  change (nombre n₁ i).1 = _
  unfold nombre
  by_cases h4 : i < n₁
  · rw [if_pos h4,if_pos (h2.mpr h4)]
  · rw [if_neg h4,if_pos h,if_neg (mt h2.mp h4),if_pos h3]

/-- Sin casillas de cuatro líneas con masa, el potencial no depende de los nombres de las líneas ni de las
oblicuas. -/
theorem ecRenombraTorres (E : EcEncaje n₁ U₁ L₁ q₁ n₂ U₂ L₂ q₂ e)
    (H₁ : FondoAxial U₁ L₁ (ejesF n₁ L₁) (ejesC n₁ L₁) (talla n₁ L₁))
    (H₂ : FondoAxial U₂ L₂ (ejesF n₂ L₂) (ejesC n₂ L₂) (talla n₂ L₂)) (hs : 0 < talla n₁ L₁)
    (hd : (ecMat n₁ U₁ L₁ q₁).det ≠ 0) (hL : ∀ i ∈ L₁, i < 2*n₁)
    (hx₁ : ∀ i j : Fin n₁, cuatro i j ∈ fibrasFila U₁ L₁ → q₁ (cuatro i j) = 0)
    (hx₂ : ∀ i j : Fin n₂, cuatro i j ∈ fibrasFila U₂ L₂ → q₂ (cuatro i j) = 0) :
    potBalance J n₂ U₂ L₂ q₂ = potBalance J n₁ U₁ L₁ q₁ := by
  let T₁ := tableroMasas n₁ U₁ L₁ q₁
  let T₂ := tableroMasas n₂ U₂ L₂ q₂
  have hv₁ (F : Fam) (a : ℤ) : a ∈ T₁.lineas F ↔ ∃ k ∈ L₁, nombre n₁ k = (F,a) :=
    ecVivaLinea (talla n₁ L₁) F a
  have hv₂ (F : Fam) (a : ℤ) : a ∈ T₂.lineas F ↔ ∃ k ∈ L₂, nombre n₂ k = (F,a) :=
    ecVivaLinea (talla n₂ L₂) F a
  have hf {F : Fam} {a : ℤ} {i : ℕ} (hi : i ∈ L₁) (h : nombre n₁ i = (F,a)) :
      (F,ecNombra n₁ n₂ e F a) = nombre n₂ (e i) := by
    have := ecNombraEn E hi (hL i hi)
    rwa [h] at this
  have hmaps (F) : Set.MapsTo (ecNombra n₁ n₂ e F) (T₁.lineas F : Set ℤ) (T₂.lineas F) := by
    intro a ha
    obtain ⟨i,hi,h⟩ := (hv₁ F a).mp ha
    exact (hv₂ F _).mpr ⟨e i,E.va i hi,(hf hi h).symm⟩
  have hinj (F) : Set.InjOn (ecNombra n₁ n₂ e F) (T₁.lineas F : Set ℤ) := by
    intro a ha b hb hab
    obtain ⟨i,hi,h⟩ := (hv₁ F a).mp ha
    obtain ⟨k,hk,h'⟩ := (hv₁ F b).mp hb
    have he : nombre n₂ (e i) = nombre n₂ (e k) := by rw [← hf hi h,← hf hk h',hab]
    have hik := E.iny (mem_coe.mpr hi) (mem_coe.mpr hk) (inyectivo n₂ he)
    exact congrArg Prod.snd (h.symm.trans (hik ▸ h'))
  have hsur (F) (hF : eje F) : Set.SurjOn (ecNombra n₁ n₂ e F) (T₁.lineas F : Set ℤ) (T₂.lineas F) := by
    intro b hb
    obtain ⟨k,hk,h⟩ := (hv₂ F b).mp hb
    have hk2 : k < 2*n₂ := (ecEje k).mp (by rw [h]; exact hF)
    have him : k ∈ L₁.image e := by
      by_contra hn
      have := E.resto k hk hn
      omega
    obtain ⟨i,hi,rfl⟩ := mem_image.mp him
    have h1 := ecNombraEn E hi (hL i hi)
    have h2 : (nombre n₁ i).1 = F := congrArg Prod.fst (h1.trans h)
    refine ⟨(nombre n₁ i).2,(hv₁ F _).mpr ⟨i,hi,Prod.ext h2 rfl⟩,?_⟩
    rw [h2] at h1
    exact congrArg Prod.snd (h1.trans h)
  let c : Cambio T₁ T₂ := {
    f := ecNombra n₁ n₂ e
    g := fun F => Function.invFunOn (ecNombra n₁ n₂ e F) (T₁.lineas F : Set ℤ)
    va := fun F _ a ha => ⟨hmaps F ha,(hinj F).leftInvOn_invFunOn ha⟩
    vuelve := fun F hF a ha => ⟨(hsur F hF).mapsTo_invFunOn ha,(hsur F hF).rightInvOn_invFunOn ha⟩ }
  have llano₁ : EcLlano T₁ := by
    refine ⟨fun i j => ?_,fun l k hl hk hn => (hn ?_).elim⟩
    · change (if cuatro (i : Fin n₁) j ∈ fibrasFila U₁ L₁ then q₁ (cuatro (i : Fin n₁) j) else 0) = 0
      split
      next h => exact hx₁ i j h
      next => rfl
    · obtain ⟨i,hi,h⟩ := (hv₁ l.1 l.2).mp hl
      obtain ⟨j,hj,h'⟩ := (hv₁ k.1 k.2).mp hk
      constructor
      · have := (ecEje (n:=n₁) i).mpr (hL i hi)
        rwa [h] at this
      · have := (ecEje (n:=n₁) j).mpr (hL j hj)
        rwa [h'] at this
  have hnueva {k : ℕ} (hk : k ∈ L₂) (h : ¬ eje (nombre n₂ k).1) : k ∉ L₁.image e := by
    intro hm
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
    exact h ((ecEje _).mpr ((E.col i hi).mpr (hL i hi)))
  have llano₂ : EcLlano T₂ := by
    refine ⟨fun i j => ?_,fun l k hl hk hn => ?_⟩
    · change (if cuatro (i : Fin n₂) j ∈ fibrasFila U₂ L₂ then q₂ (cuatro (i : Fin n₂) j) else 0) = 0
      split
      next h => exact hx₂ i j h
      next => rfl
    · obtain ⟨v,hv,h⟩ := (hv₂ l.1 l.2).mp hl
      obtain ⟨w,hw,h'⟩ := (hv₂ k.1 k.2).mp hk
      obtain rfl : nombre n₂ v = l := h
      obtain rfl : nombre n₂ w = k := h'
      change (aristasMasas n₂ U₂ L₂ q₂ (nombre n₂ v) (nombre n₂ w) 0).re = 0
      rw [show aristasMasas n₂ U₂ L₂ q₂ (nombre n₂ v) (nombre n₂ w) 0 = _ from
        ecArista (n:=n₂) (U:=U₂) q₂ ⟨v,hv⟩ ⟨w,hw⟩ 0,Complex.ofReal_re]
      rcases not_and_or.mp hn with h|h
      · exact (ecCampoNuevo E hd (v:=⟨v,hv⟩) (hnueva hv h) ⟨w,hw⟩).1
      · exact (ecCampoNuevo E hd (v:=⟨w,hw⟩) (hnueva hw h) ⟨v,hv⟩).2
  refine ecInvariante E H₁ H₂ hs fun j => ?_
  refine (ecSumas (T:=T₁) (T':=T₂) (fun G hv => ecRenombra llano₁ llano₂ ?_ c ?_ hv) j).symm
  · change ((talla n₁ L₁ : ℕ) : ℝ) = (talla n₂ L₂ : ℕ)
    rw [ecTalla E]
  · intro l k _ _ hl hk
    obtain ⟨v,hv,h⟩ := (hv₁ l.1 l.2).mp hl
    obtain ⟨w,hw,h'⟩ := (hv₁ k.1 k.2).mp hk
    have hl2 : mover c l = nombre n₂ (e v) := hf hv h
    have hk2 : mover c k = nombre n₂ (e w) := hf hw h'
    rw [hl2,hk2,show l = nombre n₁ v from h.symm,show k = nombre n₁ w from h'.symm]
    change (aristasMasas n₁ U₁ L₁ q₁ (nombre n₁ v) (nombre n₁ w) 0).re =
      (aristasMasas n₂ U₂ L₂ q₂ (nombre n₂ (e v)) (nombre n₂ (e w)) 0).re
    rw [show aristasMasas n₁ U₁ L₁ q₁ (nombre n₁ v) (nombre n₁ w) 0 = _ from
        ecArista (n:=n₁) (U:=U₁) q₁ ⟨v,hv⟩ ⟨w,hw⟩ 0,
      show aristasMasas n₂ U₂ L₂ q₂ (nombre n₂ (e v)) (nombre n₂ (e w)) 0 = _ from
        ecArista (n:=n₂) (U:=U₂) q₂ (ecLinea E ⟨v,hv⟩) (ecLinea E ⟨w,hw⟩) 0,Complex.ofReal_re,Complex.ofReal_re]
    exact (ecCampoViejo E hd ⟨v,hv⟩ ⟨w,hw⟩).symm

end
end ReinasLlegadaSeis
