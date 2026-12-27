import ReinasLlegadaSeis.PotencialComunB

/-!
# Potencial común · Parte C. Masas complejas, márgenes y respuesta

`pcMasa` son las masas M(1−y)e^…, My e^… y e^… de los átomos. En un cero del margen suman uno en cada línea
(`pcMargen`), y la derivada del margen es el operador de Gram corregido con un múltiplo del modo axial
(`pcDeriva`). Una cota de la inversa de la derivada pasa así a la matriz de Gram (`pcRespuesta`).
-/

namespace ReinasLlegadaSeis
open Finset Metric ReinasInserta ReinasExtraccion ReinasCorrespondencia
open ReinasC2Cierre ReinasFisica
open ReinasMascara (cuatro cardCuatro)
open ReinasTrayecto (memAtomo atomos filasOriginales colOriginal cuatroIgual)
open ReinasEnergia (idD idA)
open ReinasC2Fisica
open ReinasRefina (ejesF ejesC)
open ReinasDoble.Equilibrio (signo gauge jacobiano gramAxial filasC accion sumaL anulaMargen longitud masaSigno
  signoUno entrada)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {M : Fin s → Fin s → ℝ}
  {z : Fin s → ℂ} {x : Mascaras.Estado n s} {C σ : ℝ}

/-- Coeficiente de cada átomo en el margen. -/
def pcCoef (M : Fin s → Fin s → ℝ) (z : Fin s → ℂ) : Mascaras.Tipo n s → ℂ
  | .inl (.inl e) => (M e.1 e.2:ℂ)*(1-z e.1)
  | .inl (.inr e) => (M e.1 e.2:ℂ)*z e.1
  | .inr _ => 1

theorem pcFilaTorre (hR : Function.Injective R) (i : Fin s) (e : Fin s × Fin s) :
    (R i).val ∈ pcAtomo R G (.inl (.inl e)) ↔ i = e.1 := by
  have := (R i).isLt
  simp only [pcAtomo,mem_insert,mem_singleton]
  rw [← hR.eq_iff,Fin.ext_iff]
  omega

theorem pcColTorre (hG : Function.Injective G) (j : Fin s) (e : Fin s × Fin s) :
    n+(G j).val ∈ pcAtomo R G (.inl (.inl e)) ↔ j = e.2 := by
  have := (R e.1).isLt
  simp only [pcAtomo,mem_insert,mem_singleton]
  rw [← hG.eq_iff,Fin.ext_iff]
  omega

/-- Los pesos del margen son sumas por línea. -/
theorem pcPesos (hR : Function.Injective R) (hG : Function.Injective G)
    (hM : ∀ e, e ∉ A → M e.1 e.2 = 0) (b : Mascaras.Tipo n s → ℂ) (l : PcLinea n s) :
    pcCoord (Mascaras.pesos M (Mascaras.tramo R G A) z b) l =
      ∑ t, if pcNombre R G l ∈ pcAtomo R G t then pcCoef M z t * b t else 0 := by
  have hvac (k : ℕ) (hk : k < 2*n) (a : Mascaras.Ob n) : k ∉ pcAtomo R G (.inr a) := by
    have := (pcOblicua a).1
    simp only [pcAtomo,mem_singleton]
    omega
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type]
  rcases l with (i|j)|k
  · have h1 (e) : (R i).val ∈ pcAtomo R G (.inl (.inr e)) ↔ i = e.1 := by
      rw [← hR.eq_iff]; exact filasOriginales _ _ _
    have h2 (a : Mascaras.Ob n) := hvac (R i).val (by omega) a
    simp only [pcNombre,pcFilaTorre hR,h1,h2,if_false,sum_const_zero,add_zero]
    rw [← sum_add_distrib,sum_eq_single i]
    · simp only [if_true,pcCoef]
      change ∑ j, (M i j:ℂ)*((1-z i)*b (.inl (.inl (i,j)))+z i*b (.inl (.inr (i,j)))) = _
      rw [← sum_add_distrib]
      exact sum_congr rfl fun _ _ => by ring
    · intro a _ ha
      simp [ha.symm]
    · exact fun h => (h (mem_univ _)).elim
  · have h1 (e) : n+(G j).val ∈ pcAtomo R G (.inl (.inr e)) ↔ j = e.2 := by
      rw [← hG.eq_iff]; exact colOriginal _ _ _
    have h2 (a : Mascaras.Ob n) := hvac (n+(G j).val) (by omega) a
    simp only [pcNombre,pcColTorre hG,h1,h2,if_false,sum_const_zero,add_zero]
    simp only [sum_ite_eq,mem_univ,if_true,pcCoef]
    change ∑ i, (M i j:ℂ)*((1-z i)*b (.inl (.inl (i,j)))+z i*b (.inl (.inr (i,j)))) = _
    rw [← sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  · have h1 (e : Fin s × Fin s) : Mascaras.nombre k ∉ pcAtomo R G (.inl (.inl e)) := by
      have := (pcOblicua k).1
      have := (R e.1).isLt
      have := (G e.2).isLt
      simp only [pcAtomo,mem_insert,mem_singleton]
      omega
    have h2 (a : Mascaras.Ob n) : Mascaras.nombre k ∈ pcAtomo R G (.inr a) ↔ k = a := by
      simp only [pcAtomo,mem_singleton]
      refine ⟨fun h => Sum.inr.inj (pcNombreInj hR hG (a₁:=.inr k) (a₂:=.inr a) h),fun h => by rw [h]⟩
    have h3 : (∑ a : Mascaras.Ob n, if Mascaras.nombre k ∈ pcAtomo R G (.inr a) then
        pcCoef M z (.inr a : Mascaras.Tipo n s) * b (.inr a) else 0) = b (.inr k) := by
      simp only [h2,sum_ite_eq,mem_univ,if_true,pcCoef,one_mul]
    rw [Fintype.sum_sum_type] at h3
    simp only [pcNombre]
    simp only [h1,if_false,sum_const_zero,zero_add]
    rw [h3]
    change b (.inr k) + ∑ e ∈ Mascaras.tramo R G A k, (M e.1 e.2:ℂ)*(z e.1*b (.inl (.inr e))) = _
    rw [add_comm]
    congr 1
    rw [Mascaras.tramo,sum_filter,← Fintype.sum_prod_type' fun i j =>
      if Mascaras.nombre k ∈ pcAtomo R G (.inl (.inr (i,j))) then
        pcCoef M z (.inl (.inr (i,j)) : Mascaras.Tipo n s) * b (.inl (.inr (i,j))) else 0,
      ← sum_subset (subset_univ A) fun e _ ha => by
        simp only [pcCoef,hM e ha,Complex.ofReal_zero,zero_mul,ite_self]]
    refine sum_congr rfl fun e _ => ?_
    simp only [pcAtomo,pcCoef,mul_assoc]

/-- Masas de los átomos de la cara en el punto (z,x). -/
def pcMasa (M : Fin s → Fin s → ℝ) (R G : Fin s → Fin n) (z : Fin s → ℂ) (x : Mascaras.Estado n s) :
    Finset ℕ → ℂ :=
  Function.extend (pcAtomo R G) (fun t => pcCoef M z t * Mascaras.expLinea R G x t) (fun _ => 0)

theorem pcMasaValor (hR : Function.Injective R) (hG : Function.Injective G) (t : Mascaras.Tipo n s) :
    pcMasa M R G z x (pcAtomo R G t) = pcCoef M z t * Mascaras.expLinea R G x t :=
  (pcAtomoInj hR hG).extend_apply _ _ t

/-- En un cero del margen, las masas suman uno en cada línea. -/
theorem pcMargen (hR : Function.Injective R) (hG : Function.Injective G) (hM : ∀ e, e ∉ A → M e.1 e.2 = 0)
    (hm : Newton.Datos M C σ) (h : Mascaras.margen M R G (Mascaras.tramo R G A) (z,x) = 0) :
    ∀ i ∈ Cara.lineas R G, ∑ a ∈ ramaFila (catalogoCara R G) (Cara.lineas R G) i, pcMasa M R G z x a = 1 := by
  intro i hi
  rw [pcLineas,mem_image] at hi
  obtain ⟨l,_,rfl⟩ := hi
  rw [pcSumaRama hR hG]
  simp only [pcMasaValor hR hG]
  rw [← pcPesos hR hG hM,(Mascaras.balance hm h).2]
  rcases l with (i|j)|k <;> rfl

theorem pcSignoFila (i : Fin s) :
    signo (ejesF n (Cara.lineas R G)) (ejesC n (Cara.lineas R G)) (R i).val = 1 := by
  have h1 := pcEnLinea (R:=R) (G:=G) (.inl (.inl i))
  have h2 : (R i).val ∈ ejesF n (Cara.lineas R G) := enFilas.mpr ⟨h1,(R i).isLt⟩
  have h3 : (R i).val ∉ ejesC n (Cara.lineas R G) := disjoint_left.mp (separacion _ _) h2
  simp [signo,h2,h3]

theorem pcSignoCol (j : Fin s) :
    signo (ejesF n (Cara.lineas R G)) (ejesC n (Cara.lineas R G)) (n+(G j).val) = -1 := by
  have h1 := pcEnLinea (R:=R) (G:=G) (.inl (.inr j))
  have h2 : n+(G j).val ∈ ejesC n (Cara.lineas R G) :=
    enColumnas.mpr ⟨h1,by omega,by have := (G j).isLt; omega⟩
  have h3 : n+(G j).val ∉ ejesF n (Cara.lineas R G) := fun h => disjoint_left.mp (separacion _ _) h h2
  simp [signo,h2,h3]

theorem pcSignoObl (k : Mascaras.Ob n) :
    signo (ejesF n (Cara.lineas R G)) (ejesC n (Cara.lineas R G)) (Mascaras.nombre k) = 0 := by
  have := (pcOblicua k).1
  have h2 : Mascaras.nombre k ∉ ejesC n (Cara.lineas R G) := fun h => by
    have := (enColumnas.mp h).2.2; omega
  have h3 : Mascaras.nombre k ∉ ejesF n (Cara.lineas R G) := fun h => by
    have := (enFilas.mp h).2; omega
  simp [signo,h2,h3]

theorem pcGauge (hR : Function.Injective R) (hG : Function.Injective G) (v : ℕ → ℂ) :
    2 * gauge (Cara.lineas R G) (ejesF n (Cara.lineas R G)) (ejesC n (Cara.lineas R G)) s v =
      Newton.media (fun i => v (R i)) - Newton.media (fun j => v (n+(G j).val)) := by
  rw [ReinasDoble.Equilibrio.gauge,pcSumaLineas hR hG]
  simp only [Fintype.sum_sum_type,pcNombre,pcSignoFila,pcSignoCol,pcSignoObl,one_mul,zero_mul,sum_const_zero,
    add_zero,Newton.media,neg_one_mul,sum_neg_distrib]
  by_cases hs : (s:ℂ) = 0
  · simp [hs]
  · field_simp
    ring

/-- La derivada del margen es el operador de Gram corregido más un múltiplo del modo axial. -/
theorem pcDeriva (hR : Function.Injective R) (hG : Function.Injective G) (hM : ∀ e, e ∉ A → M e.1 e.2 = 0)
    (hm : Newton.Datos M C σ) (v : ℕ → ℂ) (l : PcLinea n s) :
    let L := Cara.lineas R G
    pcCoord (fderiv ℂ (fun w => Mascaras.margen M R G (Mascaras.tramo R G A) (z,w)) x (pcEstado R G v)) l =
      jacobiano (catalogoCara R G) L (ejesF n L) (ejesC n L) s (fun a _ => pcMasa M R G z x a) 0 v
        (pcNombre R G l) +
      signo (ejesF n L) (ejesC n L) (pcNombre R G l) * gauge L (ejesF n L) (ejesC n L) s v := by
  intro L
  have hadd (a b : Mascaras.Estado n s) : pcCoord (a+b) l = pcCoord a l + pcCoord b l := by
    rcases l with (i|j)|k <;> rfl
  rw [Mascaras.jacobiano]
  change pcCoord (Mascaras.ajuste M (pcEstado R G v) +
    Mascaras.pesos M (Mascaras.tramo R G A) z (Mascaras.deriva R G x (pcEstado R G v))) l = _
  rw [hadd,pcPesos hR hG hM,jacobiano,pcSumaRama hR hG,Mascaras.calibre hm]
  have h1 : (∑ t, if pcNombre R G l ∈ pcAtomo R G t then
      pcCoef M z t * Mascaras.deriva R G x (pcEstado R G v) t else 0) =
      ∑ t, if pcNombre R G l ∈ pcAtomo R G t then pcMasa M R G z x (pcAtomo R G t) *
        ReinasDoble.Equilibrio.lee v (pcAtomo R G t) else 0 := by
    refine sum_congr rfl fun t _ => ?_
    rw [pcMasaValor hR hG,pcLeeEstado,mul_assoc]
    rfl
  rw [h1]
  have hg := pcGauge hR hG v
  have h2 : pcCoord ((((fun _ => Newton.media (pcEstado R G v).1.1 - Newton.media (pcEstado R G v).1.2),
      (fun _ => Newton.media (pcEstado R G v).1.2 - Newton.media (pcEstado R G v).1.1)),0) :
      Mascaras.Estado n s) l = signo (ejesF n L) (ejesC n L) (pcNombre R G l) *
        (2 * gauge L (ejesF n L) (ejesC n L) s v) := by
    rw [hg]
    rcases l with (i|j)|k
    · rw [pcNombre,pcSignoFila,one_mul]
      rfl
    · rw [pcNombre,pcSignoCol,neg_one_mul,neg_sub]
      rfl
    · rw [pcNombre,pcSignoObl,zero_mul]
      rfl
  rw [h2]
  ring

/-- Respuesta del operador de Gram en norma del máximo. -/
theorem pcRespuesta (hR : Function.Injective R) (hG : Function.Injective G) (hM : ∀ e, e ∉ A → M e.1 e.2 = 0)
    (hm : Newton.Datos M C σ) {H : ℝ}
    (hi : ∀ v, ‖v‖ ≤ H*‖fderiv ℂ (fun w => Mascaras.margen M R G (Mascaras.tramo R G A) (z,w)) x v‖)
    (hH : 0 ≤ H) :
    let L := Cara.lineas R G
    let W := gramAxial (catalogoCara R G) L (ejesF n L) (ejesC n L) s (fun a _ => pcMasa M R G z x a) 0
    W.det ≠ 0 ∧ filasC W⁻¹ (H*2) := by
  intro L W
  have H0 := fondoCara hR hG
  have hs : (0:ℝ) < s := by exact_mod_cast hm.pos
  apply pcInversa
  intro v β hβ hv
  let v' : ℕ → ℂ := fun i => if h : i ∈ L then v ⟨i,h⟩ else 0
  have hv' (i : L) : v' i = v i := dif_pos i.2
  let J := jacobiano (catalogoCara R G) L (ejesF n L) (ejesC n L) s (fun a _ => pcMasa M R G z x a) 0 v'
  have hJ (i : ℕ) (h : i ∈ L) : ‖J i‖ ≤ β := by
    have he : J i = W.mulVec v ⟨i,h⟩ := by
      simp only [J]
      rw [ReinasDoble.Equilibrio.accion,sumaL]
      exact sum_congr rfl fun k _ => by rw [hv' k]; rfl
    rw [he]
    exact hv _
  have hg : ‖gauge L (ejesF n L) (ejesC n L) s v'‖ ≤ β := by
    have h1 : ∑ i ∈ L, signo (ejesF n L) (ejesC n L) i * J i =
        2*(s:ℂ)*gauge L (ejesF n L) (ejesC n L) s v' := by
      simp only [J,jacobiano,mul_add,sum_add_distrib]
      rw [anulaMargen H0,zero_add]
      simp only [← mul_assoc,← sum_mul]
      rw [longitud H0]
    have h2 : ‖∑ i ∈ L, signo (ejesF n L) (ejesC n L) i * J i‖ ≤ 2*(s:ℝ)*β := by
      refine (norm_sum_le _ _).trans ?_
      rw [← masaSigno H0,sum_mul]
      refine sum_le_sum fun i hi => ?_
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hJ i hi) (norm_nonneg _)
    rw [h1,norm_mul,norm_mul,Complex.norm_natCast,Complex.norm_ofNat] at h2
    exact le_of_mul_le_mul_left h2 (by positivity)
  have hx : ‖fderiv ℂ (fun w => Mascaras.margen M R G (Mascaras.tramo R G A) (z,w)) x (pcEstado R G v')‖ ≤
      2*β := by
    have hc (l : PcLinea n s) :
        ‖pcCoord (fderiv ℂ (fun w => Mascaras.margen M R G (Mascaras.tramo R G A) (z,w)) x
        (pcEstado R G v')) l‖ ≤ 2*β := by
      rw [pcDeriva hR hG hM hm]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul,two_mul]
      refine add_le_add (hJ _ (pcEnLinea l)) ?_
      exact (mul_le_of_le_one_left (norm_nonneg _) (signoUno _ _ _)).trans hg
    have h2 : 0 ≤ 2*β := by positivity
    rw [Prod.norm_def,max_le_iff]
    exact ⟨(Newton.caja _ h2).mpr ⟨fun i => hc (.inl (.inl i)),fun j => hc (.inl (.inr j))⟩,
      (pi_norm_le_iff_of_nonneg h2).mpr fun k => hc (.inr k)⟩
  have hn : ‖pcEstado R G v'‖ ≤ H*2*β := by
    refine (hi _).trans ((mul_le_mul_of_nonneg_left hx hH).trans_eq (by ring))
  rintro ⟨i,hiL⟩
  have hi' := hiL
  rw [show L = univ.image (pcNombre R G) from pcLineas,mem_image] at hi'
  obtain ⟨l,_,rfl⟩ := hi'
  rw [← hv']
  change ‖v' (pcNombre R G l)‖ ≤ _
  rw [← pcCoordEstado (R:=R) (G:=G) v' l]
  refine le_trans ?_ hn
  rw [Prod.norm_def]
  rcases l with (i|j)|k
  · exact ((Newton.coords _).1 i).trans (le_max_left _ _)
  · exact ((Newton.coords _).2 j).trans (le_max_left _ _)
  · exact (norm_le_pi_norm (pcEstado R G v').2 k).trans (le_max_right _ _)

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.pcMargen
#print axioms ReinasLlegadaSeis.pcRespuesta
