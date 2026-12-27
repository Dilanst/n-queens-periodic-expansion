import ReinasLlegadaSeis.ExtremosCaraB

/-!
# Extremos de la cara, parte D: el potencial físico de una máscara con equilibrio

`ecFisico`: en una máscara cuyas masas unidad se equilibran y cuyo determinante no se anula,
`potencialMascara` es `potPesos`. Es la identidad de `fisicoEsPotencial` sin `Listo` ni tubo: las masas de
Poisson son las equilibradas por unicidad, y el tablero residual es el de esas masas.
-/

namespace ReinasLlegadaSeis
open Finset ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia ReinasComponentes
open ReinasRefina (ejesF ejesC)
open ReinasRamas.Extremos
open ReinasMascara (cuatro)
open ReinasMetas.Exterior (soporte tablero nombre)
open ReinasDiscos (extiendeCero proyeccion)
open ReinasFibras.Tubo (nombres)
open ReinasConjunto
open ReinasFila.Fisico
open ReinasTrayecto (atomos enumera inc Ind memAtomo enum_mem enum_iny enum_im enum_ex original polar)
open ReinasFirmada (fisica extremoEnumerado)
open ReinasDoble.Equilibrio (gramAxial)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n J : ℕ} {L : Finset ℕ} {q : Finset ℕ → ℝ} {u : ℕ → ℝ}

/-- Peso uno en los átomos físicos y cero en las torres ficticias. -/
def ecPesoFisico (n : ℕ) (L : Finset ℕ) (a : Finset ℕ) : ℝ := if a ∈ atomos n L then 1 else 0

theorem ecAdmite : atomos n L ⊆ fibrasFila (catalogo n L) L :=
  fun _ ha => mem_filter.mpr ⟨mem_union_left _ ha,(memAtomo.mp ha).1⟩

variable (h : Masas (catalogo n L) (ecPesoFisico n L) L q)
  (hu : ∀ a ∈ fibrasFila (catalogo n L) L, q a = ecPesoFisico n L a * Real.exp (∑ i ∈ a, u i))
include h

theorem ecCeroFisico {a : Finset ℕ} (ha : a ∉ atomos n L) : q a = 0 := by
  obtain ⟨u,hu⟩ := h.dual
  by_cases hf : a ∈ fibrasFila (catalogo n L) L
  · rw [hu a hf,ecPesoFisico,if_neg ha,zero_mul]
  · exact h.fuera a hf

theorem ecMargenFisico {i : ℕ} (hi : i ∈ L) : ∑ a ∈ atomos n L with i ∈ a, q a = 1 := by
  refine Eq.trans (sum_subset (filter_subset_filter (fun a => i ∈ a) ecAdmite) ?_) (h.eq i hi)
  intro a ha hn
  exact ecCeroFisico h fun he => hn (mem_filter.mpr ⟨he,(mem_filter.mp ha).2⟩)

include hu

omit h in
theorem ecLecturaFisica (k : Ind n L) : q (enumera (atomos n L) k) =
    Real.exp (ReinasMascara.lectura (inc n L) (fun j => u (enumera L j)) k) := by
  have ha : enumera (atomos n L) k ∈ atomos n L := enum_mem _ _
  have hr : ReinasMascara.lectura (inc n L) (fun j => u (enumera L j)) k =
      ∑ i ∈ enumera (atomos n L) k, u i := by
    rw [← original n L k,sum_image (enum_iny L).injOn]
    rfl
  rw [hr,hu _ (ecAdmite ha),ecPesoFisico,if_pos ha,one_mul]

theorem ecEquilibrioFisico (j : Fin L.card) : ReinasMascara.margen (inc n L) univ
    (fun k => Real.exp (ReinasMascara.lectura (inc n L) (fun j => u (enumera L j)) k)) j = 1 := by
  have hi := ecMargenFisico h (enum_mem L j)
  rw [← ReinasTrayecto.enum_filtro (atomos n L) (fun e => enumera L j ∈ e),sum_image (enum_iny _).injOn] at hi
  simpa only [ReinasMascara.margen,ReinasTrayecto.reduce_mem,ecLecturaFisica hu] using hi

/-- Las masas de Poisson son las equilibradas. -/
theorem ecPoisson : masaPoisson n L = q := by
  have hp : EsPunto n L 0 (fun k => q (enumera (atomos n L) k)) := by
    refine ⟨fun k => ?_,fun j _ => ?_,fun k _ => by simp,fun j => u (enumera L j),fun k => ?_⟩
    · rw [ecLecturaFisica hu]
      exact Real.exp_pos _
    · simp only [ecLecturaFisica hu]
      exact ecEquilibrioFisico h hu j
    · simp only [zero_mul,sub_zero,one_pow,mul_one,ite_self]
      exact ecLecturaFisica hu k
  have he := puntoUnico (puntoElegido ⟨_,hp⟩) hp
  funext a
  by_cases ha : a ∈ atomos n L
  · obtain ⟨k,rfl⟩ := enum_ex ha
    rw [masaPoisson,fp_pesoEnumera,he]
  · rw [ecCeroFisico h ha,masaPoisson,pesoAtomos,dif_neg ha]

/-- La acción de la máscara desde sus potenciales de línea. -/
theorem ecAccionFisica : ReinasTrayecto.valor n L =
    ∑ a ∈ fibrasFila (catalogo n L) L, q a - (L.card:ℝ) - ∑ i ∈ L, u i := by
  let v := fun j : Fin L.card => u (enumera L j)
  have hA : ReinasMascara.esAccion (inc n L) univ univ (ReinasMascara.canon (inc n L) univ univ v) :=
    ⟨v,fun j _ => ecEquilibrioFisico h hu j,rfl⟩
  have hv : ReinasTrayecto.valor n L = ReinasMascara.canon (inc n L) univ univ v :=
    ReinasMascara.unicaAccion (fun _ _ => subset_univ _) (ReinasMascara.realiza hA) hA
  have hs : ∑ j, v j = ∑ i ∈ L, u i := by
    calc
      _ = ∑ i ∈ univ.image (enumera L), u i := (sum_image (f:=u) (enum_iny L).injOn).symm
      _ = _ := by rw [enum_im]
  have hq : ∑ k, Real.exp (ReinasMascara.lectura (inc n L) v k) = ∑ a ∈ fibrasFila (catalogo n L) L, q a := by
    calc
      _ = ∑ k, q (enumera (atomos n L) k) := sum_congr rfl fun k _ => (ecLecturaFisica hu k).symm
      _ = ∑ a ∈ univ.image (enumera (atomos n L)), q a := (sum_image (f:=q) (enum_iny _).injOn).symm
      _ = ∑ a ∈ atomos n L, q a := by rw [enum_im]
      _ = _ := sum_subset ecAdmite fun a _ hn => ecCeroFisico h hn
  rw [hv,ReinasMascara.canon,hs,hq,card_univ,Fintype.card_fin]

variable (H : FondoAxial (catalogo n L) L (ejesF n L) (ejesC n L) (talla n L))
include H

theorem ecGramFisico : (gramMasas n (catalogo n L) L q).submatrix (indices n L) (indices n L) =
    Complex.ofRealHom.mapMatrix (matrizW n L (masaPoisson n L)) := by
  have he : (fisica n (talla n L) L 1).submatrix L.equivFin.symm L.equivFin.symm =
      Complex.ofRealHom.mapMatrix (ReinasTasas.wPaso n L) :=
    Matrix.ext (extremoEnumerado (ReinasFibras.Tubo.longitudFisica H))
  have hvia (a : Finset ℕ) : ReinasRefina.via n (talla n L) L a 1 = (q a : ℂ) := by
    by_cases ha : a ∈ atomos n L
    · simp [ReinasRefina.via,ReinasCorrespondencia.recorrido,ha,ecPoisson h hu]
    · simp [ReinasRefina.via,ReinasCorrespondencia.recorrido,ha,ecCeroFisico h ha]
  have hg : gramAxial (catalogo n L) L (ejesF n L) (ejesC n L) (talla n L) (fun a _ => (q a : ℂ)) 0 =
      fisica n (talla n L) L 1 := by
    apply Matrix.ext
    intro i k
    simp only [fisica,gramAxial,ReinasDoble.Equilibrio.entrada,hvia]
  have hw' : matrizW n L (masaPoisson n L) = ReinasTasas.wPaso n L := by
    simp only [matrizW,masaPoisson,fp_pesoEnumera,ReinasTasas.wPaso]
  rw [hw',← he,← hg,← ReinasFibras.Tubo.renombra n H]
  rfl

theorem ecDetFisico : (ecMat n (catalogo n L) L q).det = detPoisson n L := by
  have h1 := congrArg Matrix.det (ecGramFisico h hu H)
  rw [Matrix.det_submatrix_equiv_self,ecDet,← RingHom.map_det] at h1
  have h2 : matrizW n L (masaPoisson n L) = ReinasTasas.wPaso n L := by
    simp only [matrizW,masaPoisson,fp_pesoEnumera,ReinasTasas.wPaso]
  rw [h2] at h1
  exact Complex.ofReal_injective h1

theorem ecCampoFisico (i k : Linea) :
    aristasMasas n (catalogo n L) L q i k 0 = (campoMascara n L (masaPoisson n L) i k : ℂ) := by
  have hc : (1 - (gramMasas n (catalogo n L) L q)⁻¹ + proyeccion (soporte n L) (soporte n (ejesF n L))
      (soporte n (ejesC n L)) (talla n L)).submatrix (indices n L) (indices n L) =
      Complex.ofRealHom.mapMatrix (matrizCampo n L (masaPoisson n L)) := by
    change (1 : Matrix (soporte n L) (soporte n L) ℂ).submatrix (indices n L) (indices n L) -
      ((gramMasas n (catalogo n L) L q)⁻¹).submatrix (indices n L) (indices n L) +
      (proyeccion (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L)) (talla n L)).submatrix
        (indices n L) (indices n L) = _
    rw [Matrix.submatrix_one_equiv,← Matrix.inv_submatrix_equiv,ecGramFisico h hu H,inversaReal,piFinal H,
      matrizCampo,map_add,map_sub,map_one]
  simp only [aristasMasas,campoMascara,extiendeEnum _ (indices n L),Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [apply_ite Complex.ofReal,Complex.ofReal_zero]
  exact if_congr Iff.rfl (Matrix.ext_iff.mpr hc a b) rfl

/-- El tablero de las masas equilibradas es el residual del proceso físico. -/
theorem ecTableroFisico : tableroMasas n (catalogo n L) L q = residual n L := by
  have hf : filasLibres n L = talla n L := by
    have he : L.filter (fun c => c < n) = ejesF n L := by
      ext i
      exact mem_filter.trans enFilas.symm
    rw [filasLibres,he,talla]
  have hx (i j : Fin n) : (if cuatro i j ∈ fibrasFila (catalogo n L) L then q (cuatro i j) else 0) =
      if cuatro i j ⊆ L then masaPoisson n L (cuatro i j) else 0 := by
    rw [ecPoisson h hu]
    refine if_congr ⟨fun h => (mem_filter.mp h).2,fun h => ecAdmite ?_⟩ rfl rfl
    exact (ReinasTrayecto.celda i j).mpr h
  unfold tableroMasas
  rw [cambia,lineasFinal,ReinasRamas.Extremos.residual,residualLazos,hf]
  simp only [hx,ecCampoFisico h hu H,Complex.ofReal_re]
  rfl

/-- El potencial del proceso físico es el de la máscara con pesos unidad. -/
theorem ecFisico (hs : 0 < talla n L) (hd : (ecMat n (catalogo n L) L q).det ≠ 0) :
    potencialMascara Λlazos J n L (talla n L) = potPesos J n (catalogo n L) (ecPesoFisico n L) L := by
  have hw : ∀ a, 0 ≤ ecPesoFisico n L a := fun a => by unfold ecPesoFisico; split <;> norm_num
  have hS : sumaMasas J n (catalogo n L) L q =
      -(3/2)*ReinasTrayecto.casillasDos (inc n L) (puntoEscala n L 0) +
        ∑ i : Fin J, ReinasCoste.B (i.val+1) (residual n L) := by
    unfold sumaMasas
    rw [ecTableroFisico h hu H,dobleReal]
  have hP : potencialMascara Λlazos J n L (talla n L) = ReinasTrayecto.valor n L +
      ReinasTrayecto.baseTorres (talla n L) - Real.log (detPoisson n L / 2) / 2 -
      (3/2) * ReinasTrayecto.casillasDos (inc n L) (puntoEscala n L 0) +
      ∑ i : Fin J, (ReinasCoste.B (i.val+1) (residual n L) -
        ReinasCoste.B (i.val+1) (torresLazos (talla n L))) := rfl
  rw [potDeMasas hw h hu,ecFormula H hs,hS,hP,ecAccionFisica h hu,← ecDetFisico h hu H,
    Real.log_div hd two_ne_zero,Real.log_abs,sum_sub_distrib,ecFondoLazos,dobleTorres,
    ReinasTrayecto.baseTorres,logUnif]
  ring

end
end ReinasLlegadaSeis
