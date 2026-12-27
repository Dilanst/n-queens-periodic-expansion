import ReinasFibras.PotencialTubo

/-! Las contracciones se transportan antes de formar los productos de
composiciones. La familia de diagramas de cada grado depende del coste
y de la marca, no de las líneas del tablero. -/
namespace ReinasRamas.Extremos
open Finset Filter Topology ReinasFirmada ReinasMetas.Exterior ReinasRefina
open ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasDiscos ReinasFibras.Tubo ReinasConjunto ReinasFila.Fisico
open ReinasTrayecto hiding soporte accion valor
open ReinasComponentes ReinasUnica
open ReinasCoste (Tablero Diagrama Puerto Fam)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 1600

variable {n s t j p J s₀ : ℕ} {L R C D : Finset ℕ} {b B K r A : ℝ}
  {w : Finset ℕ → ℂ → ℂ} {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}

variable {T : Tablero} {a : SitiosZ T} {d : AristasZ} {z : ℂ}

def cambia (T : Tablero) (x : Fin T.n → Fin T.n → ℝ) (f : Linea → Linea → ℝ) : Tablero :=
  {T with x := x, d := f}

theorem parReal (x : Fin T.n → Fin T.n → ℝ) (f : Linea → Linea → ℝ)
    (hd : ∀ i k, d i k z = (f i k : ℂ))
    (G : Diagrama) (pos : Fin G.q → Fin T.n × Fin T.n)
    (lam : Fin G.m → ℤ) (mu : ℤ) (v : Puerto) :
    parZ G pos lam mu d v z = (G.entrada (cambia T x f) pos lam mu v : ℂ) := by
  unfold parZ ReinasCoste.Diagrama.entrada
  cases G.tipo v <;> cases v.esNudo <;> cases (G.par v).esNudo <;>
    simp only [cambia,hd,Complex.ofReal_neg,Complex.ofReal_zero,neg_one_mul] <;> rfl

theorem contraccionReal (x : Fin T.n → Fin T.n → ℝ) (f : Linea → Linea → ℝ)
    (ha : ∀ F i k, a F i k z = (x i k : ℂ))
    (hd : ∀ i k, d i k z = (f i k : ℂ)) (G : Diagrama) :
    contraccionZ G a d z = (ReinasCoste.valor (cambia T x f) G : ℂ) := by
  let E := cambia T x f
  unfold contraccionZ ReinasCoste.valor
  rw [Complex.ofReal_mul,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun pos _ => ?_
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun lam _ => ?_
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun mu _ => ?_
  rw [terminoZ]
  have hp : (∏ v : G.primeros, parZ G pos lam mu d v z) =
      ((∏ v ∈ G.primeros, G.entrada E pos lam mu v : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod,← prod_attach G.primeros
      (fun v => (G.entrada E pos lam mu v : ℂ)),← univ_eq_attach]
    exact prod_congr rfl fun v _ => parReal x f hd G pos lam mu v
  rw [hp]
  change _ = (((∏ i, x (pos i).1 (pos i).2) * (∏ k : Fin G.m, ReinasCoste.pesoNudo (G.puertos k))
    * G.pesoMarca T * (∏ v ∈ G.primeros, G.entrada E pos lam mu v) : ℝ) : ℂ)
  simp only [ha,Complex.ofReal_mul,Complex.ofReal_prod]
  ring

theorem cadenasReales {v : ℕ → ℂ → ℂ} {f : ℕ → ℝ}
    (hv : ∀ k, v k z = (f k:ℂ)) (l : List ℕ) :
    cadenas v l z = ((l.map f).prod:ℂ) := by
  induction l with
  | nil => simp [cadenas]
  | cons i l ih => simp only [cadenas,hv,ih,List.map_cons,List.prod_cons,Complex.ofReal_mul]

theorem componeReal {v : ℕ → ℂ → ℂ} {f : ℕ → ℝ}
    (hv : ∀ k, v k z = (f k:ℂ)) (P : List (List ℕ)) :
    (P.map fun l => cadenas v l z).sum = (((P.map fun l => (l.map f).prod).sum : ℝ) : ℂ) := by
  induction P with
  | nil => simp
  | cons l P ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,cadenasReales hv,Complex.ofReal_add]

theorem convierte (E : Tablero)
    (h : ∀ G : Diagrama, G.Valido → contraccionZ G a d z = (ReinasCoste.valor E G : ℂ))
    (k : ℕ) : filaCampo (UZ a d) (VZ a d) k z = (ReinasCoste.B k E : ℂ) := by
  have hu (m : ℕ) : UZ a d m z = (ReinasCoste.U m E : ℂ) := by
    have hT := (ReinasCoste.sumasFinitas m T).1.choose_spec
    have hE := (ReinasCoste.sumasFinitas m E).1.choose_spec
    unfold UZ conjuntoZ
    rw [hE.2,Complex.ofReal_sum]
    exact sum_congr (Finset.ext fun G => (hT.1 G).trans (hE.1 G).symm)
      fun G hG => h G ((hE.1 G).mp hG).1
  have hv (m : ℕ) : VZ a d m z = (ReinasCoste.V m E : ℂ) := by
    have hT := (ReinasCoste.sumasFinitas m T).2.choose_spec
    have hE := (ReinasCoste.sumasFinitas m E).2.choose_spec
    unfold VZ conjuntoZ
    rw [hE.2,Complex.ofReal_sum]
    exact sum_congr (Finset.ext fun G => (hT.1 G).trans (hE.1 G).symm)
      fun G hG => h G ((hE.1 G).mp hG).1
  unfold filaCampo ReinasCoste.B
  rw [hu,Complex.ofReal_add,Complex.ofReal_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [componeReal (v:=VZ a d) (f:=fun i => ReinasCoste.V i E) hv
    (ReinasCoste.composiciones i k),Complex.ofReal_mul,Complex.ofReal_div,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_natCast]

theorem desdeContracciones (E : Tablero)
    (h : ∀ G : Diagrama, G.Valido → contraccionZ G a d z = (ReinasCoste.valor E G : ℂ))
    (J : ℕ) : lazosZ a d J z =
      ((ReinasCoste.B 0 E + ∑ i : Fin J, ReinasCoste.B (i.val+1) E : ℝ) : ℂ) := by
  unfold lazosZ campoOrden
  simp only [convierte E h]
  rw [← Complex.ofReal_sum,sum_range_succ',Fin.sum_univ_eq_sum_range (fun i => ReinasCoste.B (i+1) E),add_comm]

theorem sinCoste (T : Tablero) :
    ReinasCoste.B 0 T = -(3/2) * ∑ i, ∑ j, (T.x i j)^2 := by
  simpa only [one_mul] using ReinasCoste.b0PredictorFinal T 1 T.x (fun _ _ => (one_mul _).symm)

def residual (n : ℕ) (L : Finset ℕ) := residualLazos n L (masaPoisson n L)

theorem dobleReal (n : ℕ) (L : Finset ℕ) :
    ReinasCoste.B 0 (residual n L) =
      -(3/2)*ReinasTrayecto.casillasDos (inc n L) (puntoEscala n L 0) := by
  rw [sinCoste,← fo_sumaCasillas]
  rfl

theorem dobleTorres (s : ℕ) : ReinasCoste.B 0 (torresLazos s) = 0 := by
  simp [sinCoste,torresLazos]

def sumaReal (J n s : ℕ) (L : Finset ℕ) :=
  -(3/2)*ReinasTrayecto.casillasDos (inc n L) (puntoEscala n L 0) +
    ∑ i : Fin J, (ReinasCoste.B (i.val+1) (residual n L) - ReinasCoste.B (i.val+1) (torresLazos s))

theorem centraContracciones {Y : DatosRama n s J p b B K r D L R C w}
    (h₁ : ∀ G : Diagrama, G.Valido → contraccionZ G (sitios Y) (aristas Y) 1 =
      (ReinasCoste.valor (residual n L) G : ℂ))
    (h₀ : ∀ G : Diagrama, G.Valido → contraccionZ G (sitios Y) (aristas Y) 0 =
      (ReinasCoste.valor (torresLazos s) G : ℂ)) :
    lazos Y 1 = (sumaReal J n s L : ℂ) := by
  rw [lazos,desdeContracciones _ h₁,desdeContracciones _ h₀,dobleReal,dobleTorres,sumaReal,
    sum_sub_distrib,zero_add,← Complex.ofReal_sub,add_sub_assoc]

open ReinasMascara (cuatro cardCuatro)
open ReinasDoble.Equilibrio (signo gramAxial)

def indices (n : ℕ) (L : Finset ℕ) : Fin L.card ≃ (soporte n L) :=
  L.equivFin.symm.trans (nombres n L)

theorem signoIndice {U : Atomos} (H : FondoAxial U L (ejesF n L) (ejesC n L) s)
    (i : Fin L.card) :
    signoEjes (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L))
      (indices n L i) = (polar n L i : ℂ) := by
  rw [← signoEnumerado]
  change (if nombre n (enumera L i) ∈ soporte n (ejesF n L) then (1:ℂ)
    else if nombre n (enumera L i) ∈ soporte n (ejesC n L) then -1 else 0) = _
  by_cases hr : enumera L i ∈ ejesF n L
  · simp [pertenece,signo,hr,show enumera L i ∉ ejesC n L from disjoint_left.mp H.separa hr]
  · by_cases hc : enumera L i ∈ ejesC n L <;> simp [pertenece,signo,hr,hc]

theorem piFinal {U : Atomos} (H : FondoAxial U L (ejesF n L) (ejesC n L) s) :
    (proyeccion (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L)) s).submatrix
      (indices n L) (indices n L) = Complex.ofRealHom.mapMatrix (matrizPi n L) := by
  apply Matrix.ext
  intro i k
  change _ = (matrizPi n L i k : ℂ)
  simp only [Matrix.submatrix_apply,proyeccion,proyUno,signoIndice H,matrizPi,
    Matrix.of_apply,longitudFisica H,Complex.ofReal_mul,Complex.ofReal_div,
    Complex.ofReal_natCast,Complex.ofReal_ofNat,mul_div_assoc]

theorem wFinal (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (hr : R = ejesF n L) (hc : C = ejesC n L) :
    (soporteGram n (catalogo n D) L R C s Y.x 1).submatrix (indices n L) (indices n L) =
      Complex.ofRealHom.mapMatrix (matrizW n L (masaPoisson n L)) := by
  subst R
  subst C
  have he : (fisica n s L 1).submatrix L.equivFin.symm L.equivFin.symm =
      Complex.ofRealHom.mapMatrix (ReinasTasas.wPaso n L) :=
    Matrix.ext (extremoEnumerado (longitudFisica Y.H))
  have hs : atomos n L ⊆ fibrasFila (catalogo n D) L := by
    intro a ha
    exact mem_filter.mpr ⟨mem_union_left _ (conservaSub hL ha),(memAtomo.mp ha).1⟩
  have hg : gramAxial (catalogo n D) L (ejesF n L) (ejesC n L) s Y.x 1 = fisica n s L 1 := by
    apply Matrix.ext
    intro i k
    let I := (atomos n L).filter (fun a => i.val ∈ a)
    let f := fun a : Finset ℕ => if k.val ∈ a then (masaPoisson n L a : ℂ) else 0
    have hu (U : Atomos) (x : Finset ℕ → ℂ → ℂ) (ha : atomos n L ⊆ fibrasFila U L)
        (hx : ∀ a ∈ fibrasFila U L, x a 1 =
          if a ∈ atomos n L then (masaPoisson n L a : ℂ) else 0) :
        (∑ a ∈ ramaFila U L i, if k.val ∈ a then x a 1 else 0) = ∑ a ∈ I, f a := by
      symm
      refine Eq.trans (sum_congr rfl fun a ha' => ?_)
        (sum_subset (show I ⊆ ramaFila U L i from filter_subset_filter _ ha) ?_)
      · have hm := (mem_filter.mp ha').1
        unfold f
        rw [hx a (ha hm),if_pos hm]
      · intro a hh hn
        have hd : a ∉ atomos n L := fun hu' => hn (mem_filter.mpr ⟨hu',(mem_filter.mp hh).2⟩)
        simp only [hx a (mem_filter.mp hh).1,if_neg hd,ite_self]
    simp only [fisica,gramAxial,ReinasDoble.Equilibrio.entrada,
      hu _ _ hs (extremoPesos h hw hL),
      hu _ (via n s L) (soportePadre n L) (fun a _ => by simp [via,ReinasCorrespondencia.recorrido])]

  have hw' : matrizW n L (masaPoisson n L) = ReinasTasas.wPaso n L := by
    simp only [matrizW,masaPoisson,fp_pesoEnumera,ReinasTasas.wPaso]
  rw [hw',← he,← hg,← renombra n Y.H] <;> rfl

theorem campoFinal (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (hr : R = ejesF n L) (hc : C = ejesC n L) :
    (1 - (soporteGram n (catalogo n D) L R C s Y.x 1)⁻¹ +
      proyeccion (soporte n L) (soporte n R) (soporte n C) s).submatrix
      (indices n L) (indices n L) =
    Complex.ofRealHom.mapMatrix (matrizCampo n L (masaPoisson n L)) := by
  have hW := wFinal h hw hL hr hc
  have hP : IsUnit (matrizW n L (masaPoisson n L)).det := by
    apply isUnit_iff_ne_zero.mpr
    intro hz
    obtain ⟨c,hh⟩ := logDeRama h hw
    have he := hh.exp 1 (show (1:ℂ) ∈ tubo r from ⟨1,⟨zero_le_one,le_rfl⟩,by
      rw [Complex.ofReal_one]
      exact Metric.mem_closedBall_self (mul_nonneg (by norm_num) Y.e.positiva.le)⟩)
    have hf := congrArg Matrix.det hW
    rw [Matrix.det_submatrix_equiv_self,← RingHom.map_det,hz,map_zero] at hf
    rw [detRama,hf,zero_div] at he
    exact Complex.exp_ne_zero _ he
  subst R
  subst C
  have hI : (Complex.ofRealHom.mapMatrix (matrizW n L (masaPoisson n L)))⁻¹ =
      Complex.ofRealHom.mapMatrix ((matrizW n L (masaPoisson n L))⁻¹) := by
    apply Matrix.inv_eq_left_inv
    rw [← map_mul,Matrix.nonsing_inv_mul _ hP,map_one]
  change (1 : Matrix (soporte n L) (soporte n L) ℂ).submatrix (indices n L) (indices n L) -
    ((soporteGram n (catalogo n D) L (ejesF n L) (ejesC n L) s Y.x 1)⁻¹).submatrix
      (indices n L) (indices n L) +
    (proyeccion (soporte n L) (soporte n (ejesF n L)) (soporte n (ejesC n L)) s).submatrix
      (indices n L) (indices n L) = _
  rw [Matrix.submatrix_one_equiv,← Matrix.inv_submatrix_equiv,hW,hI,piFinal Y.H,
    matrizCampo,map_add,map_sub,map_one]

theorem extiendeEnum {ι : Type} [Fintype ι] (S : Finset Linea)
    (e : ι ≃ S) (W : Matrix S S ℂ) (i k : Linea) :
    extiendeCero S W i k =
      ∑ a : ι, ∑ b : ι, if (e a).val = i ∧ (e b).val = k then W (e a) (e b) else 0 := by
  by_cases hi : i ∈ S
  · by_cases hk : k ∈ S
    · let a := e.symm ⟨i,hi⟩
      let b := e.symm ⟨k,hk⟩
      rw [sum_eq_single a]
      · rw [sum_eq_single b]
        · simp [a,b,extiendeCero,hi,hk]
        · intro u _ hu
          have hn : (e u).val ≠ k := by
            intro he
            exact hu (e.injective (by rw [show e b = ⟨k,hk⟩ from e.apply_symm_apply _]; exact Subtype.ext he))
          simp only [hn,and_false,if_false]
        · simp
      · intro u _ hu
        have hn : (e u).val ≠ i := by
          intro he
          exact hu (e.injective (by rw [show e a = ⟨i,hi⟩ from e.apply_symm_apply _]; exact Subtype.ext he))
        simp [hn]
      · simp
    · have hb (u : ι) : (e u).val ≠ k := fun h => hk (h ▸ (e u).property)
      simp [extiendeCero,hi,hk,hb]
  · have ha (u : ι) : (e u).val ≠ i := fun h => hi (h ▸ (e u).property)
    simp [extiendeCero,hi,ha]

theorem aristasFinal (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (hr : R = ejesF n L) (hc : C = ejesC n L) (i k : Linea) :
    aristas Y i k 1 = (campoMascara n L (masaPoisson n L) i k : ℂ) := by
  simp only [aristas,campoMascara,extiendeEnum _ (indices n L),Complex.ofReal_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [apply_ite Complex.ofReal,Complex.ofReal_zero]
  have he := Matrix.ext_iff.mpr (campoFinal h hw hL hr hc) a b
  exact if_congr Iff.rfl he rfl

theorem lineasFinal (n s : ℕ) (L : Finset ℕ) : (tablero n s L).lineas = lineasDe n L := by
  funext F
  ext k
  change k ∈ ((L.image (nombre n)).filter (fun i => i.1 = F)).image Prod.snd ↔
    k ∈ (L.filter (fun c => (nombre n c).1 = F)).image (fun c => (nombre n c).2)
  constructor
  · rintro h
    obtain ⟨a,ha,rfl⟩ := mem_image.mp h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp (mem_filter.mp ha).1
    exact mem_image.mpr ⟨b,mem_filter.mpr ⟨hb,(mem_filter.mp ha).2⟩,rfl⟩
  · rintro h
    obtain ⟨b,hb,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨nombre n b,mem_filter.mpr
      ⟨mem_image_of_mem _ (mem_filter.mp hb).1,(mem_filter.mp hb).2⟩,rfl⟩

theorem vacia (R C : Finset ℕ) (s : ℕ) (i k : Fin n) : precioOrigen R C s (cuatro i k) = 0 := by
  by_contra hn
  have he := cardCuatro i k
  rcases precioNoCero hn with ⟨a,_,b,_,h⟩ | ⟨a,_,_,h⟩
  · have hu := card_insert_le a ({b} : Finset ℕ)
    rw [card_singleton] at hu
    rw [h] at he
    omega
  · rw [h,card_singleton] at he
    omega

theorem sitiosFinal (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (F : Finset Fam) (i k : Fin n) :
    sitios Y F i k 1 = ((if cuatro i k ⊆ L then masaPoisson n L (cuatro i k) else 0 : ℝ) : ℂ) := by
  unfold sitios
  rw [Fintype.sum_unique]
  by_cases h' : cuatro i k ⊆ L
  · have ha := (ReinasTrayecto.celda i k).mpr h'
    have hh : cuatro i k ∈ fibrasFila (catalogo n D) L :=
      mem_filter.mpr ⟨mem_union_left _ (conservaSub hL ha),h'⟩
    simp only [sitio,if_pos hh,ReinasMetas.Exterior.activa hh,Y.ho _ hh,vacia,
      extremoPesos h hw hL _ hh,if_pos h',if_pos ha,Complex.ofReal_zero,sub_zero]
  · have hn : cuatro i k ∉ fibrasFila (catalogo n D) L := fun hh => h' (mem_filter.mp hh).2
    simp only [sitio,if_neg hn,if_neg h',sub_self,Complex.ofReal_zero]

theorem contraccionFinal (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (hr : R = ejesF n L) (hc : C = ejesC n L) (G : Diagrama) :
    contraccionZ (T:=tablero n s L) G (sitios Y) (aristas Y) 1 =
      (ReinasCoste.valor (residual n L) G : ℂ) := by
  have hf : filasLibres n L = s := by
    have he : L.filter (fun c => c < n) = R := by
      rw [hr]
      ext i
      exact mem_filter.trans enFilas.symm
    rw [filasLibres,he,Y.H.nr]
  let x := fun i k : Fin n => if cuatro i k ⊆ L then masaPoisson n L (cuatro i k) else 0
  have ht : cambia (tablero n s L) x (campoMascara n L (masaPoisson n L)) = residual n L := by
    rw [cambia,lineasFinal,residual,residualLazos,hf] <;> rfl
  have he := contraccionReal (T:=tablero n s L) (z:=1) (a:=sitios Y) (d:=aristas Y) x
    (campoMascara n L (masaPoisson n L)) (sitiosFinal h hw hL) (aristasFinal h hw hL hr hc) G
  rw [ht] at he
  exact he


end
end ReinasRamas.Extremos
