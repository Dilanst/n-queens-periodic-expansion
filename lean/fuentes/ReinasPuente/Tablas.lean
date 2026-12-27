import ReinasPuente.TablasMeta
import ReinasPuente.Lineas
import ReinasContinuacion.FisicoB3

namespace ReinasPuente
open Finset ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEnergia ReinasEstabilidad ReinasExistencia ReinasPaso ReinasGanancia
open ReinasConjunto ReinasCoste ReinasDiscrepancia
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- Equilibrio de la línea como suma de casillas más la única vacante
posible. El segundo sumando desaparece en las dos familias axiales. -/
theorem margenRaiz : LeyMargenRaiz := by
  intro n hq j hj
  let L := raiz n
  let g := masaPoisson n L
  let f := fun e : Fin n × Fin n => cuatro e.1 e.2
  let D := univ.filter (fun e : Fin n × Fin n => j ∈ f e)
  let S := D.image f
  let E := (atomos n L).filter (fun T => j ∈ T)
  obtain ⟨r,hr⟩ := enum_ex hj
  have heq : ∑ T ∈ E, g T = 1 := by
    unfold E
    rw [fp_sumaFiltro]
    have he := (puntoElegido hq).eq r (mem_univ _)
    simp only [reduce_mem,hr] at he
    simpa only [g,L,masaPoisson,fp_pesoEnumera] using he
  have hS : S ⊆ E := by
    intro T ht
    obtain ⟨e,he,rfl⟩ := mem_image.mp ht
    exact mem_filter.mpr ⟨(ReinasTrayecto.celda _ _).mpr (todaCelda _ _),(mem_filter.mp he).2⟩
  have hE (T : Finset ℕ) (ht : T ∈ E) : T ∈ S ∨ 2*n ≤ j ∧ T = {j} := by
    obtain ⟨hT,hj'⟩ := mem_filter.mp ht
    rcases (memAtomo.mp hT).2 with ⟨i,k,rfl⟩|⟨k,hk,_,rfl⟩
    · exact .inl (mem_image.mpr ⟨(i,k),mem_filter.mpr ⟨mem_univ _,hj'⟩,rfl⟩)
    · have := mem_singleton.mp hj'
      exact .inr ⟨by omega,by rw [this]⟩
  have hsum : (∑ e : Fin n × Fin n,
      if j ∈ cuatro e.1 e.2 then g (cuatro e.1 e.2) else 0) = ∑ T ∈ S, g T := by
    unfold S D
    rw [sum_image (fun _ _ _ _ h => fo_cuatroIny h),sum_filter]
  rw [hsum]
  by_cases ho : 2*n ≤ j
  · have hjs : {j} ∉ S := by
      intro hs
      obtain ⟨e,_,he⟩ := mem_image.mp hs
      have hi : e.1.val ∈ f e := (filasOriginales _ _ _).mpr rfl
      rw [he,mem_singleton] at hi
      omega
    have he : E = insert {j} S := by
      ext T
      rw [mem_insert]
      constructor
      · intro ht
        exact (hE T ht).elim Or.inr (fun h => Or.inl h.2)
      rintro (rfl|ht)
      · have h6 := (memRaiz.mp hj).1
        exact mem_filter.mpr ⟨memAtomo.mpr ⟨singleton_subset_iff.mpr hj,.inr ⟨j,ho,h6,rfl⟩⟩,
          mem_singleton_self _⟩
      · exact hS ht
    rw [he,sum_insert hjs] at heq
    rw [if_pos ho,add_comm]
    exact heq
  have he : E = S := Subset.antisymm
    (fun T ht => (hE T ht).resolve_right (fun h => ho h.1)) hS
  rw [if_neg ho,add_zero,← he]
  exact heq

theorem divideTabla {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    tablaRaiz n i j / n = masaPoisson n (raiz n) (cuatro i j) := by
  rw [tablaRaiz,mul_div_cancel_left₀ _ (by positivity : (n:ℝ) ≠ 0)]

/-- El margen ordinario vale uno incluso en las diagonales. En éstas la
masa de casillas deja fuera exactamente la vacante del átomo unitario. -/
theorem tablaDesdeCotas : LeyCotasPoisson → LeyTablasDesdeRaiz := by
  rintro ⟨a,M,u,ha,hu,N,hN⟩
  let z := min a (min u 1)
  refine ⟨z,M,N,?_⟩
  intro n hn hn0
  obtain ⟨hq,hx,hvac⟩ := hN n hn hn0
  have hzu : z ≤ u := (min_le_right _ _).trans (min_le_left _ _)
  have hz1 : z ≤ 1 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨by unfold z; positivity,fun i j => ⟨(min_le_left _ _).trans (hx i j).1,(hx i j).2⟩,?_,?_,?_⟩
  · intro i
    have h := margenRaiz hq i.val (memRaiz.mpr (by omega))
    simp only [Fintype.sum_prod_type,filasOriginales,if_neg (show ¬2*n ≤ i.val by omega),
      add_zero] at h
    simp_rw [divideTabla hn0]
    simpa [Finset.sum_ite_irrel] using h
  · intro j
    have h := margenRaiz hq (n+j.val) (memRaiz.mpr (by omega))
    simp only [Fintype.sum_prod_type,colOriginal,if_neg (show ¬2*n ≤ n+j.val by omega),
      add_zero] at h
    simp_rw [divideTabla hn0]
    simpa using h
  intro F b hF
  rw [sum_filter]
  simp_rw [divideTabla hn0]
  by_cases he : ∃ e : Fin n × Fin n, idx F (e.1:ℤ) (e.2:ℤ) = b
  · obtain ⟨e,he⟩ := he
    have hf : b ∈ lineasFis n F := by
      rw [← he]
      rcases hF with rfl|rfl <;> simp only [lineasFis,idx,mem_Ioo,mem_Ico] <;> omega
    rw [← (controlLineasRaiz n hn0).1] at hf
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hf
    obtain ⟨hj,hf⟩ := mem_filter.mp hj
    have hj2 : 2*n ≤ j := by
      by_contra! h
      simp only [lineaDe,if_pos h] at hf
      rcases hF with rfl|rfl <;> split at hf <;> contradiction
    have h := margenRaiz hq j hj
    rw [if_pos hj2] at h
    have hp (e : Fin n × Fin n) :
        j ∈ cuatro e.1 e.2 ↔ idx F (e.1:ℤ) (e.2:ℤ) = (lineaDe n j).2 := by
      rw [claveLinea j e, lineaC, hf,Prod.ext_iff]
      exact ⟨fun h => h.2.symm,fun h => ⟨hf,h.symm⟩⟩
    simp only [hp] at h
    linarith only [h,hzu,hvac j hj hj2]
  · push_neg at he
    simp only [if_neg (he _),sum_const_zero]
    exact sub_nonneg.mpr hz1

/-- En la raíz x=1. La semilla de E1 es entonces la densidad continua
en los centros dividida por n, sin factores de vacancia adicionales. -/
theorem semillaCentro {n : ℕ} (hn : 0 < n) (i j : Fin n) :
    semillaPeso n (raiz n) (fraccion n 0) (cuatro i j) =
      nuUno (centroCasilla n i.val) (centroCasilla n j.val) / n := by
  obtain ⟨_,_,_,hk⟩ := fb_cte perfilUno
  rw [fb_semillaK hk perfilUno semillaProducto hn hn i j (todaCelda i j)]
  have hf : fraccion n 0 = 1 := by
    unfold fraccion
    rw [Nat.sub_zero,div_self (by positivity : (n:ℝ) ≠ 0)]
  simp [hf,fb_k]

/-- La cota logarítmica de la reconstrucción sólo se usa a radio fijo.
Ni la partición ni la constante pueden depender del tamaño n. -/
theorem inferiorBethe :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n → ∀ i j : Fin n,
      a ≤ (n:ℝ) * masaBethe n (raiz n) (cuatro i j) := by
  obtain ⟨l,_,_,hl,_,_,_,_,_,_,hb,_⟩ := cotasPerfil perfilUno
  obtain ⟨_,_,_,_,hE⟩ := reconstruccionCuantitativa
  obtain ⟨A,ρ,hA,hρ,m,hm⟩ := hE (1/2) (by norm_num) (by norm_num)
  obtain ⟨N,hN⟩ := hm m le_rfl
  obtain ⟨R,hR⟩ := inicioFisico m (2*ρ) (by positivity)
  let B := A * (2*ρ + 1 + 1)
  refine ⟨Real.exp (-B)*l,by positivity,N+R,?_⟩
  intro n hn hn0 i j
  have hz : ParcialLegal (1 : OrdenFila n) 0 id := by
    simp [ParcialLegal,filasRuta]
    funext r
    simp [ReinasEstabilidad.restringe,filasRuta]
  have ht := hR n (by omega) hn0
  obtain ⟨q,hq,hlog,_,_⟩ := hN n (by omega) hn0 1 0 (Nat.zero_le _) id hz ht
  obtain ⟨u,hu⟩ := enum_ex ((ReinasTrayecto.celda i j).mpr (todaCelda i j))
  let p := nuUno (centroCasilla n i.val) (centroCasilla n j.val)
  have hmin : l ≤ p := (hb _ (fb_centro01 i.isLt) _ (fb_centro01 j.isLt)).1
  have h0 : 0 < p := hl.trans_le hmin
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn0
  have h1 : 1 / ((m:ℝ)+1) ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < m+1)).mpr (by linarith)
  have h2 : 1 / (n:ℝ) ≤ 1 := (div_le_iff₀ (by positivity : (0:ℝ) < n)).mpr (by simpa using hn')
  have h3 := (hlog u).trans (mul_le_mul_of_nonneg_left
    (add_le_add (add_le_add ht.le h1) h2) hA)
  have ll : semillaRef n (raiz n) (fraccion n 0) u = p / n := by
    have hu' := semillaCentro hn0 i j
    rw [semillaPeso,← hu,fp_pesoEnumera] at hu'
    exact hu'
  have hf : -B ≤ Real.log (q u / (p / n)) := by
    rw [← ll]
    exact (abs_le.mp h3).1
  have hr := Real.exp_le_exp.mpr hf
  rw [Real.exp_log (div_pos (hq.pos u) (by positivity : 0 < p / (n:ℝ)))] at hr
  have hj : Real.exp (-B) * (p / n) ≤ q u := (le_div_iff₀ (by positivity : 0 < p / (n:ℝ))).mp hr
  have hb' : Real.exp (-B)*p ≤ q u * n := by
    rw [← mul_div_assoc] at hj
    exact (div_le_iff₀ (by positivity : (0:ℝ) < n)).mp hj
  have hbeta : masaBethe n (raiz n) = pesoAtomos n (raiz n) q := fq_elegido hq
  rw [hbeta,← hu,fp_pesoEnumera,mul_comm (n:ℝ)]
  exact (mul_le_mul_of_nonneg_left hmin (Real.exp_pos _).le).trans hb'

/-- El cociente entre Poisson y Bethe queda entre 1/2 y 3/2 en todos los
átomos, incluidas las vacantes. La cota se obtiene de epsilonUniforme. -/
theorem cotasPoisson : LeyCotasPoisson := by
  obtain ⟨a,ha,W,hW⟩ := inferiorBethe
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ1,hB⟩ := reconstruccionFisica
  have hb : (0:ℝ) < 1/2 := by norm_num
  obtain ⟨ρ,hρ,hρ'⟩ := hB (1/2) hb (by norm_num)
  obtain ⟨m,hm⟩ := hρ' ρ hρ le_rfl
  obtain ⟨N,hN⟩ := hm m le_rfl
  obtain ⟨R,hR⟩ := inicioFisico m (2*ρ) (by positivity)
  obtain ⟨ε,S,_,hS⟩ := ReinasMascara.epsilonUniforme hM hb hι hγ hγ1
  refine ⟨a/2,(3/2)*M,ι/2,by positivity,by positivity,W+N+R+S,?_⟩
  intro n hn hn0
  have hz : ParcialLegal (1 : OrdenFila n) 0 id := by
    simp [ParcialLegal,filasRuta]
    funext r
    simp [ReinasEstabilidad.restringe,filasRuta]
  have ht := hR n (by omega) hn0
  have hP := reconstruyeTC (hN n (by omega) hn0 1 0 (Nat.zero_le _) id hz ht)
  have hbn : (1/2:ℝ) * n ≤ ((n-0 : ℕ) : ℝ) := by rw [Nat.sub_zero];linarith
  obtain ⟨_,hep,hctrl⟩ := hS n (by omega) hn0
  obtain ⟨⟨p,w,hw,he,hclose,_⟩,_,_⟩ :=
    hctrl (ReinasTrayecto.seis 1 0 id) (ReinasTrayecto.padreReal (Nat.zero_le n) hz hbn hP)
  have hq : EsPunto n (raiz n) 0 p := by
    rw [funext hw] at he ⊢
    exact fx_puntoCero he
  have hh : masaPoisson n (raiz n) = pesoAtomos n (raiz n) p := by
    unfold masaPoisson
    exact congrArg (pesoAtomos n (raiz n)) (puntoUnico (puntoElegido ⟨p,hq⟩) hq)
  have hcomp (T : Finset ℕ) (hT : T ∈ atomos n (raiz n)) :
      masaBethe n (raiz n) T / 2 ≤ masaPoisson n (raiz n) T ∧
      masaPoisson n (raiz n) T ≤ 3/2 * masaBethe n (raiz n) T := by
    obtain ⟨u,hu⟩ := enum_ex hT
    have hp : 0 < masaBethe n (raiz n) T := hP.pos T hT
    have hc : |p u / masaBethe n (raiz n) T - 1| ≤ 1/2 := by
      rw [← hu]
      exact (hclose u).trans hep
    obtain ⟨hl,hu'⟩ := abs_le.mp hc
    have hl' := (le_div_iff₀ hp).mp (show 1/2 ≤ p u / masaBethe n (raiz n) T by linarith)
    have hu'' := (div_le_iff₀ hp).mp (show p u / masaBethe n (raiz n) T ≤ 3/2 by linarith)
    have he' : masaPoisson n (raiz n) T = p u := by rw [hh,← hu,fp_pesoEnumera]
    rw [he']
    exact ⟨by linarith only [hl'],hu''⟩
  refine ⟨⟨p,hq⟩,?_,?_⟩
  · intro i j
    obtain ⟨hl,hu⟩ := hcomp _ ((ReinasTrayecto.celda i j).mpr (todaCelda i j))
    have hbase := hW n (by omega) hn0 i j
    have htop : masaBethe n (raiz n) (cuatro i j) ≤ M/n := hP.dif i j (todaCelda i j)
    have hm' := (le_div_iff₀ (by positivity : (0:ℝ) < n)).mp htop
    unfold tablaRaiz
    exact ⟨by linarith only [hbase,mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg n)],
      by linarith only [hm',mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg n)]⟩
  · intro j hj hj2
    have hs : {j} ∈ atomos n (raiz n) := memAtomo.mpr
      ⟨singleton_subset_iff.mpr hj,.inr ⟨j,hj2,(memRaiz.mp hj).1,rfl⟩⟩
    have hv : ι ≤ masaBethe n (raiz n) {j} := hP.vac j hj hj2
    exact (div_le_div_of_nonneg_right hv (by norm_num : (0:ℝ) ≤ 2)).trans (hcomp _ hs).1

theorem tablasDesde : LeyTablasDesdeRaiz := tablaDesdeCotas cotasPoisson


end
end ReinasPuente
