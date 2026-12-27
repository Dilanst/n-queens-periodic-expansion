import ReinasTramo

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3400000

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n} {L : Finset ℕ}

/-- Sucesos de margen uno en todas las líneas, incluidas las oblicuas.
Cada átomo contiene al menos una línea, por lo que solo puede aparecer
cero o una vez. -/
def cubiertas (n : ℕ) (L : Finset ℕ) : Finset (Finset (Ind n L)) :=
  univ.filter fun X => ∀ j, (X.filter (fun a => j ∈ inc n L a)).card = 1

/-- Peso de Poisson de los márgenes uno. El factor exponencial incluye
también los átomos de multiplicidad cero. -/
def masaUnos (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) : ℝ :=
  ∑ X ∈ cubiertas n L, Real.exp (-(∑ a, p a)) * ∏ a ∈ X, p a

theorem lineaCubierta {X : Finset (Ind n L)} (hX : X ∈ cubiertas n L)
    {l : ℕ} (hl : l ∈ L) :
    ∃! a, a ∈ X ∧ l ∈ enumera (atomos n L) a := by
  obtain ⟨j,rfl⟩ := enum_ex hl
  obtain ⟨a,ha⟩ := card_eq_one.mp ((mem_filter.mp hX).2 j)
  have h (e) : e ∈ X ∧ enumera L j ∈ enumera (atomos n L) e ↔ e = a := by
    rw [← reduce_mem,← mem_filter (p:=fun b => j ∈ inc n L b),ha,mem_singleton]
  exact ⟨a,(h a).mpr rfl,fun e he => (h e).mp he⟩

theorem sinRepetir {X : Finset (Ind n L)} (hX : X ∈ cubiertas n L)
    {a b : Ind n L} (ha : a ∈ X) (hb : b ∈ X) {l : ℕ}
    (hua : l ∈ enumera (atomos n L) a) (hub : l ∈ enumera (atomos n L) b) : a = b :=
  (lineaCubierta hX ((memAtomo.mp (enum_mem _ a)).1 hua)).unique ⟨ha,hua⟩ ⟨hb,hub⟩

theorem celdaFila {X : Finset (Ind n (vivas π t z))}
    (hX : X ∈ cubiertas n (vivas π t z)) {i : Fin n} (hi : i ∉ filasRuta π t) :
    ∃ c : Fin n, ∃ a ∈ X, enumera (atomos n (vivas π t z)) a = cuatro i c := by
  have hv : i.val ∈ vivas π t z := by
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_range.mpr (by omega),?_⟩,
      restaCero i i ((filasOriginales i i i).mpr rfl)⟩
    intro h
    obtain ⟨k,hk,hik⟩ := mem_biUnion.mp h
    exact hi (((filasOriginales _ _ _).mp hik).symm ▸ hk)
  obtain ⟨a,⟨ha,hl⟩,_⟩ := lineaCubierta hX hv
  rcases fq_tipo _ _ a with ⟨_,k,c,he,_⟩|⟨_,l,he,_,hle,_⟩
  · rw [he] at hl
    rw [(filasOriginales _ _ _).mp hl]
    exact ⟨c,a,ha,he⟩
  · rw [he,mem_singleton] at hl
    omega

theorem celdasSeparadas {X : Finset (Ind n (vivas π t z))}
    (hX : X ∈ cubiertas n (vivas π t z))
    {f : Fin n → Fin n} (hf : ∀ i ∈ filasRuta π t, f i = z i)
    (hu : ∀ i ∉ filasRuta π t, ∃ a ∈ X, enumera (atomos n (vivas π t z)) a = cuatro i (f i))
    {i j : Fin n} (hi : i ∉ filasRuta π t) (hne : i ≠ j) :
    Disjoint (cuatro i (f i)) (cuatro j (f j)) := by
  obtain ⟨a,ha,he⟩ := hu i hi
  apply disjoint_left.mpr
  intro l hl hl'
  rw [← he] at hl
  by_cases hj : j ∈ filasRuta π t
  · rw [hf j hj] at hl'
    have hv : l ∈ vivas π t z := (memAtomo.mp (enum_mem _ a)).1 hl
    exact (mem_sdiff.mp (mem_sdiff.mp hv).1).2 (mem_biUnion.mpr ⟨j,hj,hl'⟩)
  obtain ⟨b,hb,he'⟩ := hu j hj
  rw [← he'] at hl'
  rw [sinRepetir hX ha hb hl hl'] at he
  exact hne (cuatroIgual (he.symm.trans he')).1

theorem sinAtaqueCelda {i j c d : Fin n} (h : Disjoint (cuatro i c) (cuatro j d)) :
    c ≠ d ∧ distancia i.val j.val ≠ distancia c.val d.val := by
  have hd := disjoint_left.mp h
  constructor
  · rintro rfl
    exact hd (a:=n+c.val) (by simp [cuatro]) (by simp [cuatro])
  intro he
  have hor : (idD i c).val = (idD j d).val ∨ (idA i c).val = (idA j d).val := by
    simp only [distancia,idD,idA] at *
    omega
  rcases hor with h'|h'
  · exact hd (a:=2*n+(idD i c).val) (by simp [cuatro]) (by rw [h']; simp [cuatro])
  · exact hd (a:=4*n+(idA i c).val) (by simp [cuatro]) (by rw [h']; simp [cuatro])

/-- De cualquier cubierta de la máscara se reconstruye una permutación legal
que extiende el prefijo. Las vacantes quedan forzadas una vez fijadas las filas. -/
theorem deCubierta (hz : ParcialLegal π t z) {X : Finset (Ind n (vivas π t z))}
    (hX : X ∈ cubiertas n (vivas π t z)) :
    ∃ x : OrdenFila n, ReinasExistencia.Legal x ∧ (∀ i ∈ filasRuta π t, x i = z i) ∧
      cubiertaX (vivas π t z) (filasRuta π t) x = X := by
  let L := vivas π t z
  let I := filasRuta π t
  let f : Fin n → Fin n := fun i => if hi : i ∈ I then z i else (celdaFila hX hi).choose
  have hf (i : Fin n) (hi : i ∈ I) : f i = z i := by simp only [f,dif_pos hi]
  have hu (i : Fin n) (hi : i ∉ I) : ∃ a ∈ X, enumera (atomos n L) a = cuatro i (f i) := by
    simp only [f,dif_neg hi]
    exact (celdaFila hX hi).choose_spec
  have hlegal (i j : Fin n) (hij : i ≠ j) :
      f i ≠ f j ∧ distancia i.val j.val ≠ distancia (f i).val (f j).val := by
    by_cases hi : i ∈ I
    · by_cases hj : j ∈ I
      · rw [hf i hi,hf j hj]
        exact hz.2 i hi j hj hij
      exact sinAtaqueCelda (celdasSeparadas hX hf hu hj hij.symm).symm
    exact sinAtaqueCelda (celdasSeparadas hX hf hu hi hij)
  have hinj : Function.Injective f := fun i j he =>
    Classical.byContradiction fun h => (hlegal i j h).1 he
  let x : OrdenFila n := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hinj)
  have hx : ReinasExistencia.Legal x := fun i j h => (hlegal i j h).2
  have hfix : ∀ i ∈ filasRuta π t, x i = z i := hf
  refine ⟨x,hx,hfix,?_⟩
  let Y := cubiertaX L I x
  have hY : Y ∈ cubiertas n L := mem_filter.mpr ⟨mem_univ _,cubiertaUno hx hfix⟩
  have hsub : X ⊆ Y := by
    intro a ha
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rcases fq_tipo n L a with ⟨_,i,c,he,hc⟩|⟨_,l,he,hl,_,_⟩
    · have hi : i ∉ I := by
        intro hi
        have h := hc ((filasOriginales i c i).mpr rfl)
        exact (mem_sdiff.mp (mem_sdiff.mp h).1).2
          (mem_biUnion.mpr ⟨i,hi,(filasOriginales _ _ _).mpr rfl⟩)
      obtain ⟨b,hb,he'⟩ := hu i hi
      have hab : a = b := sinRepetir hX ha hb (l:=i.val)
        (by rw [he]; exact (filasOriginales _ _ _).mpr rfl)
        (by rw [he']; exact (filasOriginales _ _ _).mpr rfl)
      exact Or.inl ⟨i,mem_compl.mpr hi,hab.symm ▸ he'⟩
    · refine Or.inr ⟨l,he,?_⟩
      intro i hil
      by_cases hi : i ∈ I
      · rw [hfix i hi] at hil
        exact (mem_sdiff.mp (mem_sdiff.mp hl).1).2 (mem_biUnion.mpr ⟨i,hi,hil⟩)
      obtain ⟨b,hb,he'⟩ := hu i hi
      have hab := sinRepetir hX ha hb (l:=l) (by rw [he]; simp) (by rw [he']; exact hil)
      have h4 := cardCuatro i (f i)
      rw [← he',← hab,he,card_singleton] at h4
      omega
  refine Finset.Subset.antisymm ?_ hsub
  intro a ha
  have hp : 0 < (inc n L a).card := by
    rcases fq_tipo n L a with ⟨h,_⟩|⟨h,_⟩ <;> omega
  obtain ⟨j,hj⟩ := card_pos.mp hp
  obtain ⟨b,⟨hb,hl⟩,_⟩ := lineaCubierta hX (enum_mem L j)
  exact (sinRepetir hY (hsub hb) ha hl (reduce_mem.mp hj)) ▸ hb

theorem cuentaCubiertas (hz : ParcialLegal π t z) :
    ((cubiertas n (vivas π t z)).card : ℝ) = terminan (filasRuta π t) z := by
  let L := vivas π t z
  let I := filasRuta π t
  let A := (soluciones n).filter (fun x => ∀ i ∈ I, x i = z i)
  have legal {x : OrdenFila n} (h : x ∈ A) : ReinasExistencia.Legal x :=
    (mem_filter.mp (mem_filter.mp h).1).2
  have fija {x : OrdenFila n} (h : x ∈ A) : ∀ i ∈ filasRuta π t, x i = z i :=
    (mem_filter.mp h).2
  have hin : Set.InjOn (cubiertaX L I) (↑A : Set (OrdenFila n)) := by
    intro x hx y hy he
    exact recuperaCubierta (legal hx) (fija hx) (fija hy) he
  have he : cubiertas n L = A.image (cubiertaX L I) := by
    ext X
    constructor
    · intro hX
      obtain ⟨x,hx,hf,he⟩ := deCubierta hz hX
      exact mem_image.mpr ⟨x,mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hx⟩,hf⟩,he⟩
    · intro hX
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hX
      exact mem_filter.mpr ⟨mem_univ _,cubiertaUno (legal hx) (fija hx)⟩
  exact congrArg (Nat.cast : ℕ → ℝ) ((congrArg Finset.card he).trans (card_image_of_injOn hin))

theorem masaCubierta {p : Ind n L → ℝ} (hp : EsPunto n L 0 p)
    {X : Finset (Ind n L)} (hX : X ∈ cubiertas n L) :
    Real.exp (-(∑ a, p a)) * ∏ a ∈ X, p a =
      Real.exp (-ReinasTrayecto.valor n L - (L.card : ℝ)) := by
  obtain ⟨w,hw⟩ := hp.estacion
  have he (e) : p e = Real.exp (ReinasMascara.lectura (inc n L) w e) := by simpa using hw e
  have ha := accionAnterior he hp.eq
  have hv : ReinasTrayecto.valor n L = accionPadre p w := by
    unfold ReinasTrayecto.valor elegida
    rw [dif_pos (show ∃ t, esAccion (inc n L) univ univ t from ⟨_,ha⟩)]
    exact unicaAccion (fun i _ => subset_univ _) (Exists.choose_spec _) ha
  have hu : ∑ a ∈ X, ReinasMascara.lectura (inc n L) w a = ∑ j, w j := by
    have h (a) : ReinasMascara.lectura (inc n L) w a =
        ∑ j, if j ∈ inc n L a then w j else 0 := by
      rw [← sum_filter]
      simp [ReinasMascara.lectura]
    simp_rw [h]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    rw [← sum_filter,sum_const,(mem_filter.mp hX).2 j,one_smul]
  rw [prod_congr rfl (fun a _ => he a),← Real.exp_sum,hu,← Real.exp_add,hv,accionPadre]
  congr 1
  ring

theorem masaUnos_fisica (hz : ParcialLegal π t z)
    {p : Ind n (vivas π t z) → ℝ} (hp : EsPunto n (vivas π t z) 0 p) :
    masaUnos n (vivas π t z) p = terminan (filasRuta π t) z *
      Real.exp (-ReinasTrayecto.valor n (vivas π t z) - ((vivas π t z).card : ℝ)) := by
  unfold masaUnos
  rw [sum_congr rfl (fun _ h => masaCubierta hp h),sum_const,nsmul_eq_mul,cuentaCubiertas hz]

theorem comparaUnos (hz : ParcialLegal π t z)
    {p : Ind n (vivas π t z) → ℝ} (hp : EsPunto n (vivas π t z) 0 p) (P δ : ℝ) :
    (Real.exp (P - δ) ≤ terminan (filasRuta π t) z ∧
      terminan (filasRuta π t) z ≤ Real.exp (P + δ)) ↔
    (Real.exp (P - ReinasTrayecto.valor n (vivas π t z) - ((vivas π t z).card:ℝ) - δ) ≤
      masaUnos n (vivas π t z) p ∧ masaUnos n (vivas π t z) p ≤
      Real.exp (P - ReinasTrayecto.valor n (vivas π t z) - ((vivas π t z).card:ℝ) + δ)) := by
  let A := ReinasTrayecto.valor n (vivas π t z)
  let R : ℝ := (vivas π t z).card
  rw [masaUnos_fisica hz hp,show P - A - R - δ = (P - δ) + (-A - R) by ring,
    show P - A - R + δ = (P + δ) + (-A - R) by ring,
    Real.exp_add (P-δ) (-A-R),Real.exp_add (P+δ) (-A-R)]
  exact and_congr (mul_le_mul_iff_of_pos_right (Real.exp_pos _)).symm
    (mul_le_mul_iff_of_pos_right (Real.exp_pos _)).symm

end
end ReinasTasas
