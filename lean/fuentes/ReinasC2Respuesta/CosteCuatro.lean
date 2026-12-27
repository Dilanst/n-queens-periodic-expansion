import ReinasC2Respuesta.CosteTres

/-! Momento cuadrático de la matriz corregida fuera de los dos ejes.
Cada casilla tiene 12 pares de líneas distintas, de los cuales 2 quedan
en los ejes. El término de calibre se anula si interviene una oblicua. -/
namespace ReinasC2Respuesta.Coste
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja ReinasTasas ReinasC2Gamma ReinasC2Conjunto
open scoped Classical
noncomputable section
set_option maxHeartbeats 4800000
set_option maxRecDepth 3600

variable {n t r : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ}
  {u v : Fin (n-t) → ℝ} {C σ α : ℝ} {L : Finset ℕ}
  {q : Ind n L → ℝ}

/-- Dos líneas distintas determinan a lo sumo un átomo. -/
theorem cruceCuadrado (p : Ind n L → ℝ) {j k : Fin L.card} (h : j ≠ k) :
    (cruce (inc n L) univ p j k)^2 =
      ∑ i, if j ∈ inc n L i ∧ k ∈ inc n L i then (p i)^2 else 0 := by
  have hc : ∀ t u : Ind n L, t ≠ u → ((inc n L t) ∩ (inc n L u)).card ≤ 1 := by
    apply choquesMascara (n:=n) (a:=inc n L) (enum_iny L)
    · intro t
      rcases (ReinasTrayecto.soporte n L t).2.1 with ht|ht
      · exact Or.inl ht.le
      obtain ⟨a,b,hab⟩ := (ReinasTrayecto.soporte n L t).2.2.mp ht
      exact Or.inr ⟨a,b,(ReinasTrayecto.original n L t).trans hab⟩
    · intro t u i l ht hu
      rw [ReinasTrayecto.original] at ht hu
      exact enum_iny (atomos n L) (ht.trans hu.symm)
  rw [cruce,← sum_filter,sq,sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum,sum_eq_single_of_mem i hi,sq]
  intro a ha hne
  have hi' := (mem_filter.mp hi).2
  have ha' := (mem_filter.mp ha).2
  exact (h (card_le_one.mp (hc a i hne) j
    (mem_inter.mpr ⟨ha'.1,hi'.1⟩) k (mem_inter.mpr ⟨ha'.2,hi'.2⟩))).elim

def cuenta (E : Finset (Fin r)) (x : ℝ) (j k : Fin r) :=
  if j ∈ E ∧ k ∈ E ∧ j ≠ k then x else 0

theorem totalCuenta (E : Finset (Fin r)) (x : ℝ) :
    (∑ j, ∑ k, cuenta E x j k) = (E.card:ℝ) * (((E.card-1:ℕ):ℝ) * x) := by
  have hf (j : Fin r) : (∑ k, cuenta E x j k) =
      if j ∈ E then (((E.card-1:ℕ):ℝ) * x) else 0 := by
    by_cases hj : j ∈ E
    · have he : univ.filter (fun k => j ∈ E ∧ k ∈ E ∧ j ≠ k) = E.erase j := by
        ext k
        simp [hj,ne_comm,and_comm]
      unfold cuenta
      rw [if_pos hj,← sum_filter,he,sum_const,card_erase_of_mem hj,nsmul_eq_mul]
    simp [cuenta,hj]
  simp_rw [hf]
  rw [← sum_filter,show univ.filter (fun j => j ∈ E) = E by ext j; simp,
    sum_const,nsmul_eq_mul]

def ejesDe (n : ℕ) (L : Finset ℕ) (i : Ind n L) :=
  (inc n L i).filter (fun j => enumera L j < 2*n)

theorem dosEjesDe (i : Ind n L) (hi : (inc n L i).card = 4) :
    (ejesDe n L i).card = 2 := by
  obtain ⟨a,b,hab⟩ := (ReinasTrayecto.soporte n L i).2.2.mp hi
  have hf : (ejesDe n L i).image (enumera L) = {a.val,n+b.val} := by
    ext x
    have hu : x ∈ (ejesDe n L i).image (enumera L) ↔
        x ∈ (inc n L i).image (enumera L) ∧ x < 2*n := by
      constructor
      · rintro hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact ⟨mem_image_of_mem _ (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
      · rintro ⟨hx,hl⟩
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hx
        exact mem_image_of_mem _ (mem_filter.mpr ⟨hj,hl⟩)
    rw [hu,ReinasTrayecto.original,hab]
    simp only [cuatro,mem_insert,mem_singleton]
    omega
  rw [← card_image_of_injective _ (enum_iny L),hf,card_pair (by omega)]

def matriz (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) (j k : Fin L.card) :=
  corregida (inc n L) p (polar n L) j k - ReinasTrayecto.delta j k

def eje (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) (j k : Fin L.card) :=
  if enumera L j < 2*n ∧ enumera L k < 2*n then (matriz n L p j k)^2 else 0

theorem entradaOblicua (he : equilibrioEn (inc n L) univ q univ) (j k : Fin L.card) :
    (matriz n L q j k)^2 - eje n L q j k =
    ∑ i, (cuenta (inc n L i) ((q i)^2) j k - cuenta (ejesDe n L i) ((q i)^2) j k) := by
  by_cases ha : enumera L j < 2*n ∧ enumera L k < 2*n
  · simp [eje,ha.1,ha.2,cuenta,ejesDe]
  have hg : polar n L j * polar n L k = 0 := by
    unfold polar
    split_ifs <;> first | omega | ring
  have hv (i : Ind n L) : cuenta (ejesDe n L i) ((q i)^2) j k = 0 := by
    refine if_neg ?_
    intro h
    exact ha ⟨(mem_filter.mp h.1).2,(mem_filter.mp h.2.1).2⟩
  simp only [hv,sub_zero,eje,if_neg ha,matriz,corregida,hg,zero_div,add_zero]
  by_cases h : j = k
  · subst k
    have hj : cruce (inc n L) univ q j j = 1 := by
      simpa only [cruce,and_self] using he j (mem_univ _)
    simp [hj,ReinasTrayecto.delta,cuenta]
  rw [ReinasTrayecto.delta,if_neg h,sub_zero,cruceCuadrado q h]
  simp [cuenta,h]

theorem porAtomo (p : Ind n L → ℝ) (i : Ind n L) :
    (∑ j, ∑ k, (cuenta (inc n L i) ((p i)^2) j k - cuenta (ejesDe n L i) ((p i)^2) j k)) =
      10 * (if (inc n L i).card = 4 then (p i)^2 else 0) := by
  simp only [sum_sub_distrib,totalCuenta]
  rcases (ReinasTrayecto.soporte n L i).2.1 with h|h
  · have ht : (ejesDe n L i).card ≤ 1 := (card_le_card (filter_subset _ _)).trans h.le
    have hz : (ejesDe n L i).card - 1 = 0 := by omega
    norm_num [h,hz]
  norm_num [h,dosEjesDe i h]
  ring

def momento (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) :=
  ∑ j, ∑ k, (matriz n L p j k)^2

def momentoEjes (n : ℕ) (L : Finset ℕ) (p : Ind n L → ℝ) :=
  ∑ j, ∑ k, eje n L p j k

theorem traza (he : equilibrioEn (inc n L) univ q univ) :
    momento n L q - momentoEjes n L q = 10 * casillasDos (inc n L) q := by
  let f (j k : Fin L.card) (i : Ind n L) :=
    cuenta (inc n L i) ((q i)^2) j k - cuenta (ejesDe n L i) ((q i)^2) j k
  calc
    _ = ∑ j, ∑ k, ∑ i, f j k i := by
      simp only [momento,momentoEjes,← sum_sub_distrib,entradaOblicua he,f]
    _ = ∑ j, ∑ i, ∑ k, f j k i := sum_congr rfl fun j _ => sum_comm
    _ = ∑ i, ∑ j, ∑ k, f j k i := sum_comm
    _ = _ := by
      rw [casillasDos,mul_sum]
      exact sum_congr rfl fun i _ => porAtomo q i

theorem trazaEspectral (he : equilibrioEn (inc n L) univ q univ) {x : Fin L.card → ℝ}
    (hx : espectro (corregida (inc n L) q (polar n L)) x) :
    (∑ j, (x j - 1)^2) - momentoEjes n L q = 10 * casillasDos (inc n L) q := by
  rw [(ReinasTrayecto.momentos hx).2]
  exact traza he

theorem matrizFisica (n : ℕ) (L : Finset ℕ) (i j : Fin L.card) :
    matriz n L (puntoEscala n L 0) i j =
      ReinasTasas.wPaso n L i j - ReinasTrayecto.delta i j := rfl

def restoDet (n : ℕ) (L : Finset ℕ) :=
  -(Real.log (detPoisson n L / 2) / 2) - momento n L (puntoEscala n L 0) / 4

def fondo (n s : ℕ) (L : Finset ℕ) :=
  restoDet n L + momentoEjes n L (puntoEscala n L 0) / 4 +
    ∑ i : Fin 2, (Λlazos.F (i.val + 1) (Λlazos.residual n L (masaPoisson n L)) -
      Λlazos.F (i.val + 1) (Λlazos.torres s))

theorem extrae (hp : EsPunto n L 0 (puntoEscala n L 0)) (s : ℕ) :
    Accion.correccion n s L =
      fondo n s L + casillasDos (inc n L) (puntoEscala n L 0) := by
  unfold fondo restoDet Accion.correccion
  linarith only [traza hp.eq]

theorem cancelaContacto (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2) :
    let L := vivas π t z
    let w := Accion.campo R G u v
    |(Accion.correccion n (n-t) L - Accion.costo n L w) -
      (fondo n (n-t) L + (casillasDos (inc n L) (puntoEscala n L 0) -
        ∑ i, ∑ j, (M i j)^2) - pares n L w / 2)| ≤
      19 * ∑ k ∈ diag n L, (carga n L w k)^3 := by
  dsimp only
  have hl := parejas h he hp hc hα hs
  rw [extrae hp,abs_le]
  constructor <;> linarith only [(abs_le.mp hl).1,(abs_le.mp hl).2]

/-- Control de Hellinger por la divergencia generalizada, sin normalizar las masas. -/
theorem raices {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (Real.sqrt x - Real.sqrt y)^2 ≤ Accion.termino x (Real.log y) := by
  have hu := Real.sqrt_pos.mpr hx
  have hv := Real.sqrt_pos.mpr hy
  have ht := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne',Real.log_sqrt hy.le,Real.log_sqrt hx.le] at ht
  have he : x * (Real.sqrt y / Real.sqrt x) = Real.sqrt x * Real.sqrt y := by
    rw [← mul_div_assoc,div_eq_iff hu.ne']
    linear_combination (-Real.sqrt y) * Real.sq_sqrt hx.le
  have hl := mul_le_mul_of_nonneg_left ht hx.le
  rw [mul_sub x (Real.sqrt y / Real.sqrt x),he] at hl
  rw [Accion.termino,Real.exp_log hy]
  linarith only [hl,Real.sq_sqrt hx.le,Real.sq_sqrt hy.le]

/-- Recuperación del contacto de la distribución de prueba en las coordenadas físicas. -/
theorem contactoPrueba (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v) :
    let L := vivas π t z
    let w := Accion.campo R G u v
    casillasDos (inc n L) (prueba n L w ∘ enumera (atomos n L)) =
      ∑ i, ∑ j, (M i j)^2 := by
  let L := vivas π t z
  let w := Accion.campo R G u v
  change casillasDos (inc n L) (prueba n L w ∘ enumera (atomos n L)) = ∑ i, ∑ j, (M i j)^2
  rw [← contacto h he,casillasDos,celdas,sum_filter]
  conv_rhs => rw [← enum_im (atomos n L),sum_image (enum_iny _).injOn]
  refine sum_congr rfl fun i _ => ?_
  have hc := congrArg card (ReinasTrayecto.original n L i)
  rw [card_image_of_injective _ (enum_iny L)] at hc
  by_cases hi : (enumera (atomos n L) i).card = 4 <;>
    simp only [Function.comp_apply,hc,prueba,hi,if_false,if_true,w]

def tercera (n : ℕ) (L : Finset ℕ) (p y : Ind n L → ℝ) :=
  ∑ i, if (inc n L i).card = 4 then (p i + y i)^3 else 0

theorem variacion (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2) :
    let L := vivas π t z
    let w := Accion.campo R G u v
    let p := puntoEscala n L 0
    let y := prueba n L w ∘ enumera (atomos n L)
    (casillasDos (inc n L) p - ∑ i, ∑ j, (M i j)^2)^2 ≤
      distancia n L (prueba n L w) * (2 * tercera n L p y) := by
  let L := vivas π t z
  let w := Accion.campo R G u v
  let p := puntoEscala n L 0
  let y := prueba n L w ∘ enumera (atomos n L)
  let a := fun i : Ind n L => Real.sqrt (p i) - Real.sqrt (y i)
  let b := fun i : Ind n L => if (inc n L i).card = 4 then
    (Real.sqrt (p i) + Real.sqrt (y i)) * (p i + y i) else 0
  have hy (i : Ind n L) : 0 < y i := positiva h he hc hα hs _ (enum_mem _ i)
  have hq (i : Ind n L) : 0 < p i := by
    obtain ⟨v,hv⟩ := hp.estacion
    have hh : p i = Real.exp (ReinasMascara.lectura (inc n L) v i) := by simpa using hv i
    rw [hh]
    exact Real.exp_pos _
  have ha : (∑ i, (a i)^2) ≤ distancia n L (prueba n L w) := by
    refine sum_le_sum fun i _ => ?_
    rw [show a i = -(Real.sqrt (y i) - Real.sqrt (p i)) by unfold a; ring,neg_sq]
    exact raices (hy i) (hq i)
  have hb : (∑ i, (b i)^2) ≤ 2 * tercera n L p y := by
    rw [tercera,mul_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases hi : (inc n L i).card = 4
    · have hh : (Real.sqrt (p i) + Real.sqrt (y i))^2 ≤ 2*(p i + y i) := by
        linarith only [sq_nonneg (Real.sqrt (p i) - Real.sqrt (y i)),
          Real.sq_sqrt (hq i).le,Real.sq_sqrt (hy i).le]
      simp only [b,if_pos hi,mul_pow]
      linarith only [mul_le_mul_of_nonneg_right hh (sq_nonneg (p i + y i))]
    simp [b,hi]
  have hu : casillasDos (inc n L) p - (∑ i, ∑ j, (M i j)^2) = ∑ i, a i * b i := by
    have hy' : casillasDos (inc n L) y = ∑ i, ∑ j, (M i j)^2 := contactoPrueba h he
    rw [← hy',casillasDos,casillasDos,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    by_cases hi : (inc n L i).card = 4
    · have hh : (Real.sqrt (p i) - Real.sqrt (y i)) * (Real.sqrt (p i) + Real.sqrt (y i)) =
          p i - y i := by linarith only [Real.sq_sqrt (hq i).le,Real.sq_sqrt (hy i).le]
      simp only [a,b,if_pos hi]
      rw [← mul_assoc,hh]
      ring
    simp [b,hi]
  change (casillasDos (inc n L) p - ∑ i, ∑ j, (M i j)^2)^2 ≤
    distancia n L (prueba n L w) * (2 * tercera n L p y)
  rw [hu]
  exact (Finset.sum_mul_sq_le_sq_mul_sq univ a b).trans
    (mul_le_mul ha hb (sum_nonneg fun i _ => sq_nonneg _) (cubico h he hp hc hα hs).1)

def colaCargas (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ k ∈ diag n L, (localPol (5*Nat.clog 2 n) (carga n L w k) - (carga n L w k)^2/2)

/-- Identidad en la propia cantidad de Coste.mascara. La suma de cuadrados
de M se descuenta de la de q y el resto conserva la divergencia completa. -/
theorem saldoLimpio {ζ χ δ : ℝ} (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ) :
    let L := vivas π t z
    let w := Accion.campo R G u v
    saldo π t z R G u v p = fondo n (n-t) L - pares n L w / 2 +
      (casillasDos (inc n L) (puntoEscala n L 0) - ∑ i, ∑ j, (M i j)^2) +
      distancia n L (prueba n L w) - colaCargas n L w -
      (ReinasFisica.Gamma.campo p.H p.W 0).re -
      Listas.peso (Precios.mascara π t z R G) M (Precios.original R G)
        (Carta.valor p) (5*Nat.clog 2 n) := by
  dsimp only
  rw [saldo,extrae hp,lectura,colaCargas,sum_sub_distrib,separa,contacto h he]
  ring

theorem estimaCola (hn : 0 < n) (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2) :
    let L := vivas π t z
    let w := Accion.campo R G u v
    |colaCargas n L w| ≤ 3 * (∑ k ∈ diag n L, (carga n L w k)^3) + 12/(n:ℝ)^4 := by
  let L := vivas π t z
  let w := Accion.campo R G u v
  have hu : |(∑ k ∈ diag n L, hueco (carga n L w k)) -
      ∑ k ∈ diag n L, (carga n L w k)^2/2| ≤ 3 * ∑ k ∈ diag n L, (carga n L w k)^3 := by
    rw [← sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
      primera (cargaCorta h he hc hα k).1 ((cargaCorta h he hc hα k).2.trans hs))
  have ht := truncada hn h he hp hc hα hs
  have hb := balance h he hp
  rw [lectura] at ht
  dsimp only
  rw [colaCargas,sum_sub_distrib,abs_le]
  constructor <;> linarith only [hb,(abs_le.mp ht).1,(abs_le.mp ht).2,(abs_le.mp hu).1,(abs_le.mp hu).2]

end
end ReinasC2Respuesta.Coste
