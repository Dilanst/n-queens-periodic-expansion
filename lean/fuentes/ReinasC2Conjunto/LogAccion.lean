import ReinasC2Conjunto.LogTasa

/-! Comparación de la acción de la máscara completa con el campo de
torres prolongado por potencial cero en las líneas oblicuas. -/
namespace ReinasC2Conjunto.Accion
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja ReinasTasas ReinasC2Gamma
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 3600

variable {n t s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ}
  {u v : Fin (n-t) → ℝ} {C σ ζ χ δ : ℝ}

def campo (R G : Fin s → Fin n) (u v : Fin s → ℝ) (k : ℕ) : ℝ :=
  (∑ i, if (R i).val = k then -Real.log (u i) else 0) +
  ∑ j, if n+(G j).val = k then -Real.log (v j) else 0

theorem sobre (h : numerados π t z R G) (u v : Fin (n-t) → ℝ)
    (i j : Fin (n-t)) :
    (∑ k ∈ cuatro (R i) (G j), campo R G u v k) =
      -Real.log (u i) + -Real.log (v j) := by
  unfold campo
  rw [sum_add_distrib]
  congr 1
  · rw [sum_comm]
    simp [filasOriginales,h.1.eq_iff]
  · rw [sum_comm]
    simp [colOriginal,h.2.1.eq_iff]

theorem oblicuo (u v : Fin (n-t) → ℝ) {k : ℕ} (hk : 2*n ≤ k) :
    campo R G u v k = 0 := by
  have hf (i) : (R i).val ≠ k := by omega
  have hc (j) : n+(G j).val ≠ k := by omega
  simp [campo,hf,hc]

theorem ejes (h : numerados π t z R G) (g : ℕ → ℝ) :
    (∑ k ∈ vivas π t z, g k) =
      (∑ i, g (R i).val) + (∑ j, g (n+(G j).val)) +
        ∑ k ∈ (vivas π t z).filter (fun k => 2*n ≤ k), g k := by
  let F := fun i => (R i).val
  let H := fun j => n+(G j).val
  have hf : Function.Injective F := fun _ _ e => h.1 (Fin.ext e)
  have hg : Function.Injective H := fun _ _ e => h.2.1 (Fin.ext (Nat.add_left_cancel e))
  have ha : (vivas π t z).filter (fun k => k < 2*n) = univ.image F ∪ univ.image H := by
    ext k
    simp only [mem_filter,dosFamilias h,mem_union,mem_image,mem_univ,true_and,F,H]
  have hj : Disjoint (univ.image F) (univ.image H) := by
    rw [disjoint_left]
    intro k hk hk'
    obtain ⟨i,_,hi⟩ := mem_image.mp hk
    obtain ⟨j,_,hj⟩ := mem_image.mp hk'
    unfold F at hi
    unfold H at hj
    omega
  have hh := sum_filter_add_sum_filter_not (vivas π t z) (fun k => k < 2*n) g
  rw [ha,sum_union hj,sum_image hf.injOn,sum_image hg.injOn] at hh
  simpa only [not_lt,F,H] using hh.symm

theorem precio (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v) :
    (∑ k ∈ vivas π t z, campo R G u v k) =
      -Real.log ((∏ i, u i) * ∏ j, v j) := by
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp he.2.2.2.2.ne'
  have hf (i) : (R i).val ∈ vivas π t z :=
    ((dosFamilias h _).mpr (.inl ⟨i,rfl⟩)).1
  have hg (j) : n+(G j).val ∈ vivas π t z :=
    ((dosFamilias h _).mpr (.inr ⟨j,rfl⟩)).1
  rw [Real.log_mul hu hv,Real.log_prod _ _ (prod_ne_zero_iff.mp hu),
    Real.log_prod _ _ (prod_ne_zero_iff.mp hv)]
  unfold campo
  rw [sum_add_distrib,neg_add]
  congr 1
  · rw [sum_comm]
    simp [hf]
  · rw [sum_comm]
    simp [hg]

theorem casilla (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (i j : Fin (n-t)) (hij : (i,j) ∈ Precios.mascara π t z R G) :
    Real.exp (∑ k ∈ cuatro (R i) (G j), campo R G u v k) = M i j := by
  have hl := he.2.2.2.1 i j
  rw [if_pos hij] at hl
  have hn : u i * v j * M i j ≠ 0 := by rw [← hl]; norm_num
  obtain ⟨huv,hm⟩ := mul_ne_zero_iff.mp hn
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp huv
  have hx := congrArg Real.log hl
  rw [Real.log_one,Real.log_mul huv hm,Real.log_mul hu hv] at hx
  rw [sobre h,show -Real.log (u i) + -Real.log (v j) = Real.log (M i j) by
    linarith only [hx]]
  exact Real.exp_log (lt_of_le_of_ne (he.1.entrada i j).1 hm.symm)

theorem sumaCasillas (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v) :
    (∑ S ∈ (atomos n (vivas π t z)).filter (fun S => S.card = 4),
      Real.exp (∑ k ∈ S, campo R G u v k)) = ((n-t:ℕ):ℝ) := by
  let f := fun i : Fin (n-t) × Fin (n-t) => cuatro (R i.1) (G i.2)
  have hf : Function.Injective f := by
    intro x y e
    obtain ⟨h₁,h₂⟩ := cuatroIgual e
    exact Prod.ext (h.1 h₁) (h.2.1 h₂)
  rw [← Precios.imagen h,sum_image hf.injOn]
  calc
    _ = ∑ i ∈ Precios.mascara π t z R G, M i.1 i.2 :=
      sum_congr rfl fun i hi => casilla h he i.1 i.2 hi
    _ = ∑ i : Fin (n-t) × Fin (n-t), M i.1 i.2 := by
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      have hl := he.2.2.2.1 i.1 i.2
      rw [if_neg hi] at hl
      obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp he.2.2.2.2.ne'
      exact (mul_eq_zero.mp hl.symm).resolve_left
        (mul_ne_zero (prod_ne_zero_iff.mp hu i.1 (mem_univ _))
          (prod_ne_zero_iff.mp hv i.2 (mem_univ _)))
    _ = _ := by simp [Fintype.sum_prod_type,he.2.1]

theorem huecos (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    (atomos n (vivas π t z)).filter (fun S => ¬ S.card = 4) =
      ((vivas π t z).filter (fun k => 2*n ≤ k)).image (fun k => ({k} : Finset ℕ)) := by
  ext S
  constructor
  · intro h
    obtain ⟨ha,hn⟩ := mem_filter.mp h
    obtain ⟨hs,hh⟩ := memAtomo.mp ha
    rcases hh with ⟨i,j,rfl⟩ | ⟨k,hk,_,rfl⟩
    · exact (hn (cardCuatro _ _)).elim
    exact mem_image.mpr ⟨k,mem_filter.mpr ⟨hs (mem_singleton_self _),hk⟩,rfl⟩
  · intro h
    obtain ⟨k,hk,rfl⟩ := mem_image.mp h
    obtain ⟨hv,hl⟩ := mem_filter.mp hk
    have hu := mem_range.mp (mem_sdiff.mp (mem_sdiff.mp hv).1).1
    exact mem_filter.mpr ⟨memAtomo.mpr ⟨singleton_subset_iff.mpr hv,
      .inr ⟨k,hl,hu,rfl⟩⟩,by simp⟩

theorem masa (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v) :
    (∑ S ∈ atomos n (vivas π t z), Real.exp (∑ k ∈ S, campo R G u v k)) =
      ((vivas π t z).card:ℝ) - ((n-t:ℕ):ℝ) := by
  have hi : Function.Injective (fun k : ℕ => ({k} : Finset ℕ)) := by
    intro k l e
    simpa using e
  rw [← sum_filter_add_sum_filter_not _ (fun S : Finset ℕ => S.card = 4),
    sumaCasillas h he,huecos,sum_image hi.injOn]
  have hv : ∀ k ∈ (vivas π t z).filter (fun k => 2*n ≤ k),
      Real.exp (∑ j ∈ ({k} : Finset ℕ), campo R G u v j) = 1 := by
    intro k hk
    rw [sum_singleton,oblicuo u v (mem_filter.mp hk).2,Real.exp_zero]
  rw [sum_congr rfl hv]
  have ht := ejes h (fun _ => (1:ℝ))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at ht ⊢
  linarith only [ht]

theorem referencia (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v) :
    canon (inc n (vivas π t z)) univ univ (campo R G u v ∘ enumera (vivas π t z)) =
      Real.log ((∏ i, u i) * ∏ j, v j) - ((n-t:ℕ):ℝ) := by
  let L := vivas π t z
  let w := campo R G u v
  have ha (i : Ind n L) :
      ReinasMascara.lectura (inc n L) (w ∘ enumera L) i =
        ∑ j ∈ enumera (atomos n L) i, w j := by
    rw [← ReinasTrayecto.original n L i,sum_image (enum_iny L).injOn]
    rfl
  have hm := masa h he
  have hl := precio h he
  rw [← enum_im (atomos n (vivas π t z)),sum_image (enum_iny _).injOn] at hm
  rw [← enum_im (vivas π t z),sum_image (enum_iny _).injOn] at hl
  change canon (inc n L) univ univ (w ∘ enumera L) = _
  simp only [canon,ha,Function.comp_apply,card_univ,Fintype.card_fin]
  unfold w L
  linarith only [hm,hl]

/-- La divergencia de una masa q con respecto a la masa exp(y). -/
def termino (q y : ℝ) : ℝ := q*Real.log q - q*y - q + Real.exp y

theorem noNeg {q : ℝ} (hq : 0 < q) (y : ℝ) : 0 ≤ termino q y := by
  have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (y-Real.log q)) hq.le
  have he : q * Real.exp (y-Real.log q) = Real.exp y := by
    calc
      _ = Real.exp (Real.log q) * Real.exp (y-Real.log q) := by rw [Real.exp_log hq]
      _ = _ := by rw [← Real.exp_add,show Real.log q + (y - Real.log q) = y by ring]
  rw [he] at h
  unfold termino
  linarith only [h]

def costo (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ i, termino (puntoEscala n L 0 i)
    (ReinasMascara.lectura (inc n L) (w ∘ enumera L) i)

theorem accionReal {L : Finset ℕ} (hp : EsPunto n L 0 (puntoEscala n L 0))
    (w : ℕ → ℝ) :
    0 ≤ costo n L w ∧
    ReinasTrayecto.valor n L =
      canon (inc n L) univ univ (w ∘ enumera L) - costo n L w := by
  let q := puntoEscala n L 0
  obtain ⟨v,hv⟩ := hp.estacion
  have he (i) : q i = Real.exp (ReinasMascara.lectura (inc n L) v i) := by
    simpa using hv i
  refine ⟨sum_nonneg (fun i _ => noNeg (show 0 < q i by rw [he]; positivity) _),?_⟩
  have ha := accionAnterior he hp.eq
  have hu : ReinasTrayecto.valor n L = accionPadre q v :=
    unicaAccion (fun _ _ => subset_univ _) (ReinasMascara.realiza ha) ha
  have suma (f : Fin L.card → ℝ) :
      ∑ i, q i * ReinasMascara.lectura (inc n L) f i = ∑ j, f j := by
    have hm (j) : ReinasMascara.margen (inc n L) univ q j = 1 := hp.eq j (mem_univ _)
    rw [parMargen (J:=univ) (fun _ _ => subset_univ _)]
    simp only [hm,one_mul]
  have hl (i) : Real.log (q i) = ReinasMascara.lectura (inc n L) v i := by
    rw [he,Real.log_exp]
  change ReinasTrayecto.valor n L =
    canon (inc n L) univ univ (w ∘ enumera L) -
    ∑ i, termino (q i) (ReinasMascara.lectura (inc n L) (w ∘ enumera L) i)
  simp only [hu,accionPadre,canon,termino,hl,sum_add_distrib,sum_sub_distrib,
    suma,card_univ,Fintype.card_fin]
  ring

/-- Determinante, contacto, y lazos uno y dos con sus fondos descontados. -/
def correccion (n s : ℕ) (L : Finset ℕ) : ℝ :=
  -(Real.log (detPoisson n L / 2) / 2) -
      (3/2) * casillasDos (inc n L) (puntoEscala n L 0) +
      ∑ i : Fin 2, (Λlazos.F (i.val + 1) (Λlazos.residual n L (masaPoisson n L)) -
        Λlazos.F (i.val + 1) (Λlazos.torres s))

theorem cancela (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ)
    (m d : ℕ) (b ρ : ℝ) :
    P 2 m b ρ π t z - Log.valor u v (Precios.original R G) p d =
      correccion n (n-t) (vivas π t z) - costo n (vivas π t z) (campo R G u v) -
      (ReinasFisica.Gamma.campo p.H p.W 0).re -
      ReinasC2Soportes.Conteo.corte (Precios.mascara π t z R G) (Precios.original R G)
        (Log.pol M (Precios.original R G) (Carta.valor p) d) d := by
  have hP : P 2 m b ρ π t z = ReinasTrayecto.valor n (vivas π t z) +
      baseTorres (n-t) + correccion n (n-t) (vivas π t z) := by
    rw [P,fe_pot]
    unfold potencialMascara correccion
    ring
  rw [hP,(accionReal hp (campo R G u v)).2,referencia h he,Log.valor,
    ReinasC2Soportes.Ancla.valor,baseTorres,ReinasRecorte.logUnif]
  ring

/-- En la parada el punto utilizado en la identidad es efectivo con la
hipótesis de desvío de Log.condicion, antes de invocar la comparación. -/
theorem punto {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ᶠ n : ℕ in atTop,
        0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m 2 n).desvio π (parada b n) z < ρ →
        EsPunto n (vivas π (parada b n) z) 0 (puntoEscala n (vivas π (parada b n) z) 0) := by
  obtain ⟨r,hr,h⟩ := ReinasTasas.origenInterior hb hb'
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ'
  obtain ⟨m₀,hm⟩ := h ρ hρ hρ'
  refine ⟨m₀,?_⟩
  intro m hm'
  obtain ⟨N,hN⟩ := hm m hm'
  filter_upwards [eventually_ge_atTop N] with n hn
  intro hpos π z hz hd
  exact hN n hn hpos π (parada b n) le_rfl z hz
    (lt_trans hd (show ρ < 2*ρ by linarith only [hρ]))

end
end ReinasC2Conjunto.Accion
