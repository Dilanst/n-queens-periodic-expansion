import ReinasC2Conjunto

/-! La distribución de prueba satisface todos los márgenes. La
divergencia del punto físico se compara con una suma sobre vacantes. -/
namespace ReinasC2Respuesta.Coste
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja ReinasTasas ReinasC2Gamma ReinasC2Conjunto
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 3600

variable {n t s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ}
  {u v : Fin (n-t) → ℝ} {C σ ζ χ δ α : ℝ} {L : Finset ℕ}
  {w : ℕ → ℝ}

def celdas (n : ℕ) (L : Finset ℕ) := (atomos n L).filter (fun S => S.card = 4)
def diag (n : ℕ) (L : Finset ℕ) := L.filter (fun k => 2*n ≤ k)
def peso (w : ℕ → ℝ) (S : Finset ℕ) := Real.exp (∑ i ∈ S, w i)
def carga (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :=
  if k ∈ diag n L then ∑ S ∈ (celdas n L).filter (fun S => k ∈ S), peso w S else 0
def prueba (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) (S : Finset ℕ) :=
  if S.card = 4 then peso w S else 1 - ∑ k ∈ S, carga n L w k

theorem partir (π : OrdenFila n) (t : ℕ) (z : Posicion n) (f : Finset ℕ → ℝ) :
    (∑ S ∈ atomos n (vivas π t z), f S) =
      (∑ S ∈ celdas n (vivas π t z), f S) + ∑ k ∈ diag n (vivas π t z), f {k} := by
  have hi : Function.Injective (fun k : ℕ => ({k} : Finset ℕ)) := by
    intro k l e
    simpa using e
  rw [← sum_filter_add_sum_filter_not _ (fun S : Finset ℕ => S.card = 4) f,
    Accion.huecos,sum_image hi.injOn]
  rfl

theorem tablero (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (f : Finset ℕ → ℝ) :
    (∑ S ∈ celdas n (vivas π t z), peso (Accion.campo R G u v) S * f S) =
      ∑ i, ∑ j, M i j * f (cuatro (R i) (G j)) := by
  let g := fun i : Fin (n-t) × Fin (n-t) => cuatro (R i.1) (G i.2)
  have hg : Function.Injective g := by
    intro x y e
    obtain ⟨h₁,h₂⟩ := cuatroIgual e
    exact Prod.ext (h.1 h₁) (h.2.1 h₂)
  rw [celdas,← Precios.imagen h,sum_image hg.injOn]
  calc
    _ = ∑ i ∈ Precios.mascara π t z R G, M i.1 i.2 * f (g i) :=
      sum_congr rfl fun i hi => congrArg (· * f (g i)) (Accion.casilla h he i.1 i.2 hi)
    _ = ∑ i : Fin (n-t) × Fin (n-t), M i.1 i.2 * f (g i) := by
      refine sum_subset (subset_univ _) fun i _ hi => ?_
      have hl := he.2.2.2.1 i.1 i.2
      rw [if_neg hi] at hl
      obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp he.2.2.2.2.ne'
      have hz := (mul_eq_zero.mp hl.symm).resolve_left
        (mul_ne_zero (prod_ne_zero_iff.mp hu i.1 (mem_univ _))
          (prod_ne_zero_iff.mp hv i.2 (mem_univ _)))
      rw [hz,zero_mul]
    _ = _ := by rw [Fintype.sum_prod_type]

theorem cargaCorta (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hc : Corto π t z α) (hα : 0 ≤ α) (k : ℕ) :
    0 ≤ carga n (vivas π t z) (Accion.campo R G u v) k ∧
    carga n (vivas π t z) (Accion.campo R G u v) k ≤ α*C := by
  have hC := zero_le_one.trans he.1.uno
  unfold carga
  split
  next hk =>
    have hd : (celdas n (vivas π t z)).filter (fun S => k ∈ S) = tramoD π t z k := by
      simp only [celdas,tramoD,filter_filter]
    rw [hd]
    have hn : 0 < ((n-t:ℕ):ℝ) := by exact_mod_cast he.1.tam
    have ha := hc k (mem_filter.mp hk).1 (mem_filter.mp hk).2
    refine ⟨sum_nonneg fun S _ => (Real.exp_pos _).le,?_⟩
    calc
      _ ≤ ∑ _S ∈ tramoD π t z k, C/((n-t:ℕ):ℝ) := by
        apply sum_le_sum
        intro S hS
        obtain ⟨hS,h₄,_⟩ := mem_filter.mp hS
        have hm : S ∈ (atomos n (vivas π t z)).filter (fun S => S.card = 4) :=
          mem_filter.mpr ⟨hS,h₄⟩
        rw [← Precios.imagen h] at hm
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hm
        rw [peso,Accion.casilla h he _ _ hi]
        exact (le_div_iff₀ hn).mpr (by rw [mul_comm]; exact (he.1.entrada _ _).2)
      _ = ((tramoD π t z k).card:ℝ)/((n-t:ℕ):ℝ)*C := by rw [sum_const,nsmul_eq_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ha hC
  next => exact ⟨le_rfl,mul_nonneg hα hC⟩

theorem viable (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (k : ℕ) (hk : k ∈ vivas π t z) :
    ∑ S ∈ (atomos n (vivas π t z)).filter (fun S => k ∈ S),
      prueba n (vivas π t z) (Accion.campo R G u v) S = 1 := by
  let L := vivas π t z
  let w := Accion.campo R G u v
  have hh : (∑ S ∈ celdas n L, if k ∈ S then prueba n L w S else 0) =
      ∑ S ∈ celdas n L, if k ∈ S then peso w S else 0 := by
    refine sum_congr rfl fun S hS => ?_
    rw [prueba,if_pos (mem_filter.mp hS).2]
  rw [sum_filter,partir π t z,hh]
  have hv (j : ℕ) : prueba n L w {j} = 1 - carga n L w j := by simp [prueba]
  change _ + (∑ j ∈ diag n L, if k ∈ ({j}:Finset ℕ) then prueba n L w {j} else 0) = _
  simp only [mem_singleton,sum_ite_eq,hv]
  by_cases hj : k ∈ diag n L
  · rw [if_pos hj,carga,if_pos hj,sum_filter]
    ring
  rw [if_neg hj,add_zero]
  have hl : k < 2*n := lt_of_not_ge (fun hge => hj (mem_filter.mpr ⟨hk,hge⟩))
  have ha := tablero h he (fun S => if k ∈ S then 1 else 0)
  simp only [mul_ite,mul_one,mul_zero] at ha
  rw [ha]
  rcases (dosFamilias h k).mp ⟨hk,hl⟩ with ⟨i,rfl⟩|⟨j,rfl⟩
  · rw [sum_comm]
    simp [filasOriginales,h.1.eq_iff,he.2.1]
  · simp [colOriginal,h.2.1.eq_iff,he.2.2.1]

theorem positiva (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hc : Corto π t z α) (hα : 0 ≤ α) (hsmall : α*C ≤ 1/2) :
    ∀ S ∈ atomos n (vivas π t z), 0 < prueba n (vivas π t z) (Accion.campo R G u v) S := by
  intro S hS
  unfold prueba
  split
  · exact Real.exp_pos _
  next hn =>
    rcases (memAtomo.mp hS).2 with ⟨i,j,rfl⟩ | ⟨k,_,_,rfl⟩
    · exact (hn (cardCuatro _ _)).elim
    rw [sum_singleton]
    linarith only [(cargaCorta h he hc hα k).2,hsmall]

theorem contrae {y : Finset ℕ → ℝ}
    (hm : ∀ k ∈ L, ∑ S ∈ (atomos n L).filter (fun S => k ∈ S), y S = 1)
    (v : Fin L.card → ℝ) :
    ∑ i : Ind n L, y (enumera (atomos n L) i) * ReinasMascara.lectura (inc n L) v i =
      ∑ j, v j := by
  have hh (j : Fin L.card) :
      ReinasMascara.margen (inc n L) univ (y ∘ enumera (atomos n L)) j = 1 := by
    have ht := hm _ (enum_mem L j)
    rw [← enum_filtro (atomos n L) (fun S => enumera L j ∈ S),
        sum_image (enum_iny _).injOn] at ht
    simpa only [reduce_mem,Function.comp_apply,ReinasMascara.margen] using ht
  change ∑ i : Ind n L, (y ∘ enumera (atomos n L)) i *
    ReinasMascara.lectura (inc n L) v i = _
  rw [ReinasMascara.parMargen (J:=univ) (fun _ _ => subset_univ _)]
  simp only [hh,one_mul]

def distancia (n : ℕ) (L : Finset ℕ) (y : Finset ℕ → ℝ) : ℝ :=
  ∑ i : Ind n L, Accion.termino (y (enumera (atomos n L) i))
      (Real.log (puntoEscala n L 0 i))

theorem pitagoras (hp : EsPunto n L 0 (puntoEscala n L 0)) {y : Finset ℕ → ℝ}
    (hm : ∀ k ∈ L, ∑ S ∈ (atomos n L).filter (fun S => k ∈ S), y S = 1)
    (w : ℕ → ℝ) :
    Accion.costo n L w + distancia n L y =
      ∑ S ∈ atomos n L, Accion.termino (y S) (∑ j ∈ S, w j) := by
  let q := puntoEscala n L 0
  obtain ⟨v,hv⟩ := hp.estacion
  have he (i) : q i = Real.exp (ReinasMascara.lectura (inc n L) v i) := by
    simpa using hv i
  have ha := accionAnterior he hp.eq
  have hu : ReinasTrayecto.valor n L = accionPadre q v :=
    unicaAccion (fun _ _ => subset_univ _) (ReinasMascara.realiza ha) ha
  have hl (i) : Real.log (q i) = ReinasMascara.lectura (inc n L) v i := by rw [he,Real.log_exp]
  have hw (i : Ind n L) : ∑ j ∈ enumera (atomos n L) i, w j =
      ReinasMascara.lectura (inc n L) (w ∘ enumera L) i := by
    rw [← ReinasTrayecto.original n L i,sum_image (enum_iny L).injOn]
    rfl
  have hc := (Accion.accionReal hp w).2
  rw [hu] at hc
  have ht : Accion.costo n L w = canon (inc n L) univ univ (w ∘ enumera L) -
      accionPadre q v := by linarith only [hc]
  conv_rhs => rw [← enum_im (atomos n L),sum_image (enum_iny _).injOn]
  rw [ht]
  change _ + (∑ i : Ind n L, Accion.termino (y (enumera (atomos n L) i)) (Real.log (q i))) = _
  simp only [canon,accionPadre,Accion.termino,hl,← he,hw,sum_add_distrib,sum_sub_distrib,contrae hm,card_univ,Fintype.card_fin]
  ring

def hueco (x : ℝ) := (1-x)*Real.log (1-x) + x

theorem balance (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0)) :
    let L := vivas π t z
    let w := Accion.campo R G u v
    Accion.costo n L w + distancia n L (prueba n L w) =
      ∑ k ∈ diag n L, hueco (carga n L w k) := by
  let L := vivas π t z
  let w := Accion.campo R G u v
  change Accion.costo n L w + distancia n L (prueba n L w) = _
  rw [pitagoras hp (viable h he),partir π t z]
  have hc : (∑ S ∈ celdas n L,
      Accion.termino (prueba n L w S) (∑ j ∈ S, w j)) = 0 := by
    refine sum_eq_zero fun S hS => ?_
    rw [prueba,if_pos (mem_filter.mp hS).2,peso,Accion.termino,Real.log_exp]
    ring
  rw [hc,zero_add]
  refine sum_congr rfl fun k hk => ?_
  have hw : w k = 0 := Accion.oblicuo u v (mem_filter.mp hk).2
  change Accion.termino (prueba n L w {k}) (∑ j ∈ ({k} : Finset ℕ), w j) = _
  simp only [prueba,card_singleton,show ¬ (1:ℕ) = 4 by decide,if_false,sum_singleton,
    hw,Accion.termino,hueco,Real.exp_zero]
  ring

end
end ReinasC2Respuesta.Coste
