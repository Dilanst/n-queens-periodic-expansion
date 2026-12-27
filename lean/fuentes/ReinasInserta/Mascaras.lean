import ReinasInserta.ExtraccionLocal
import ReinasInserta.Caras

/-!
# Paso a las filas físicas

Los átomos de dos líneas pueden aparecer en el camino aun si su peso
en el extremo es cero. La fila del extremo se reindexa por las columnas
permitidas, con la misma máscara que en la prueba física de grado fijo.
-/

namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset Metric ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {n t J p : ℕ} {A B b r M C : ℝ} {L : Finset ℕ} {U : Finset (Finset ℕ)}
  {w F : Finset ℕ → ℂ → ℂ} {j : ℕ}

/-- En el extremo físico las torres auxiliares no contribuyen. -/
def valorExterior (n t J : ℕ) (L e : Finset ℕ) : ℝ :=
  if e ∈ atomos n L then
    Real.exp (potencialMascara Λlazos J n (L \ e) (n-(t+1)) -
      potencialMascara Λlazos J n L (n-t))
  else 0

theorem sumaExterior (π : OrdenFila n) (h : t < n) (z : Posicion n)
    (hU : atomos n (vivas π t z) ⊆ U) (J m : ℕ) (b ρ : ℝ) :
    (∑ e ∈ ramaFila U (vivas π t z) (π ⟨t,h⟩).val, valorExterior n t J (vivas π t z) e) =
      ReinasTasas.fila J m b ρ π t h z := by
  let L := vivas π t z
  let i := π ⟨t,h⟩
  let S := (columnas π t h z).image (cuatro i)
  have hi : Function.Injective (cuatro i) := fun _ _ he => (cuatroIgual he).2
  have hs : S ⊆ ramaFila U L i.val := by
    intro e he
    obtain ⟨k,hk,rfl⟩ := mem_image.mp he
    have ha := (permiteViva π h z k).mp hk
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hU ha,(memAtomo.mp ha).1⟩,
      (filasOriginales _ _ _).mpr rfl⟩
  have hc (e) (he : e ∈ ramaFila U L i.val) (hne : e ∉ S) : valorExterior n t J L e = 0 := by
    refine if_neg ?_
    intro ha
    obtain ⟨k,rfl⟩ := atomoFila ha (mem_filter.mp he).2
    exact hne (mem_image.mpr ⟨k,(permiteViva π h z k).mpr ha,rfl⟩)
  change (∑ e ∈ ramaFila U L i.val, valorExterior n t J L e) = _
  rw [← sum_subset hs hc]
  unfold S
  rw [sum_image hi.injOn,ReinasTasas.fila]
  apply sum_congr rfl
  intro k hk
  have hm : L \ cuatro i k = vivas π (t+1) (coloca π t h z k) := by
    change (libres π t z \ {2*n,4*n}) \ cuatro (π ⟨t,h⟩) k = _
    rw [vivas,ReinasTrayecto.inserta]
    ext l
    simp only [mem_sdiff]
    tauto
  rw [valorExterior,if_pos ((permiteViva π h z k).mp hk),hm,
    ReinasTasas.P,ReinasTasas.P,fe_pot,fe_pot]

/-- Las escalas logarítmicas pueden depender de cada línea. Solo se
identifican los potenciales de los hijos con peso final distinto de cero. -/
def ExtremoMascara (n t J : ℕ) (U : Finset (Finset ℕ)) (L : Finset ℕ)
    (j : ℕ) (w F : Finset ℕ → ℂ → ℂ) : Prop :=
  atomos n L ⊆ U ∧ ∃ u : ℕ → ℂ,
    F L 1 = (potencialMascara Λlazos J n L (n-t) : ℂ) + ∑ l ∈ L, u l ∧
    ∀ e ∈ ramaFila U L j,
      (e ∈ atomos n L → w e 1 = Complex.exp (∑ l ∈ e, u l) ∧
        F (L \ e) 1 = (potencialMascara Λlazos J n (L \ e) (n-(t+1)) : ℂ) +
          ∑ l ∈ L \ e, u l) ∧
      (e ∉ atomos n L → w e 1 = 0)

theorem desescalaFila (h : ExtremoMascara n t J U L j w F) (e : Finset ℕ)
    (he : e ∈ ramaFila U L j) :
    pesoMascara L w F e 1 = (valorExterior n t J L e : ℂ) := by
  obtain ⟨_,u,hp,hf⟩ := h
  by_cases ha : e ∈ atomos n L
  · obtain ⟨hw,hh⟩ := (hf e he).1 ha
    have hu := sum_sdiff (f:=u) (memAtomo.mp ha).1
    rw [pesoMascara,hw,hh,hp,← Complex.exp_add,valorExterior,if_pos ha,← hu]
    push_cast
    congr 1
    ring
  simp only [pesoMascara,(hf e he).2 ha,zero_mul,valorExterior,if_neg ha,Complex.ofReal_zero]


/-- Datos locales del camino sobre una bola. -/
def BolaMascara (U : Finset (Finset ℕ)) (L : Finset ℕ) (j : ℕ)
    (w F : Finset ℕ → ℂ → ℂ) (M C : ℝ) (D : Set ℂ) : Prop :=
  DifferentiableOn ℂ (F L) D ∧
  (∀ e ∈ ramaFila U L j, DifferentiableOn ℂ (w e) D ∧ DifferentiableOn ℂ (F (L \ e)) D) ∧
  ∀ z ∈ D, (∑ e ∈ ramaFila U L j, ‖w e z‖) ≤ M ∧
    ∀ e ∈ ramaFila U L j, (F (L \ e) z - F L z).re ≤ C

/-- La masa y el incremento del potencial se controlan por separado.
Cada paso tiene longitud a lo sumo r y las cotas valen en el disco
de radio 4r correspondiente. -/
def CaminoMascara (U : Finset (Finset ℕ)) (L : Finset ℕ) (j : ℕ)
    (w F : Finset ℕ → ℂ → ℂ) (M C r : ℝ) (p : ℕ) : Prop :=
  0 < r ∧ BolaMascara U L j w F M C (closedBall 0 (2*r)) ∧
    ∃ x : ℕ → ℂ, x 0 = 0 ∧ x p = 1 ∧ ∀ i < p,
      dist (x (i+1)) (x i) ≤ r ∧ BolaMascara U L j w F M C (closedBall (x i) (4*r))

/-- División del segmento real en pasos iguales. -/
theorem caminoPorSegmento (hr : 0 < r) (hp : 1 ≤ (p:ℝ)*r)
    (hd : ∀ y : ℝ, y ∈ Set.Icc (0:ℝ) 1 →
      BolaMascara U L j w F M C (closedBall (y:ℂ) (4*r))) :
    CaminoMascara U L j w F M C r p := by
  have hp' : 0 < (p:ℝ) := by
    by_contra! h
    linarith only [hp,mul_nonpos_of_nonpos_of_nonneg h hr.le]
  let x := fun i : ℕ => (((i:ℝ)/(p:ℝ):ℝ):ℂ)
  have hx : x p = 1 := by unfold x; rw [div_self hp'.ne',Complex.ofReal_one]
  refine ⟨hr,?_,x,by simp [x],hx,?_⟩
  · have hh := hd 0 ⟨le_rfl,zero_le_one⟩
    rw [Complex.ofReal_zero] at hh
    have hs : closedBall (0:ℂ) (2*r) ⊆ closedBall 0 (4*r) :=
      closedBall_subset_closedBall (by linarith)
    exact ⟨hh.1.mono hs,fun e he =>
      ⟨(hh.2.1 e he).1.mono hs,(hh.2.1 e he).2.mono hs⟩,fun z hz => hh.2.2 z (hs hz)⟩
  intro i hi
  refine ⟨?_,hd ((i:ℝ)/(p:ℝ)) ⟨by positivity,(div_le_one hp').mpr (by exact_mod_cast hi.le)⟩⟩
  unfold x
  rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← sub_div,
    Nat.cast_add,Nat.cast_one,add_sub_cancel_left,abs_of_pos (by positivity)]
  exact (div_le_iff₀ hp').mpr (by rw [mul_comm];exact hp)

theorem tuboMascara (hb : 1 ≤ B) (hm : M * Real.exp C ≤ B)
    (hc : CaminoMascara U L j w F M C r p) :
    Tubo (fun z => (∑ e ∈ ramaFila U L j, pesoMascara L w F e z)-1) r (caja B) p := by
  obtain ⟨hr,_,x,hx,hp,hi⟩ := hc
  refine ⟨hr,x,hx,hp,?_⟩
  intro i hip
  obtain ⟨hd,hf,he,hu⟩ := hi i hip
  refine ⟨hd,?_,?_⟩
  · refine DifferentiableOn.sub (DifferentiableOn.sum fun e h => ?_) (differentiableOn_const 1)
    exact (he e h).1.mul (((he e h).2.sub hf).cexp)
  intro z hz
  have hmass : (∑ e ∈ ramaFila U L j, ‖pesoMascara L w F e z‖) ≤ B := by
    refine le_trans ?_ ((mul_le_mul_of_nonneg_right (hu z hz).1 (Real.exp_pos C).le).trans hm)
    rw [sum_mul]
    refine sum_le_sum fun e h => ?_
    rw [pesoMascara,norm_mul,Complex.norm_exp]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ((hu z hz).2 e h)) (norm_nonneg _)
  apply (norm_sub_le _ _).trans
  rw [norm_one]
  refine (add_le_add ((norm_sum_le _ _).trans hmass) le_rfl).trans ?_
  unfold caja
  have hb' : 0 ≤ B := zero_le_one.trans hb
  exact add_le_add le_rfl (one_le_mul_of_one_le_of_one_le
    (le_add_of_nonneg_left (by positivity)) hb)

/-- En este criterio las hipótesis de coste se formulan sobre los errores
del logaritmo de cada partición, antes de la extracción. -/
def EntradaMascara (n J p : ℕ) (b A B : ℝ) (U : Finset (Finset ℕ)) (L : Finset ℕ)
    (j : ℕ) (w F : Finset ℕ → ℂ → ℂ) : Prop :=
  ∃ M C r : ℝ, M * Real.exp C ≤ B ∧ CaminoMascara U L j w F M C r p ∧
    RecorteMascara (particionMascara U w L) (F L) r b A J n ∧
    ∀ e ∈ ramaFila U L j, RecorteMascara (particionMascara U w (L \ e)) (F (L \ e)) r b A J n

theorem filaDeMascaras (hb : 0 < b) (hA : 0 ≤ A) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ (p : ℕ) (B : ℝ) (U : Finset (Finset ℕ)) (L : Finset ℕ)
      (j : ℕ) (w F : Finset ℕ → ℂ → ℂ) (V : Finset ℕ → ℝ),
      constanteRecorte b A J ≤ B → j ∈ L → EntradaMascara n J p b A B U L j w F →
      (∀ e ∈ ramaFila U L j, pesoMascara L w F e 1 = (V e : ℂ)) →
      DatosFila n J p B (ramaFila U L j) V := by
  filter_upwards [discoDeMascaras hb hA J] with n hn
  rintro p B U L j w F V hB hj ⟨M,C,r,hm,hc,hp,he⟩ hv
  obtain ⟨hf,hf',hu⟩ := hc.2.1
  obtain ⟨hd,hδ,hN⟩ := hn U L j w F r M C hj hc.1 hf hp
    (fun e h => ⟨(hf' e h).1,(hf' e h).2,he e h⟩) hu
  have hconst : 1 ≤ constanteRecorte b A J := le_max_left _ _
  have ht := tuboMascara (hconst.trans hB) hm hc
  refine ⟨pesoMascara L w F,r,constanteRecorte b A J / (n:ℝ)^(J+1),ordenInsercion J n,?_,hδ,hN,
    div_le_div_of_nonneg_right hB (by positivity),ht,hv⟩
  exact ⟨hd.1,hd.2.1,hd.2.2.1,fun z hz => (hd.2.2.2.1 z hz).trans hm,hd.2.2.2.2⟩


/-- La escala inferior c admite máscaras hijas un paso más pequeñas.
El número de pasos se fija antes de pedir el grado J. -/
def ExteriorMascaras : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ p : ℕ, ∀ J : ℕ, 3 ≤ J →
    ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ c A B : ℝ, 0 < c ∧ 0 ≤ A ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        ∃ (U : Finset (Finset ℕ)) (w F : Finset ℕ → ℂ → ℂ),
          EntradaMascara n J p c A B U (vivas π t z) (π ⟨t,h⟩).val w F ∧
          ExtremoMascara n t J U (vivas π t z) (π ⟨t,h⟩).val w F

theorem exteriorDeMascaras (ho : ExteriorMascaras) : Exterior := by
  intro b hb hb'
  obtain ⟨p,hp⟩ := ho b hb hb'
  refine ⟨p,?_⟩
  intro J hJ
  obtain ⟨r,hr,hρ⟩ := hp J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ₀ hρ'
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₀ hρ'
  refine ⟨m₀,?_⟩
  intro m hm₀
  obtain ⟨c,A,B,hc,hA,N,hN⟩ := hm m hm₀
  obtain ⟨N',hN'⟩ := eventually_atTop.1 (filaDeMascaras hc hA J)
  let D := max B (constanteRecorte c A J)
  have hd : constanteRecorte c A J ≤ D := le_max_right _ _
  have hd' : 1 ≤ D := (show 1 ≤ constanteRecorte c A J from le_max_left _ _).trans hd
  refine ⟨D,zero_le_one.trans hd',max N N',?_⟩
  intro n hn hn₀ π t ht hs z hz hx hdev
  obtain ⟨U,w,F,⟨M,C,d,hM,h₀⟩,he⟩ := hN n (le_of_max_le_left hn) hn₀ π t ht hs z hz hx hdev
  refine ⟨Finset ℕ,ramaFila U (vivas π t z) (π ⟨t,ht⟩).val,valorExterior n t J (vivas π t z),
    ?_,sumaExterior π ht z he.1 J m b ρ⟩
  exact hN' n (le_of_max_le_right hn) p D U _ _ w F _ hd (ReinasTrayecto.activa π ht z)
    ⟨M,C,d,hM.trans (le_max_left _ _),h₀⟩ (desescalaFila he)

theorem filaCuartaDeMascaras (ho : ExteriorMascaras) : FilaCuarta 3 :=
  exteriorDeDatos (exteriorDeMascaras ho)

end
end ReinasInserta
