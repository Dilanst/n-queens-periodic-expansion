import ReinasEstabilidad.Maximo
import ReinasEstabilidad.Muestreo
import ReinasEstabilidad.InicialMeta
import ReinasEstabilidad.Unicidad
import ReinasEstabilidad.Aplicacion
namespace ReinasEstabilidad
open ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000
variable {n : ℕ}

variable {L U ε : ℝ} {x y : Tabla n}

theorem engrosa {L' U' : ℝ} (h : Banda x L U) (a : L' ≤ L) (b : U ≤ U') :
    Banda x L' U' := by
  have one {t : ℝ} (k : t ∈ Set.Icc L U) : t ∈ Set.Icc L' U' :=
    ⟨a.trans k.1,k.2.trans b⟩
  exact ⟨fun i => one (h.r i),fun i => one (h.c i),fun i => one (h.d i),
    fun i => one (h.a i), fun i j => one (h.celda i j)⟩

theorem bandaExacta : LeyBandaExacta := by
  intro n x hx
  have he {t : ℝ} (ht : t ∈ Set.Icc (-26000:ℝ) 26000) :
      Real.exp t ∈ Set.Icc bajo alto :=
    ⟨Real.exp_le_exp.mpr ht.1,Real.exp_le_exp.mpr ht.2⟩
  refine ⟨fun i => he ?_,fun i => he ?_,fun k => he ?_,fun k => he ?_,
    fun i j => he (rangoZ hx i j)⟩
  · obtain ⟨a,b⟩ := hx.caja.1 i; constructor <;> linarith
  · obtain ⟨a,b⟩ := hx.caja.2.1 i; constructor <;> linarith
  · obtain ⟨a,b⟩ := hx.caja.2.2.1 k; constructor <;> linarith
  · obtain ⟨a,b⟩ := hx.caja.2.2.2 k; constructor <;> linarith

theorem errorCero : LeyErrorCero := by
  intro n x hx
  constructor <;> intros <;> simp only [hx.r,hx.c,hx.d,hx.a,sub_self,abs_zero,mul_zero,le_refl]

theorem anchoExp {s t : ℝ} (hl : 0 < L) (hu : 0 < U)
    (hs : Real.exp s ∈ Set.Icc L U) (ht : Real.exp t ∈ Set.Icc L U)
    (hd : |s-t| ≤ ε) : |Real.exp s - Real.exp t| ≤ U*ε := by
  obtain ⟨a,l,u,eq⟩ := pendienteExp hs ht
  rw [eq,abs_mul,abs_of_pos (hl.trans_le l)]
  exact mul_le_mul u hd (abs_nonneg _) hu.le

theorem anchoCelda (t : Tabla n) (h : Maximo t ε) (i j : Fin n) :
    |z t i j| ≤ 4*ε := by
  unfold z
  refine (abs_add_le _ _).trans ?_
  have hr := (abs_add_le (t.r i) (t.c j)).trans (add_le_add (h.1 i) (h.2.1 j))
  have hd := (abs_add_le _ _).trans (add_le_add hr (h.2.2.1 (idD i j)))
  exact (add_le_add hd (h.2.2.2 (idA i j))).trans (by linarith)

theorem estabilidad : LeyEstabilidad := by
  intro n x y L U ε η hn hl hu he hh hx hy ex ey ax ay
  have hrc : (dif x y).r = (dif x y).c := by simp only [dif,ax,ay]
  have h := energia hn (div_nonneg (add_nonneg he hh) hl.le) hrc (balance hl hx hy ex ey)
  have m := maximo hn hl hu hx hy ex ey h
  refine ⟨m,fun i j => ?_⟩
  have hd := anchoCelda _ m i j
  rw [←zDif] at hd
  exact (anchoExp hl hu (hx.celda i j) (hy.celda i j) hd).trans (le_of_eq (by ring))

theorem inicialFisico : LeyInicial := by
  intro F hf hN
  obtain ⟨l,u,A,hl,hu,ha,h⟩ := muestreo hf hN
  let L := min bajo l
  let U := max alto u
  have hp : 0 < L := lt_min bajoPos hl
  have hq : 0 < U := lt_max_of_lt_right hu
  have ht : 0 < tasa L U := by unfold tasa;positivity
  let C := (1+4*(1+U)*tasa L U*A)
  refine ⟨C,by unfold C;positivity,?_⟩
  intro n hn
  have hn' : 0 < n := by omega
  have hn'' : (0:ℝ) < n := by exact_mod_cast hn'
  obtain ⟨y,hc,hb,he,hr,hs,hd,ha',hw⟩ := h n hn'
  refine ⟨y,hw,hr,hs,hd,ha',?_⟩
  intro x hx hnrm
  have bx : Banda x L U := engrosa (bandaExacta hx) (min_le_left _ _) (le_max_left _ _)
  have by' : Banda y L U := engrosa hb (min_le_right _ _) (le_max_right _ _)
  obtain ⟨hm,hp'⟩ := estabilidad hn' hp hq le_rfl (by positivity) bx by'
    (errorCero hx) he hnrm hc
  rw [zero_add] at hm
  simp only [zero_add] at hp'
  let a := tasa L U * (A/(n:ℝ)^2)
  have ha0 : 0 ≤ a := by unfold a;positivity
  have hC : 4*a+4*U*a ≤ C/(n:ℝ)^2 := by
    unfold a C
    rw [←mul_div_assoc,←mul_div_assoc,←mul_div_assoc,←add_div]
    exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
  have h1 : U*a ≤ C/(n:ℝ)^2 := by linarith only [hC,ha0,mul_nonneg hq.le ha0]
  have h2 : 4*a ≤ C/(n:ℝ)^2 := by linarith only [hC,mul_nonneg hq.le ha0]
  refine ⟨⟨fun i => ?_,fun j => ?_,fun k => ?_,fun k => ?_⟩,fun i j => ?_,?_⟩
  · simp only [tablaPerfil,pasoLee hn' pasoMedio,← hr]
    exact (anchoExp hp hq (bx.r i) (by'.r i) (hm.1 i)).trans h1
  · simp only [tablaPerfil,pasoLee hn' pasoMedio,← hs]
    exact (anchoExp hp hq (bx.c j) (by'.c j) (hm.2.1 j)).trans h1
  · simp only [tablaPerfil,pasoLee hn' pasoNd,← hd]
    exact (anchoExp hp hq (bx.d k) (by'.d k) (hm.2.2.1 k)).trans h1
  · simp only [tablaPerfil,pasoLee hn' pasoNa,← ha']
    exact (anchoExp hp hq (bx.a k) (by'.a k) (hm.2.2.2 k)).trans h1
  · rw [←hw]
    apply (hp' i j).trans
    apply le_trans _ hC
    unfold a
    linarith only [show 0 ≤ tasa L U * (A/(n:ℝ)^2) from ha0]
  · rintro (⟨i,j⟩ | (k|k))
    · change |z y i j - z x i j| ≤ _
      rw [abs_sub_comm, zDif]
      exact (anchoCelda _ hm i j).trans h2
    · rw [abs_sub_comm]
      exact (hm.2.2.1 k).trans ((show a ≤ 4*a by linarith only [ha0]).trans h2)
    · rw [abs_sub_comm]
      exact (hm.2.2.2 k).trans ((show a ≤ 4*a by linarith only [ha0]).trans h2)

theorem comparacionFisica : LeyComparacionFisica := by
  intro F hf hN
  obtain ⟨C,hc,h⟩ := inicialFisico hf hN
  refine ⟨C,hc.le,?_⟩
  intro n hn x hx hq
  obtain ⟨_,_,_,_,_,_,hy⟩ := h n hn
  exact ⟨(hy x hx hq).1,(hy x hx hq).2.1⟩

theorem casoFisico : LeyCasoFisico := by
  obtain ⟨F,hf,hg⟩ := existeFisicoSimetrico
  obtain ⟨X,_,_,h⟩ := discretos
  obtain ⟨C,hc,h'⟩ := comparacionFisica hf hg
  exact ⟨F,X,C,hf,hg,hc,fun n hn => ⟨(h n hn).1,(h n hn).2.1,
    h' hn (h n hn).1 (h n hn).2.1⟩⟩

theorem convergencia : LeyConvergenciaNodal := convergenciaNodal comparacionFisica
theorem perfilUnico : LeyUnicidadFisica := unicidadFisica comparacionFisica
theorem fisicaInversa : LeyAplicacion :=
  aplicacion comparacionFisica estabilidad bandaExacta errorCero

end
end ReinasEstabilidad
