import ReinasFibras.PotencialTubo

/-! Normalización aditiva de todas las ramas, incluidas las hijas.
El calibre admite una dirección nula. Para recuperar su suma basta
contraer los márgenes con la parte imaginaria de sus coordenadas. -/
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

theorem contrae {U : Atomos} {z : ℂ} (hm : Margen U L w z) (f : ℕ → ℂ) :
    ∑ i ∈ L, f i = ∑ a ∈ fibrasFila U L, (∑ i ∈ a, f i)*w a z := by
  calc
    _ = ∑ i ∈ L, f i * ∑ a ∈ ramaFila U L i, w a z :=
      sum_congr rfl fun i hi => by rw [hm i hi,mul_one]
    _ = _ := by
      simp only [ramaFila,sum_filter,mul_sum,mul_ite,mul_zero]
      rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      have hi : L.filter (fun i => i ∈ a) = a := by
        ext i
        exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp ha).2 h)
      rw [← sum_filter,hi,← sum_mul]

theorem accionCero (Y : DatosRama n s J p b B K r D L R C w) :
    localAccion Y 0 = (L.card:ℂ) - s := by
  let f (i : ℕ) := (1:ℂ) - (if i ∈ R then 1 else 0)
  have hf : ∑ i ∈ L, f i = (L.card:ℂ) - s := by
    have hi : L.filter (fun i => i ∈ R) = R := by
      ext i
      exact mem_filter.trans (and_iff_right_of_imp fun h => Y.H.filas h)
    simp only [f,sum_sub_distrib,← sum_filter,hi,sum_const,nsmul_eq_mul,mul_one,Y.H.nr]
  rw [localAccion,activaAccion,← hf,contrae (margenEnCero Y.H Y.ho)]
  refine sum_congr rfl fun a ha => ?_
  by_cases h : precioOrigen R C s a = 0
  · rw [Y.ho a ha,h,Complex.ofReal_zero,mul_zero]
  rcases precioNoCero h with ⟨i,hi,k,hk,rfl⟩ | ⟨i,hi,_,rfl⟩
  · have hr : k ∉ R := fun h => disjoint_left.mp Y.H.separa h hk
    have hn : i ≠ k := fun h => hr (h ▸ hi)
    norm_num [f,hi,hr,hn]
  · simp [f,hi]

theorem unoEnTubo (Y : DatosRama n s J p b B K r D L R C w) : (1:ℂ) ∈ tubo r :=
  ⟨1,⟨zero_le_one,le_rfl⟩,by
    rw [Complex.ofReal_one]
    exact Metric.mem_closedBall_self (mul_nonneg (by norm_num) Y.e.positiva.le)⟩

theorem admiteAtomo (hL : L ⊆ D) (n : ℕ) :
    atomos n L ⊆ fibrasFila (catalogo n D) L :=
  fun _ ha => mem_filter.mpr ⟨mem_union_left _ (conservaSub hL ha),(memAtomo.mp ha).1⟩

theorem faseAtomo (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (a : Finset ℕ) (ha : a ∈ atomos n L) :
    ((∑ i ∈ a, (Y.v i 1).re : ℝ) : ℂ) = ∑ i ∈ a, Y.v i 1 := by
  have hd := conservaSub hL ha
  have hp := admiteAtomo hL n ha
  have hh := extremoPesos h hw hL a hp
  rw [if_pos ha,Y.hcal a hp 1] at hh
  have hv : via n s₀ D a 1 = (masaPoisson n D a:ℂ) := by
    simp [via,ReinasCorrespondencia.recorrido,hd]
  rw [hv] at hh
  obtain ⟨u,hu⟩ := hw.dual
  have hn : masaPoisson n D a ≠ 0 := by rw [hu a hd]; exact (Real.exp_pos _).ne'
  rw [← Complex.re_sum]
  exact faseNula hn (fasePequena h (unoEnTubo Y) a hp) (by rw [hh,Complex.conj_ofReal])

theorem sumaCalibre (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D) :
    ((∑ i ∈ L, (Y.v i 1).re : ℝ) : ℂ) = ReinasCorrespondencia.sumaCampo L Y.v 1 := by
  have hm := (h.2.2 1 (unoEnTubo Y)).1
  rw [Complex.ofReal_sum,ReinasCorrespondencia.sumaCampo,contrae hm,contrae hm (fun i => Y.v i 1)]
  refine sum_congr rfl fun a ha => ?_
  by_cases h' : a ∈ atomos n L
  · rw [← Complex.ofReal_sum,faseAtomo h hw hL _ h']
  rw [extremoPesos h hw hL _ ha,if_neg h',mul_zero,mul_zero]

theorem margenFinal (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (i : ℕ) (hi : i ∈ L) : ∑ a ∈ atomos n L with i ∈ a, Y.x a 1 = 1 := by
  refine Eq.trans (sum_subset (filter_subset_filter (fun a => i ∈ a) (admiteAtomo hL n)) ?_)
    ((h.2.2 1 (unoEnTubo Y)).1 i hi)
  intro a ha hn
  rw [extremoPesos h hw hL _ (mem_filter.mp ha).1,
    if_neg (fun he => hn (mem_filter.mpr ⟨he,(mem_filter.mp ha).2⟩))]

theorem accionFinal (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D) :
    localAccion Y 1 = ∑ k, Y.x (enumera (atomos n L) k) 1 := by
  rw [localAccion,activaAccion]
  symm
  rw [← sum_image (f:=fun a => Y.x a 1) (enum_iny (atomos n L)).injOn,enum_im]
  refine sum_subset (admiteAtomo hL n) ?_
  intro a ha hn
  rw [extremoPesos h hw hL _ ha,if_neg hn]

theorem canonRama (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    {u : ℕ → ℝ} (hu : ∀ a ∈ atomos n D, masaPoisson n D a = Real.exp (∑ i ∈ a, u i)) :
    localAccion Y 1 - (L.card:ℂ) - ReinasCorrespondencia.sumaCampo L Y.v 1 =
      (ReinasTrayecto.valor n L:ℂ) + ((∑ i ∈ L, u i : ℝ) : ℂ) := by
  let v := fun i : Fin L.card => u (enumera L i) + (Y.v (enumera L i) 1).re
  have he (k : Ind n L) :
      Y.x (enumera (atomos n L) k) 1 = (Real.exp (ReinasMascara.lectura (inc n L) v k) : ℂ) := by
    let a := enumera (atomos n L) k
    have ha : a ∈ atomos n L := enum_mem _ _
    have hd := conservaSub hL ha
    have hv : via n s₀ D a 1 = (masaPoisson n D a : ℂ) := by
      simp [via,ReinasCorrespondencia.recorrido,hd]
    have hr : ReinasMascara.lectura (inc n L) v k = ∑ i ∈ a, (u i + (Y.v i 1).re) := by
      unfold a
      rw [← original n L k,sum_image (enum_iny L).injOn]
      rfl
    rw [hr,Y.hcal a (admiteAtomo hL n ha) 1,hv,hu a hd,sum_add_distrib,Real.exp_add,
      Complex.ofReal_mul]
    congr 1
    rw [Complex.ofReal_exp,faseAtomo h hw hL a ha]
  have hA : ReinasMascara.esAccion (inc n L) univ univ
      (ReinasMascara.canon (inc n L) univ univ v) := by
    refine ⟨v,fun j _ => ?_,rfl⟩
    have hi := margenFinal h hw hL _ (enum_mem L j)
    rw [← enum_filtro (atomos n L) (fun e => enumera L j ∈ e),sum_image (enum_iny _).injOn] at hi
    apply Complex.ofReal_injective
    simpa only [ReinasMascara.margen,Complex.ofReal_sum,Complex.ofReal_one,reduce_mem,he] using hi
  have hv : ReinasTrayecto.valor n L = ReinasMascara.canon (inc n L) univ univ v :=
    ReinasMascara.unicaAccion (fun _ _ => subset_univ _) (ReinasMascara.realiza hA) hA
  have hs : ∑ j, v j = (∑ i ∈ L, u i) + ∑ i ∈ L, (Y.v i 1).re := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ i ∈ univ.image (enumera L), (u i + (Y.v i 1).re) :=
        (sum_image (f:=fun i => u i + (Y.v i 1).re) (enum_iny L).injOn).symm
      _ = _ := by rw [enum_im]
  rw [accionFinal h hw hL,hv,ReinasMascara.canon,hs,card_univ,Fintype.card_fin,
    Complex.ofReal_sub,Complex.ofReal_sub,Complex.ofReal_add,sumaCalibre h hw hL,
    Complex.ofReal_natCast,Complex.ofReal_sum]
  simp only [he]
  ring

theorem normaliza (h : Listo Y A) (hw : PesosFila n s₀ D B) (hL : L ⊆ D)
    (hr : R = ejesF n L) (hc : C = ejesC n L)
    {u : ℕ → ℝ} (hu : ∀ a ∈ atomos n D, masaPoisson n D a = Real.exp (∑ i ∈ a, u i)) :
    punto Y = ((ReinasTrayecto.valor n L + baseTorres s - Real.log (detPoisson n L / 2) / 2 : ℝ) : ℂ)
      + lazos Y 1 + ((∑ i ∈ L, u i : ℝ) : ℂ) := by
  obtain ⟨c,hc'⟩ := logDeRama h hw
  rw [← extremo hc',potencial,accionCero,ceroLog hc',extremoLog h hw hL hr hc hc',
    logPlano,baseTorres,Complex.ofReal_sub,Complex.ofReal_add,Complex.ofReal_add,
    Complex.ofReal_natCast]
  simp only [Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
  linear_combination canonRama h hw hL hu

end
end ReinasRamas.Extremos
