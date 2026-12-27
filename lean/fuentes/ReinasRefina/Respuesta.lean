import ReinasRefina.Areas

namespace ReinasRefina
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos ReinasTaylor
open ReinasMetas.Malla
open scoped Classical
noncomputable section
open MeasureTheory
set_option maxHeartbeats 400000
variable {n m : ℕ}

/-- Se mantiene el valor de los extremos y se asigna cero fuera de
cada intervalo. Las dos copias oblicuas tienen la misma área. -/
def areaHoja (P : Perfil) (x : Linea) :=
  if Dom x.1 x.2 then
    if x.1.val = 0 then filaC (perfilPot P 2) x.2
    else if x.1.val = 1 then columnaC (perfilPot P 2) x.2
    else if x.1.val < 4 then diferenciaC (perfilPot P 2) x.2
    else sumaC (perfilPot P 2) x.2
  else 0

def funcionRespuesta (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio) (x y : Linea) :=
  N.J x y * areaHoja P y

theorem formaAreaHoja {P : Perfil} (hp : Fisico P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin 6, ∃ (a b : ℝ) (f : ℝ → ℝ),
      a ≤ b ∧ Cero a b B f ∧ (∀ t, Dom i t ↔ t ∈ Set.Icc a b) ∧
        ∀ t, areaHoja P (i,t) = if t ∈ Set.Icc a b then f t else 0 := by
  obtain ⟨B,hb,hr,hc,hd,hs⟩ := regularAreas hp
  refine ⟨B,hb,?_⟩
  intro i
  fin_cases i
  · refine ⟨0,1,_,zero_le_one,hr,?_,?_⟩ <;> intro t <;> norm_num [areaHoja,Dom]
  · refine ⟨0,1,_,zero_le_one,hc,?_,?_⟩ <;> intro t <;> norm_num [areaHoja,Dom]
  · refine ⟨-1,1,_,by norm_num,hd,?_,?_⟩ <;> intro t <;> norm_num [areaHoja,Dom]
  · refine ⟨-1,1,_,by norm_num,hd,?_,?_⟩ <;> intro t <;> norm_num [areaHoja,Dom,geo3val]
  · refine ⟨0,2,_,by norm_num,hs,?_,?_⟩ <;> intro t <;> norm_num [areaHoja,Dom,geo4val]
  · refine ⟨0,2,_,by norm_num,hs,?_,?_⟩ <;> intro t <;> norm_num [areaHoja,Dom,geo5val]

theorem controlesAreaHoja {P : Perfil} (hp : Fisico P) :
    ∃ B : ℝ, 0 ≤ B ∧ (∀ x : Linea, |areaHoja P x| ≤ B) ∧
      ∀ (i : Fin 6) (t s : ℝ), Dom i t → Dom i s →
        |areaHoja P (i,s) - areaHoja P (i,t)| ≤ B*|s-t| := by
  obtain ⟨B,hb,h⟩ := formaAreaHoja hp
  refine ⟨B,hb,?_,?_⟩
  · rintro ⟨i,t⟩
    obtain ⟨a,b,f,_,hf,_,he⟩ := h i
    rw [he]
    split
    · exact hf.2.1 _ (by assumption)
    · rw [abs_zero]; exact hb
  · intro i t s ht hs
    obtain ⟨a,b,f,_,hf,hd,he⟩ := h i
    have ht' := (hd t).mp ht
    have hs' := (hd s).mp hs
    rw [he,he,if_pos hs',if_pos ht']
    exact hf.2.2 _ ht' _ hs'

theorem cotaAreaHoja {P : Perfil} (hp : Fisico P) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ x : Linea, |areaHoja P x| ≤ B := by
  obtain ⟨B,hb,h,_⟩ := controlesAreaHoja hp
  exact ⟨B,hb,h⟩

theorem medibleAreaHoja {P : Perfil} (hp : Fisico P) : Measurable (areaHoja P) := by
  obtain ⟨B,_,h⟩ := formaAreaHoja hp
  have e : Measurable (fun y : ℝ × Fin 6 => areaHoja P (y.2,y.1)) := by
    apply measurable_from_prod_countable
    intro i
    obtain ⟨a,b,f,hab,hf,_,he⟩ := h i
    obtain ⟨g,hg,hg'⟩ := ReinasL2.extensionMedible hab ⟨B,hf⟩
    have e' : (fun t => areaHoja P (i,t)) = (Set.Icc a b).indicator g := by
      funext t
      by_cases ht : t ∈ Set.Icc a b
      · rw [he,if_pos ht,Set.indicator_of_mem ht,hg' t ht]
      · rw [he,if_neg ht,Set.indicator_of_not_mem ht]
    change Measurable (fun t => areaHoja P (i,t))
    rw [e']
    exact hg.indicator measurableSet_Icc
  have hs : Measurable (fun x : Linea => (x.2,x.1)) := measurable_snd.prodMk measurable_fst
  exact e.comp hs

theorem integrableRespuesta {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) (x : Linea) : Integrable (funcionRespuesta P N x) tab := by
  obtain ⟨hp,hH,hc,hq,hK⟩ := hN
  obtain ⟨_,_,_,d⟩ := datosFisicos hp
  have sec : Secciones N ReinasL2.Representa := by
    unfold Secciones
    rw [hH,hc,hq,hK]
    exact ⟨d.resta,d.fila,d.accion⟩
  obtain ⟨B,_,h⟩ := cotaAreaHoja hp
  have hm : AEStronglyMeasurable (areaHoja P) tab := (medibleAreaHoja hp).aestronglyMeasurable
  letI : IsFiniteMeasure tab := ReinasL2.finita
  have m : MemLp (areaHoja P) 2 tab := MemLp.of_bound hm B (Eventually.of_forall fun y => by
    rw [Real.norm_eq_abs]; exact h y)
  exact (ReinasL2.integralClase ((ReinasGanancia.caras N sec).2.2.1 x)
    (ReinasL2.representaClase m)).1

/-- Se obtienen las cotas absolutas sobre el dominio compacto a partir
del módulo y de los treinta y seis valores en la coordenada cero. -/
theorem cotaCorreccionDominio {N : Nucleo Linea ReinasL2.Espacio} {C : ℝ}
    (h : ModuloRegular N C) :
    ∃ R : ℝ, 0 ≤ R ∧ ∀ x y : Linea, Dom x.1 x.2 → Dom y.1 y.2 →
      |ReinasOperador.correccion N x y| ≤ R := by
  let f := fun ij : Fin 6 × Fin 6 => |ReinasOperador.correccion N (ij.1,0) (ij.2,0)|
  obtain ⟨A,hA⟩ := (Set.finite_range f).bddAbove
  have h₀ (i : Fin 6) : Dom i 0 := by unfold Dom; split_ifs <;> norm_num
  have ht (i : Fin 6) (t : ℝ) (he : Dom i t) : |t-0| ≤ 2 := by
    rw [abs_le]
    unfold Dom at he
    split_ifs at he <;> obtain ⟨a,b⟩ := he <;> constructor <;> linarith
  have hc := h.1
  refine ⟨C*(2+2)+|A|,by positivity,?_⟩
  rintro ⟨i,t⟩ ⟨j,s⟩ hi hj
  have e := (h.2 i j 0 t 0 s (h₀ i) hi (h₀ j) hj).trans
    (mul_le_mul_of_nonneg_left (add_le_add (ht i t hi) (ht j s hj)) hc)
  have g : f (i,j) ≤ A := hA (show f (i,j) ∈ Set.range f from ⟨(i,j),rfl⟩)
  have hh := abs_sub_le (ReinasOperador.correccion N (i,t) (j,s))
    (ReinasOperador.correccion N (i,0) (j,0)) 0
  rw [sub_zero,sub_zero] at hh
  exact hh.trans (add_le_add e (g.trans (le_abs_self _)))

theorem regularRespuesta {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : nucleoFisicoJ P N) :
    ∃ L B : ℝ, 0 ≤ L ∧ 0 ≤ B ∧ ∀ x : Linea, Dom x.1 x.2 →
      Integrable (funcionRespuesta P N x) tab ∧
      PorDominio (bordesH x) (fun j t => funcionRespuesta P N x (j,t)) L ∧
      ∀ y, |funcionRespuesta P N x y| ≤ B := by
  obtain ⟨A,ha,hA,hLip⟩ := controlesAreaHoja hN.choose
  obtain ⟨M,hM⟩ := controlH hN.choose
  obtain ⟨C,hC⟩ := moduloRegular hN
  obtain ⟨R,hr,hR⟩ := cotaCorreccionDominio hC
  have he : N.H = Hfis P := hN.choose_spec.1
  have hc := hC.1
  have hm := hM.1
  let T := R+C+M
  have ht : 0 ≤ T := by unfold T; positivity
  refine ⟨2*T*A,T*A,by positivity,by positivity,?_⟩
  rintro ⟨i,z⟩ hx
  have hJ (j : Fin 6) (t : ℝ) (hy : Dom j t) : |N.J (i,z) (j,t)| ≤ T := by
    have e := hR (i,z) (j,t) hx hy
    unfold ReinasOperador.correccion at e
    rw [he,abs_le] at e
    have f := abs_le.mp (hM.2.1 (i,z) (j,t))
    unfold T
    rw [abs_le]
    constructor <;> linarith only [e.1,e.2,f.1,f.2,hc]
  refine ⟨integrableRespuesta hN _,?_,?_⟩
  · intro j a b hab dom libre
    have hH := hM.2.2 (i,z) j a b hab ((bordes (i,z) j).2 a b hab libre)
    have ca : Cero a b A (fun t => areaHoja P (j,t)) :=
      ⟨ha,fun t _ => hA _,fun s hs t ht => hLip _ _ _ (dom s hs) (dom t ht)⟩
    have cj : Cero a b T (fun t => N.J (i,z) (j,t)) := by
      refine ⟨ht,fun t hh => hJ j t (dom t hh),?_⟩
      intro s hs t hu
      have e := hC.2 i j z z s t hx hx (dom s hs) (dom t hu)
      unfold ReinasOperador.correccion at e
      rw [he,sub_self,abs_zero,zero_add,abs_le] at e
      have f := abs_le.mp (hH.2.2 s hs t hu)
      have v := mul_nonneg hr (abs_nonneg (t-s))
      unfold T
      rw [abs_le]
      constructor <;> linarith only [e.1,e.2,f.1,f.2,v]
    have hprod := productoSuave (p:=0) cj ca
    simp only [zero_add,pow_one] at hprod
    exact hprod.2.2
  · rintro ⟨j,t⟩
    by_cases hy : Dom j t
    · rw [funcionRespuesta,abs_mul]
      exact mul_le_mul (hJ _ _ hy) (hA _) (abs_nonneg _) ht
    · have hz : areaHoja P (j,t) = 0 := by rw [areaHoja]; exact if_neg hy
      rw [funcionRespuesta,hz,mul_zero,abs_zero]
      positivity

end
end ReinasRefina
