import ReinasC2Catalogo.Enlace
import ReinasC2Respuesta.Choques

/-! Reducción de los perfiles mixtos y del enlace largo de dos extremos axiales. -/
namespace ReinasC2Catalogo.Enlace
open Finset ReinasCoste ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma letra
open ReinasUnion ReinasNexos ReinasComponentes
open ReinasRamas ReinasRefina ReinasDiscos ReinasMetas.Exterior
open ReinasOperador hiding Linea
open ReinasCierreDos.Productos hiding sitio base
open ReinasC2Paso.Ensamble (Perfil indice matrizRama polSitios Vivas Admitida izq der
  Coinciden nudosEn pesoDiagrama)
open ReinasC2Paso ReinasC2Avance ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Radios.Firma (amplitud)
open ReinasMascara (cuatro)
open ReinasC2Respuesta ReinasC2Respuesta.Red Raiz
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 3500

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def cubre (e : At) (v : Ind n L) : ℂ :=
  if v.val ∈ soporte n e then 1 else 0

def vacante (k : ℕ) (v : Ind n L) : ℂ :=
  ∑ e ∈ activos n D L, if Fuente.cuenta R e = 0 then amplitud Y k e * cubre e v else 0

theorem margen (k : ℕ) (v : Ind n L) :
    (∑ e ∈ activos n D L, amplitud Y k e * cubre e v) = 0 := by
  rcases v with ⟨v,hv⟩
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hv
  simp only [cubre,ReinasMetas.Exterior.pertenece,mul_ite,mul_zero,mul_one]
  exact Compresion.margen Y a ha k

theorem entrada (k : ℕ) (v u : Ind n L) :
    bloque Y k v u =
    ∑ e ∈ activos n D L, amplitud Y k e * (cubre e v * cubre e u) := by
  simp only [bloque,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Red.arista,Red.relacion]
  by_cases h : v.val = u.val
  · have he := Subtype.ext h
    subst u
    have hd (e : At) : cubre e v * cubre e v = cubre e v := by unfold cubre; split <;> simp
    simp [hd,margen]
  refine sum_congr rfl fun e _ => ?_
  by_cases hv : v.val ∈ soporte n e <;> simp [h,cubre,hv]

include Y in
theorem totalEje {e : At} (he : e ∈ activos n D L) (a : Bool) :
    (∑ v : Ind n L, cubre e v * U n L R C v a) =
      if Fuente.cuenta R e = 1 then 1 else 0 := by
  have hv (v : Ind n L) :
      cubre e v * U n L R C v a = if Puesto R C e a v then (1:ℂ) else 0 := by
    by_cases h : v.val ∈ soporte n e <;> simp [Puesto,Red.U,cubre,h]
  simp only [hv]
  by_cases h : Fuente.cuenta R e = 1
  · obtain ⟨v,hh⟩ := unicoPuesto Y he h a
    simp [hh,h]
  simp [h,vacioPuesto Y he h]

theorem ejeDerecho (k : ℕ) (v : Ind n L) (a : Bool) :
    (bloque Y k * U n L R C) v a = -vacante Y k v := by
  rw [eq_neg_iff_add_eq_zero,← margen Y k v]
  simp only [Matrix.mul_apply,entrada,sum_mul,mul_assoc]
  rw [sum_comm,vacante,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  rw [← mul_sum,← mul_sum,totalEje Y he]
  have hh : Fuente.cuenta R e ≤ 1 := (Y.H.ejes e he).2
  rcases (show Fuente.cuenta R e = 0 ∨ Fuente.cuenta R e = 1 by omega) with h|h <;> simp [h]

theorem ejeIzquierdo (k : ℕ) (a : Bool) (v : Ind n L) :
    ((U n L R C).transpose * bloque Y k) a v = -vacante Y k v := by
  rw [← ejeDerecho Y k v a,Matrix.mul_apply,Matrix.mul_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.transpose_apply,mul_comm,entrada,entrada]
  apply congrArg (· * U n L R C j a)
  exact sum_congr rfl fun e _ => by rw [mul_comm (cubre e j)]

def axial (n : ℕ) (L R C : Finset ℕ) (v : Ind n L) : ℂ :=
  U n L R C v true + U n L R C v false

theorem derecha (k : ℕ) (v u : Ind n L) :
    (bloque Y k * campo n s L R C) v u = -vacante Y k v * axial n L R C u / (2*(s:ℂ)) := by
  rw [rangoDos Y,← Matrix.mul_assoc,← Matrix.mul_assoc]
  rw [Matrix.mul_apply,Fintype.sum_bool]
  simp only [Matrix.mul_apply (N:=Red.nucleo s),Fintype.sum_bool,ejeDerecho]
  simp [Red.nucleo,axial]
  have hs := Red.positivo Y
  field_simp
  ring

theorem izquierda (k : ℕ) (v u : Ind n L) :
    (campo n s L R C * bloque Y k) v u = -vacante Y k u * axial n L R C v / (2*(s:ℂ)) := by
  rw [rangoDos Y,Matrix.mul_assoc,Matrix.mul_assoc,Matrix.mul_apply,Fintype.sum_bool]
  simp only [Matrix.mul_apply (M:=Red.nucleo s),Fintype.sum_bool,ejeIzquierdo]
  simp [Red.nucleo,axial]
  have hs := Red.positivo Y
  field_simp
  ring

theorem mixtoD (k : ℕ) (v u : Ind n L) :
    cortoP Y k (false,true) v u =
      PowerSeries.C ℂ (vacante Y k v * axial n L R C u / (2*(s:ℂ))) * PowerSeries.X := by
  simp only [cortoP,puntaT,puntaF,one_mul,media,Matrix.mul_smul,← map_mul,Matrix.smul_apply,
    smul_eq_mul]
  change -(PowerSeries.X : Aux) * PowerSeries.C ℂ ((bloque Y k * campo n s L R C) v u) = _
  simp only [derecha,neg_mul,neg_div,map_neg]
  ring

theorem mixtoI (k : ℕ) (v u : Ind n L) :
    cortoP Y k (true,false) v u =
      PowerSeries.C ℂ (vacante Y k u * axial n L R C v / (2*(s:ℂ))) * PowerSeries.X := by
  simp only [cortoP,puntaT,puntaF,mul_one,media,Matrix.smul_mul,← map_mul,Matrix.smul_apply,
    smul_eq_mul]
  change -(PowerSeries.X : Aux) * PowerSeries.C ℂ ((campo n s L R C * bloque Y k) v u) = _
  simp only [izquierda,neg_mul,neg_div,map_neg]
  ring

include Y in
theorem puestoSolo {e : At} (he : e ∈ activos n D L) (hc : Fuente.cuenta R e = 0) :
    ∃ v : Ind n L, ∀ j : Ind n L, j.val ∈ soporte n e ↔ j = v := by
  obtain ⟨x,hx⟩ := card_eq_one.mp (Margenes.sola Y he hc)
  have hl : e ⊆ L := (mem_filter.mp he).2
  have hm : x ∈ L := hl (by rw [hx]; exact mem_singleton_self _)
  refine ⟨⟨nombre n x,(pertenece n x L).mpr hm⟩,?_⟩
  intro j
  rw [Subtype.ext_iff]
  change j.val ∈ soporte n e ↔ j.val = nombre n x
  rw [hx]
  simp [ReinasMetas.Exterior.soporte]

theorem vacanteEn (k : ℕ) {e : At} (he : e ∈ activos n D L)
    (hc : Fuente.cuenta R e = 0) (v : Ind n L) (hv : v.val ∈ soporte n e) :
    vacante Y k v = amplitud Y k e := by
  rw [vacante,sum_eq_single_of_mem e he]
  · simp [hc,cubre,hv]
  intro z hz hn
  by_cases h : Fuente.cuenta R z = 0
  · have hnv : v.val ∉ soporte n z := by
      intro ht
      obtain ⟨a,ha,heq⟩ := mem_image.mp hv
      obtain ⟨c,hc',heq'⟩ := mem_image.mp ht
      have heq'' := ReinasMetas.Exterior.inyectivo n (heq.trans heq'.symm)
      subst c
      obtain ⟨x,hx⟩ := card_eq_one.mp (Margenes.sola Y he hc)
      obtain ⟨y,hy⟩ := card_eq_one.mp (Margenes.sola Y hz h)
      rw [hx,mem_singleton] at ha
      rw [hy,mem_singleton] at hc'
      exact hn (by rw [hy,hx,← ha,← hc'])
    simp [cubre,hnv]
  simp [h]

theorem producto (k i : ℕ) :
    (∑ v : Ind n L, vacante Y k v * vacante Y i v) = Compresion.peso Y 0 k i := by
  rw [Choques.vacantes]
  have hv (v : Ind n L) : vacante Y k v * vacante Y i v =
      ∑ e ∈ activos n D L,
        (if Fuente.cuenta R e = 0 then amplitud Y k e * cubre e v else 0) * vacante Y i v := by
    rw [vacante,sum_mul]
  simp only [hv]
  rw [sum_comm]
  refine sum_congr rfl fun e he => ?_
  by_cases hc : Fuente.cuenta R e = 0
  · obtain ⟨v,hv⟩ := puestoSolo Y he hc
    rw [sum_eq_single_of_mem v (mem_univ _)]
    · rw [vacanteEn Y i he hc v ((hv v).mpr rfl)]
      simp [cubre,hv,hc]
    intro j _ hj
    simp [cubre,hv,hj]
  simp [hc]

theorem dobleCampo (k i : ℕ) (v u : Ind n L) :
    ((campo n s L R C * bloque Y k) * (bloque Y i * campo n s L R C)) v u =
      Compresion.peso Y 0 k i * (axial n L R C v * axial n L R C u / (4*(s:ℂ)^2)) := by
  rw [Matrix.mul_apply,← producto,sum_mul]
  refine sum_congr rfl fun j _ => ?_
  rw [izquierda,derecha]
  have hs := Red.positivo Y
  field_simp
  ring

theorem axialDoble (k i : ℕ) (v u : Ind n L) :
    (campo n s L R C * (bloque Y k * bloque Y i + bloque Y i * bloque Y k) *
      campo n s L R C) v u =
    Compresion.peso Y 0 k i * (axial n L R C v * axial n L R C u / (2*(s:ℂ)^2)) := by
  let H := campo n s L R C
  have hm : H * (bloque Y k * bloque Y i + bloque Y i * bloque Y k) * H =
      H * bloque Y k * (bloque Y i * H) + H * bloque Y i * (bloque Y k * H) := by
    simp only [mul_add,add_mul,Matrix.mul_assoc]
  have hp : Compresion.peso Y 0 i k = Compresion.peso Y 0 k i := by
    rw [← producto,← producto]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  unfold H at hm
  rw [hm,Matrix.add_apply,dobleCampo,dobleCampo,hp]
  have hs := Red.positivo Y
  field_simp
  ring

theorem largoAxial (k i : ℕ) (v u : Ind n L) :
    largoP Y k i (true,true) v u =
    -(PowerSeries.C ℂ (Compresion.peso Y 0 k i *
      (axial n L R C v * axial n L R C u / (2*(s:ℂ)^2))) * PowerSeries.X^2) := by
  rw [sinInterior Y k i (true,true) (by decide)]
  simp only [puntaT,media,Matrix.smul_mul,Matrix.mul_smul,
    ← map_mul,← map_add,Matrix.neg_apply,Matrix.smul_apply,smul_eq_mul]
  change -(-(PowerSeries.X : Aux) * (-(PowerSeries.X : Aux) *
    PowerSeries.C ℂ ((campo n s L R C *
      (bloque Y k * bloque Y i + bloque Y i * bloque Y k) * campo n s L R C) v u))) = _
  rw [axialDoble]
  ring

theorem vacanteNula (k : ℕ) (v : Ind n L) {a : Bool}
    (hv : v.val ∈ soporte n (eje R C a)) : vacante Y k v = 0 := by
  refine sum_eq_zero fun e he => ?_
  by_cases h : Fuente.cuenta R e = 0
  · have hn : v.val ∉ soporte n e :=
      fun hu => vacioPuesto Y he (by omega) a v ⟨hu,hv⟩
    simp [cubre,hn]
  simp [h]

theorem sinExtremos (k : ℕ) : cortoP Y k (false,false) = levanta (bloque Y k) := by
  simp only [cortoP,puntaF,media,mul_one,one_mul]

def par (k i : ℕ) := bloque Y k * bloque Y i + bloque Y i * bloque Y k

theorem largoI (k i : ℕ) :
    largoP Y k i (true,false) =
      (PowerSeries.X : Aux) • levanta (campo n s L R C * par Y k i) := by
  rw [sinInterior Y k i (true,false) (by decide)]
  simp only [puntaF,puntaT,media,par,map_mul,map_add,Matrix.smul_mul,
    mul_one,neg_smul,neg_mul,neg_neg]

theorem largoD (k i : ℕ) :
    largoP Y k i (false,true) =
      (PowerSeries.X : Aux) • levanta (par Y k i * campo n s L R C) := by
  rw [sinInterior Y k i (false,true) (by decide)]
  simp only [puntaF,puntaT,media,par,map_mul,map_add,Matrix.mul_smul,
    one_mul,neg_smul,mul_neg,neg_neg]

theorem centro (k i : ℕ) (v u : Ind n L) :
    (bloque Y k * campo n s L R C * bloque Y i) v u =
      vacante Y k v * vacante Y i u / (s:ℂ) := by
  rw [rangoDos Y,← Matrix.mul_assoc,← Matrix.mul_assoc,
    Matrix.mul_assoc _ (U n L R C).transpose,Matrix.mul_apply,Fintype.sum_bool]
  simp only [Matrix.mul_apply (N:=Red.nucleo s),Fintype.sum_bool,ejeDerecho,ejeIzquierdo]
  simp [Red.nucleo]
  have hs := Red.positivo Y
  field_simp
  ring

theorem largoLibre (k i : ℕ) :
    largoP Y k i (false,false) =
      -levanta (par Y k i) + (PowerSeries.X : Aux) •
        levanta (bloque Y k * campo n s L R C * bloque Y i +
          bloque Y i * campo n s L R C * bloque Y k) := by
  simp only [largoP,puntaF,one_mul,mul_one,base0,puntaT,mul_add,add_mul,
    Matrix.mul_smul,Matrix.smul_mul,neg_smul,neg_mul,mul_neg,media,
    par,map_add,map_mul,smul_add]
  abel

end
end ReinasC2Catalogo.Enlace
