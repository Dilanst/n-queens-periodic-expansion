import ReinasCorrespondencia.Hijas

namespace ReinasCorrespondencia
open Finset ReinasInserta ReinasExtraccion ReinasRecorte ReinasOperador
noncomputable section
open scoped Classical
set_option maxHeartbeats 3300000

variable {U X Y : Atomos} {L R C D e : Finset ℕ} {s t j N : ℕ}
  {w : Finset ℕ → ℂ → ℂ}

/-- Cuenta de ejes antes de reescalar. -/
theorem planaDelPadre (H : FondoAxial U L R C s) (hw : OrigenPlano U L R C s w)
    (hd : D ⊆ L) {h : ℕ} (hr : (R ∩ D).card = s-h) (hc : (C ∩ D).card = s-h) :
    Plana U D w s h := by
  obtain ⟨P,_,hp,hv⟩ := planoInterior H hd hr hc
  exact ⟨_,P,fun a ha => hw a (mem_filter.mpr ⟨(mem_filter.mp ha).1,
    (mem_filter.mp ha).2.trans hd⟩),hp,hv⟩

/-- Con la misma familia w del padre, la primera extracción ya ha
consumido un eje de cada tipo. El denominador sigue siendo s. -/
theorem cocienteSinCambio (H : FondoAxial U L R C s) (hw : OrigenPlano U L R C s w)
    (hj : j ∈ R) (he : e ∈ ramaFila U L j) (hy : cabe U (L \ e) Y) :
    Zfila U (libre (L \ e) Y) (fun a => w a 0) / particionMascara U w (L \ e) 0 =
      ((fondo s (1+cuentaFila R Y) / fondo s 1 : ℝ) : ℂ) := by
  have hc := fondoHija H hj he
  have hp := planaDelPadre H hw sdiff_subset hc.nr hc.nc
  obtain ⟨hr,hh,_⟩ := ejesSobreSeleccion hc (seleccionCabe hy)
  have hd : libre (L \ e) Y ⊆ L \ e := sdiff_subset
  rw [inter_assoc,inter_eq_right.mpr hd,cuentaReducida hy] at hr hh
  have hb := planaDelPadre H hw (hd.trans sdiff_subset)
    (h:=1+cuentaFila R Y) (by omega) (by omega)
  rw [particionMascara,particionPlana hp,particionPlana hb,← Complex.ofReal_div,
    div_div_div_cancel_right₀ (Real.exp_pos _).ne']

/-- Cambio constante de unidades por fila. En una hoja con t índices
supervivientes se toma q=s/t, no se altera el precio de una vacante. -/
def recalibra (R : Finset ℕ) (q : ℝ) (w : Finset ℕ → ℂ → ℂ) :=
  fun e z => (q:ℂ)^(e ∩ R).card * w e z

theorem cuentaTotal (hx : X ∈ familiaFila U D) (R : Finset ℕ) :
    cuentaFila R X = (R ∩ D).card := by
  have hb : X.biUnion id = D := by
    ext k
    rw [mem_biUnion]
    constructor
    · rintro ⟨e,he,hk⟩
      exact (mem_filter.mp ((enFamilia.mp hx).1 he)).2 hk
    · intro hk
      obtain ⟨e,⟨he,hk'⟩,_⟩ := (enFamilia.mp hx).2 k hk
      exact ⟨e,he,hk'⟩
  rw [cuentaSeleccion (seleccionCabe (show cabe U D X from ⟨X,hx,Subset.rfl⟩)),hb,inter_comm]

theorem particionRecalibrada (U : Atomos) (w : Finset ℕ → ℂ → ℂ)
    (D R : Finset ℕ) (q : ℝ) (z : ℂ) :
    particionMascara U (recalibra R q w) D z =
      (q:ℂ)^(R ∩ D).card * particionMascara U w D z := by
  unfold particionMascara Zfila recalibra
  rw [mul_sum]
  apply sum_congr rfl
  intro X hx
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,← cuentaTotal hx R]
  rfl

theorem desfaseRecalibrado (U : Atomos) (w : Finset ℕ → ℂ → ℂ)
    (D R : Finset ℕ) {q : ℝ} (hq : q ≠ 0) (P : ℂ → ℂ) :
    desfase (particionMascara U (recalibra R q w) D) P =
      desfase (particionMascara U w D) P := by
  funext z
  have hq' : (q:ℂ) ≠ 0 := by exact_mod_cast hq
  rw [ReinasRecorte.desfase,ReinasRecorte.desfase,particionRecalibrada,particionRecalibrada,
    mul_div_mul_left _ _ (pow_ne_zero _ hq')]

theorem precioRecalibrado (hr : Disjoint R C) (hs : 0 < s) (t : ℕ) (a : Finset ℕ) :
    ((s:ℝ)/t)^(a ∩ R).card * precioOrigen R C s a = precioOrigen R C t a := by
  unfold precioOrigen
  by_cases hp : parOrigen R C a
  · rw [if_pos hp,if_pos hp]
    obtain ⟨i,hi,j,hj,rfl⟩ := hp
    have hn : j ∉ R := fun h => disjoint_left.mp hr h hj
    rw [insert_inter_of_mem hi,singleton_inter_of_not_mem hn]
    have hs' : (s:ℝ) ≠ 0 := by positivity
    rw [show (insert i (∅ : Finset ℕ)).card = 1 by simp,pow_one,div_eq_mul_inv,
      mul_right_comm,mul_inv_cancel₀ hs',one_mul]
  · rw [if_neg hp,if_neg hp]
    by_cases hv : vacOrigen R C a
    · rw [if_pos hv]
      obtain ⟨v,hn,_,rfl⟩ := hv
      simp [singleton_inter_of_not_mem hn]
    · rw [if_neg hv,mul_zero]

theorem origenRecalibrado (hr : Disjoint R C) (hs : 0 < s) (t : ℕ)
    (hd : D ⊆ L) (hw : OrigenPlano U L R C s w) :
    OrigenPlano U D R C t (recalibra R (s/t) w) := by
  intro a ha
  have hl : a ∈ fibrasFila U L :=
    mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.trans hd⟩
  rw [recalibra,hw a hl,← Complex.ofReal_pow,← Complex.ofReal_mul,precioRecalibrado hr hs]

/-- Para desarrollar en el origen una submáscara se cambia sólo la unidad
de cada fila. No se presupone una serie de Taylor ni un logaritmo para
la submáscara. El potencial puede conservarse porque se resta su valor en 0. -/
theorem extraccionDescendiente (H : FondoAxial U L R C s)
    (hd : D ⊆ L) (hf : FondoAxial U D (R ∩ D) (C ∩ D) t)
    (hs : 0 < s) (ht : 0 < t) (h0 : OrigenPlano U L R C s w)
    {P : ℂ → ℂ} (hp : AnalyticAt ℂ P 0) (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0)
    (hv : ∀ e ∈ U, e.Nonempty) (r : ℝ) (a : ℕ) :
    ((2*r)^(a+1)) • coefGermen (desfase (particionMascara U w D) P) a =
      valorTorres (palabraFisica U D (recalibra R (s/t) w) P (cuentaFila R) r a) t := by
  have ho := origenRecalibrado H.separa hs t hd h0
  have hn := origenNoNulo hf (origenReducido ho)
  have hq : (s:ℝ)/t ≠ 0 := by positivity
  rw [← desfaseRecalibrado U w D R hq P]
  refine extraccionFisica hp ?_ hv hn (planosReducidos hf ho (a+1)) r a (by omega)
  intro e he
  exact analyticAt_const.mul (hw e he)

theorem extraccionHija (H : FondoAxial U L R C s)
    (hj : j ∈ R) (he : e ∈ ramaFila U L j)
    (hs : 1 < s) (h0 : OrigenPlano U L R C s w)
    {P : ℂ → ℂ} (hp : AnalyticAt ℂ P 0) (hw : ∀ a ∈ U, AnalyticAt ℂ (w a) 0)
    (hv : ∀ a ∈ U, a.Nonempty) (r : ℝ) (a : ℕ) :
    ((2*r)^(a+1)) • coefGermen (desfase (particionMascara U w (L \ e)) P) a =
      valorTorres (palabraFisica U (L \ e)
        (recalibra R ((s:ℝ)/(↑(s-1 : ℕ):ℝ)) w) P (cuentaFila R) r a) (s-1) :=
  extraccionDescendiente H sdiff_subset (fondoHija H hj he) (by omega) (by omega) h0 hp hw hv r a

/-- Para el padre no hace falta cambiar las unidades. -/
theorem extraccionPadre (H : FondoAxial U L R C s) (h0 : OrigenPlano U L R C s w)
    {P : ℂ → ℂ} (hp : AnalyticAt ℂ P 0) (hw : ∀ e ∈ U, AnalyticAt ℂ (w e) 0)
    (hv : ∀ e ∈ U, e.Nonempty) (r : ℝ) (a : ℕ) :
    ((2*r)^(a+1)) • coefGermen (desfase (particionMascara U w L) P) a =
      valorTorres (palabraFisica U L w P (cuentaFila R) r a) s :=
  extraccionFisica hp hw hv (origenNoNulo H h0) (planos H h0 (a+1)) r a (by omega)

end
end ReinasCorrespondencia
