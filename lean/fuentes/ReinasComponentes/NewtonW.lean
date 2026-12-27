import ReinasComponentes.Fisica
namespace ReinasComponentes
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000

variable {N G a g s J n : ℕ} {K r : ℝ} {A B : Dos} {Y Z : Serie2}
  {U : Atomos} {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}


open PowerSeries

def salto : ℕ → (ℕ → ℂ) → ℕ → ℂ
  | 0, f, h => f h
  | j+1, f, h => salto j f (h+1) - salto j f h

theorem saltoResta (j : ℕ) (f q : ℕ → ℂ) (h : ℕ) :
    salto j (fun t => f t - q t) h = salto j f h - salto j q h := by
  induction j generalizing h with
  | zero => rfl
  | succ j ih => simp only [salto,ih]; ring

theorem saltoProducto (j : ℕ) (f : ℕ → ℂ) (h : ℕ) :
    salto (j+1) (fun t => (t:ℂ)*f t) h =
    (h:ℂ)*salto (j+1) f h + ((j:ℂ)+1)*salto j f (h+1) := by
  induction j generalizing h with
  | zero => simp only [salto,Nat.cast_add,Nat.cast_zero,Nat.cast_one]; ring
  | succ j ih =>
    rw [salto,ih,ih]
    simp only [salto,Nat.cast_add,Nat.cast_one]
    ring

theorem saltoSerie (F : Formal) (d j h : ℕ) :
    salto j (fun t => (leeW d (F*inversoVW^t):ℂ)) h =
    (leeW d (F*inversoVW^h*(inversoVW-1)^j):ℂ) := by
  induction j generalizing h with
  | zero => rw [salto,pow_zero,mul_one]
  | succ j ih =>
    rw [salto,ih,ih,← Complex.ofReal_sub,← ReinasMarca.leeResta]
    apply congrArg (fun q : Formal => (leeW d q:ℂ))
    rw [pow_succ,pow_succ (inversoVW-1)]
    ring

theorem saltoAnula (F : Formal) (d j h b : ℕ) (hf : (X:Formal)^b ∣ F)
    (hj : d < b+j) :
    salto j (fun t => (leeW d (F*inversoVW^t):ℂ)) h = 0 := by
  have hi : (X:Formal) ∣ inversoVW-1 := X_dvd_iff.mpr (by
    rw [map_sub,map_one,inversoVW,map_mul,invInicial,invInicial,one_mul,sub_self])
  have he : (X:Formal)^(b+j) ∣ F*inversoVW^h*(inversoVW-1)^j := by
    rw [pow_add]
    exact mul_dvd_mul (dvd_mul_of_dvd_left hf _) (pow_dvd_pow_of_dvd hi _)
  rw [saltoSerie,leeW,X_pow_dvd_iff.mp he _ hj,wick_cero,Complex.ofReal_zero]

theorem nuloSin (g j h : ℕ) (hj : 2*g < j) :
    salto j (fun t => brutoW t g) h = 0 := by
  exact saltoAnula (expFis accionVW) (2*g) j h 0 (by simp) (by omega)

def diferenciaW (t g : ℕ) : ℂ := (ReinasOperador.marca momento t g:ℂ) - brutoW t g
def fuenteCorta := expFis accionVW * (centroVW*inversoVW - 1)

theorem diferenciaCero (h : ℕ) : diferenciaW h 0 = 0 := by
  rw [diferenciaW,ReinasOperador.marca,momentoInicial,brutoInicial,Complex.ofReal_one,sub_self]

theorem saltoMomento (g j h : ℕ) (hj : 2*g < j) :
    salto j (fun t => (momento t g:ℂ)) h = 0 := by
  have he (t : ℕ) : integrando t =
      expFis accionVW * centroVW * inversoVW * inversoVW^t := by
    rw [integrando,pow_succ']; ring
  simp only [momento,he]
  exact saltoAnula _ (2*g) j h 0 (by simp) (by omega)

/-- La resta física se hace antes de tomar diferencias. El factor
    centroVW*inversoVW-1 lleva ya una potencia de la variable de Wick. -/
theorem contactoMenosFondo (g t : ℕ) :
    diferenciaW t (g+1) =
      (leeW (2*(g+1)) (fuenteCorta*inversoVW^t):ℂ) - (t:ℂ)*(momento t g:ℂ) := by
  have he : fuenteCorta*inversoVW^t =
      integrando t - expFis accionVW*inversoVW^t := by
    rw [fuenteCorta,integrando,pow_succ]; ring
  rw [he,ReinasMarca.leeResta,diferenciaW,ReinasOperador.marca,brutoW]
  simp only [momento,Complex.ofReal_sub,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

theorem nuloMarca (g j h : ℕ) (hj : 2*(g+1) ≤ j) :
    salto j (fun t => diferenciaW t (g+1)) h = 0 := by
  have hf : (X:Formal)^1 ∣ fuenteCorta := by
    rw [pow_one,X_dvd_iff,fuenteCorta]
    simp only [map_mul,map_sub,inversoVW,invInicial,centroVW,eje,
      map_add,map_one,constantCoeff_X,zero_mul,add_zero,one_mul,sub_self,mul_zero]
  simp only [contactoMenosFondo]
  rw [saltoResta,saltoAnula fuenteCorta (2*(g+1)) j h 1 hf (by omega)]
  cases j with
  | zero => omega
  | succ j =>
    rw [saltoProducto,saltoMomento g (j+1) h (by omega),
      saltoMomento g j (h+1) (by omega),mul_zero,mul_zero,add_zero,sub_zero]

theorem pasoNewton (u : ℕ → ℂ) (h : ℕ) :
    (∑ i ∈ range (h+2), ((h+1).choose i:ℂ)*u i) =
    ∑ i ∈ range (h+1), (h.choose i:ℂ)*(u i + u (i+1)) := by
  rw [sum_range_succ',Nat.choose_zero_right,Nat.cast_one,one_mul]
  simp_rw [Nat.choose_succ_succ,Nat.cast_add,add_mul,mul_add]
  rw [sum_add_distrib,sum_add_distrib]
  have e : (∑ i ∈ range (h+1), (h.choose (i+1):ℂ)*u (i+1)) + u 0 =
      ∑ i ∈ range (h+1), (h.choose i:ℂ)*u i := by
    have e1 := sum_range_succ' (fun i => (h.choose i:ℂ)*u i) (h+1)
    rw [Nat.choose_zero_right,Nat.cast_one,one_mul] at e1
    rw [← e1,sum_range_succ (fun i => (h.choose i:ℂ)*u i) (h+1),
      Nat.choose_succ_self,Nat.cast_zero,zero_mul,add_zero]
  rw [add_assoc,e,add_comm]

theorem reconstruye (f : ℕ → ℂ) (h b : ℕ) :
    f (b+h) = ∑ j ∈ range (h+1), (h.choose j:ℂ)*salto j f b := by
  induction h generalizing b with
  | zero => simp [salto]
  | succ h ih =>
    rw [pasoNewton (fun j => salto j f b),show b+(h+1)=b+1+h by omega,ih]
    refine sum_congr rfl fun j _ => ?_
    simp only [salto]
    ring

theorem recortaNewton (f : ℕ → ℂ) (h D : ℕ)
    (hc : ∀ j, D ≤ j → salto j f 0 = 0) :
    f h = ∑ j ∈ range D, (h.choose j:ℂ)*salto j f 0 := by
  have e := reconstruye f h 0
  rw [zero_add] at e
  rw [e]
  rcases le_total (h+1) D with hd|hd
  · refine sum_subset (range_mono hd) ?_
    intro i hi hx
    rw [mem_range] at hx
    rw [Nat.choose_eq_zero_of_lt (by omega : h < i),Nat.cast_zero,zero_mul]
  · symm
    refine sum_subset (range_mono hd) ?_
    intro i hi hx
    rw [mem_range] at hx
    rw [hc i (by omega),mul_zero]

def transformada (b : Serie2) (a j : ℕ) :=
  ∑ h ∈ range (a+1), (h.choose j:ℂ) * b a h

def ensamble (b : Serie2) (f : ℕ → ℂ) (D a : ℕ) :=
  ∑ j ∈ range (min (a+1) D), salto j f 0 * transformada b a j

theorem porNewton (b : Serie2) (f : ℕ → ℂ) (D a : ℕ)
    (hc : ∀ j, D ≤ j → salto j f 0 = 0) :
    (∑ h ∈ range (a+1), f h * b a h) = ensamble b f D a := by
  unfold ensamble transformada
  simp only [mul_sum]
  rw [sum_comm (s:=range (min (a+1) D))]
  refine sum_congr rfl fun h hh => ?_
  have hc' : f h = ∑ j ∈ range (min (a+1) D), (h.choose j:ℂ)*salto j f 0 := by
    rw [recortaNewton f h D hc]
    symm
    refine sum_subset (range_mono (min_le_right _ _)) ?_
    intro i hi hx
    rw [mem_range] at hh hi hx
    rw [Nat.choose_eq_zero_of_lt (by omega : h < i),Nat.cast_zero,zero_mul]
  rw [hc',sum_mul]
  refine sum_congr rfl fun j _ => ?_
  ring

theorem sinNewton (b : Serie2) (a g : ℕ) :
    fondoW b a g = ensamble b (fun h => brutoW h g) (2*g+1) a :=
  porNewton b _ _ _ (fun j hj => nuloSin g j 0 hj)

theorem marcaNewton (b : Serie2) (a g : ℕ) :
    marcaWick b a g = ensamble b (fun h => diferenciaW h g) (2*g) a := by
  cases g with
  | zero => simp [marcaCero,ensamble]
  | succ g =>
    rw [marcaWick,conContacto,fondoW,← sum_sub_distrib]
    simp only [← sub_mul]
    exact porNewton b (fun h => diferenciaW h (g+1)) _ _ (fun j hj => nuloMarca g j 0 hj)

/-- El j-ésimo momento factorial se puede leer directamente en cada
    soporte físico. No hay que formar una segunda tabla con marca. -/
theorem enSoportes (H : FondoAxial U L R C s) (hp : AnalyticAt ℂ P 0)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (r : ℝ) (k j : ℕ) :
    transformada (bruta U L x P (cuentaFila R) r) k j =
      ∑ Y ∈ U.powerset, if cabe U L Y then
        ((cuentaFila R Y).choose j:ℂ) * (((2*r)^k) • jet (pieza P x Y) k) else 0 := by
  unfold transformada bruta
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun Y hy => ?_
  by_cases hc : cabe U L Y
  · rw [if_pos hc]
    by_cases hk : cuentaFila R Y ≤ k
    · rw [sum_eq_single_of_mem (cuentaFila R Y) (mem_range.mpr (Nat.lt_succ_of_le hk)),
        if_pos ⟨hc,rfl⟩]
      intro i _ hi
      rw [if_neg (fun h => hi h.2.symm),mul_zero]
    · have hlt := (lt_of_not_ge hk).trans_le (cuentaPar H (seleccionCabe hc)).2
      rw [anulaPieza hp (fun e he => hx e (mem_powerset.mp hy he)) k hlt]
      simp
  · simp [hc]

theorem marcaUno (b : Serie2) (a : ℕ) :
    marcaWick b a 1 = diferenciaW 0 1 * transformada b a 0 +
      (diferenciaW 1 1 - diferenciaW 0 1) * transformada b a 1 := by
  rw [marcaNewton]
  cases a with
  | zero => simp [ensamble,salto,transformada]
  | succ a =>
    rw [ensamble,min_eq_right (by omega : 2*1 ≤ a+1+1)]
    simp [Finset.sum_range_succ,salto]
end
end ReinasComponentes
