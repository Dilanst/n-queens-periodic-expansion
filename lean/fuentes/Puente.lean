import Determinante
import Cuentas
import ExistenciaC2

/-! El teorema del proyecto dice lo mismo que el enunciado elemental de `Elemental.lean`. -/
namespace Puente
open Finset ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasPaso ReinasPuente
open Elemental (Linea toca masa vac)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
variable {n : ℕ}

/-- Etiqueta del proyecto para cada línea elemental. -/
def cod : Linea n → ℕ
  | .inl (.inl i) => i.val
  | .inl (.inr j) => n + j.val
  | .inr (.inl d) => (3*n + d.1).toNat
  | .inr (.inr a) => (4*n + 1 + a.1).toNat

theorem codMem (f : Linea n) : cod f ∈ raiz n := by
  rw [memRaiz]
  rcases f with (i | j) | (⟨d,hd⟩ | ⟨a,ha⟩)
  · simp only [cod]; omega
  · simp only [cod]; omega
  · rw [mem_Ioo] at hd; simp only [cod]; omega
  · rw [mem_Ico] at ha; simp only [cod]; omega

theorem codOblicua (o) : 2*n ≤ cod (n:=n) (.inr o) := by
  rcases o with ⟨d,hd⟩ | ⟨a,ha⟩
  · rw [mem_Ioo] at hd; simp only [cod]; omega
  · rw [mem_Ico] at ha; simp only [cod]; omega

theorem codEje (e) : cod (n:=n) (.inl e) < 2*n := by
  rcases e with i | j <;> simp only [cod] <;> omega

theorem codIny : Function.Injective (cod (n:=n)) := by
  intro f f' h
  rcases f with (i | j) | (⟨d,hd⟩ | ⟨a,ha⟩) <;> rcases f' with (i' | j') | (⟨d',hd'⟩ | ⟨a',ha'⟩) <;>
    (try have h1 := mem_Ioo.mp hd) <;> (try have h2 := mem_Ioo.mp hd') <;>
    (try have h3 := mem_Ico.mp ha) <;> (try have h4 := mem_Ico.mp ha') <;> simp only [cod] at h <;>
    first
    | (exfalso; omega)
    | (have : i = i' := Fin.ext (by omega)); rw [this]
    | (have : j = j' := Fin.ext (by omega)); rw [this]
    | (have : d = d' := by omega); subst this; rfl
    | (have : a = a' := by omega); subst this; rfl

theorem codTodo {l : ℕ} (hl : l ∈ raiz n) : ∃ f : Linea n, cod f = l := by
  rw [memRaiz] at hl
  by_cases h1 : l < n
  · exact ⟨.inl (.inl ⟨l,h1⟩),rfl⟩
  by_cases h2 : l < 2*n
  · exact ⟨.inl (.inr ⟨l-n,by omega⟩),by simp only [cod]; omega⟩
  by_cases h3 : l < 4*n
  · exact ⟨.inr (.inl ⟨(l:ℤ)-3*n,by rw [mem_Ioo]; omega⟩),by simp only [cod]; omega⟩
  · exact ⟨.inr (.inr ⟨(l:ℤ)-4*n-1,by rw [mem_Ico]; omega⟩),by simp only [cod]; omega⟩

theorem tocaIff (f : Linea n) (i j : Fin n) : toca f i j ↔ cod f ∈ cuatro i j := by
  simp only [cuatro,mem_insert,mem_singleton,ReinasEnergia.idD,ReinasEnergia.idA]
  rcases f with (r | c) | (⟨d,hd⟩ | ⟨a,ha⟩) <;>
    (try have h1 := mem_Ioo.mp hd) <;> (try have h2 := mem_Ico.mp ha) <;>
    simp only [toca,cod,Fin.ext_iff] <;> omega

theorem sumaAtomos (F : Finset ℕ → ℝ) : ∑ a : Ind n (raiz n), F (enumera (atomos n (raiz n)) a) =
    ∑ i : Fin n, ∑ j : Fin n, F (cuatro i j) + ∑ o, F {cod (n:=n) (.inr o)} := by
  have h0 : ∑ a : Ind n (raiz n), F (enumera (atomos n (raiz n)) a) = ∑ T ∈ atomos n (raiz n), F T := by
    rw [← sum_image (f := F) (s := univ) (g := enumera (atomos n (raiz n)))
      (fun x _ y _ h => enum_iny _ h),enum_im]
  have h1 : atomos n (raiz n) = (univ.image fun p : Fin n × Fin n => cuatro p.1 p.2) ∪
      (univ.image fun o => ({cod (n:=n) (.inr o)} : Finset ℕ)) := by
    ext T
    rw [memAtomo,mem_union,mem_image,mem_image]
    constructor
    · rintro ⟨hT,⟨i,j,rfl⟩ | ⟨k,hk,_,rfl⟩⟩
      · exact .inl ⟨(i,j),mem_univ _,rfl⟩
      · obtain ⟨f,rfl⟩ := codTodo (singleton_subset_iff.mp hT)
        rcases f with e | o
        · have := codEje e; omega
        · exact .inr ⟨o,mem_univ _,rfl⟩
    · rintro (⟨p,_,rfl⟩ | ⟨o,_,rfl⟩)
      · exact ⟨todaCelda _ _,.inl ⟨_,_,rfl⟩⟩
      · exact ⟨singleton_subset_iff.mpr (codMem _),.inr ⟨_,codOblicua o,(memRaiz.mp (codMem _)).1,rfl⟩⟩
  have h2 : Disjoint (univ.image fun p : Fin n × Fin n => cuatro p.1 p.2)
      (univ.image fun o => ({cod (n:=n) (.inr o)} : Finset ℕ)) := by
    rw [disjoint_left]
    intro T hT hU
    obtain ⟨p,_,rfl⟩ := mem_image.mp hT
    obtain ⟨o,_,h⟩ := mem_image.mp hU
    have : p.1.val ∈ cuatro p.1 p.2 := (filasOriginales _ _ _).mpr rfl
    rw [← h,mem_singleton] at this
    have := codOblicua o
    omega
  rw [h0,h1,sum_union h2,sum_image (fun _ _ _ _ e => ReinasFila.Fisico.fo_cuatroIny e),
    sum_image (fun _ _ _ _ e => Sum.inr_injective (codIny (singleton_injective e))),Fintype.sum_prod_type]

/-- Las masas del punto de Bethe elegido, leídas en casillas. -/
def pi (n : ℕ) (i j : Fin n) : ℝ := masaBethe n (raiz n) (cuatro i j)

theorem sumaClases (A B : ℝ → ℝ) (P : Finset ℕ → Prop) :
    ∑ a : Ind n (raiz n), (if P (enumera (atomos n (raiz n)) a) then
      (if (inc n (raiz n) a).card = 4 then A (puntoEscala n (raiz n) 1 a) else B (puntoEscala n (raiz n) 1 a))
        else 0) =
    ∑ i : Fin n, ∑ j : Fin n, (if P (cuatro i j) then A (pi n i j) else 0) +
      ∑ o, (if P {cod (n:=n) (.inr o)} then B (masaBethe n (raiz n) {cod (n:=n) (.inr o)}) else 0) := by
  let F := fun T : Finset ℕ => if P T then (if ∃ u v : Fin n, T = cuatro u v then A (masaBethe n (raiz n) T)
    else B (masaBethe n (raiz n) T)) else 0
  have h := sumaAtomos (n:=n) F
  have e (a : Ind n (raiz n)) : F (enumera (atomos n (raiz n)) a) =
      (if P (enumera (atomos n (raiz n)) a) then
      (if (inc n (raiz n) a).card = 4 then A (puntoEscala n (raiz n) 1 a)
        else B (puntoEscala n (raiz n) 1 a)) else 0) := by
    have hm : masaBethe n (raiz n) (enumera (atomos n (raiz n)) a) = puntoEscala n (raiz n) 1 a :=
      fp_pesoEnumera n (raiz n) _ a
    simp only [F,hm]
    rw [if_congr (soporte n (raiz n) a).2.2.symm rfl rfl]
  simp only [e] at h
  rw [h]
  congr 1
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [F,pi]
    rw [if_pos (⟨i,j,rfl⟩ : ∃ u v : Fin n, cuatro i j = cuatro u v)]
  · refine sum_congr rfl fun o _ => ?_
    simp only [F]
    rw [if_neg (?_ : ¬ ∃ u v : Fin n, {cod (n:=n) (.inr o)} = cuatro u v)]
    rintro ⟨u,v,h⟩
    have : u.val ∈ cuatro u v := (filasOriginales _ _ _).mpr rfl
    rw [← h,mem_singleton] at this
    have := codOblicua o
    omega

section Punto
variable (hq : ∃ q, EsPunto n (raiz n) 1 q)
include hq

theorem masaLinea (f : Linea n) : masa (pi n) f +
    (if 2*n ≤ cod f then masaBethe n (raiz n) {cod f} else 0) = 1 := by
  rw [← (bethePerfil hq).2.1 (cod f) (codMem f),sumaRaizX _ _ (codMem f)]
  congr 1
  unfold masa
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  exact if_congr (tocaIff f i j) rfl rfl

theorem vacPi (o) : vac (pi n) o = masaBethe n (raiz n) {cod (n:=n) (.inr o)} := by
  have := masaLinea hq (.inr o)
  rw [if_pos (codOblicua o)] at this
  unfold vac
  linarith

theorem ejesPi (e) : masa (pi n) (.inl e) = 1 := by
  have := masaLinea hq (.inl e)
  rwa [if_neg (by have := codEje e; omega),add_zero] at this

theorem cotasPi (i j : Fin n) : 0 < pi n i j ∧ pi n i j < 1/4 := by
  have hm : cuatro i j ∈ atomos n (raiz n) := memAtomo.mpr ⟨todaCelda _ _,.inl ⟨i,j,rfl⟩⟩
  refine ⟨(bethePerfil hq).1 _ hm,?_⟩
  obtain ⟨a,ha⟩ := enum_ex hm
  have h := (puntoElegido hq).rango a ((soporte n (raiz n) a).2.2.mpr ⟨i,j,ha⟩)
  have e : pi n i j = puntoEscala n (raiz n) 1 a := by
    unfold pi; rw [← ha]; exact fp_pesoEnumera n (raiz n) _ a
  rw [e]; linarith

theorem vacPos (o) : 0 < vac (pi n) o := by
  rw [vacPi hq]
  exact (bethePerfil hq).1 _ (memAtomo.mpr ⟨singleton_subset_iff.mpr (codMem _),
    .inr ⟨_,codOblicua o,(memRaiz.mp (codMem _)).1,rfl⟩⟩)

theorem maximoPi : Elemental.Maximo (pi n) ∧ ∀ q : Fin n → Fin n → ℝ, Elemental.Maximo q → q = pi n := by
  obtain ⟨w,hw⟩ := (bethePerfil hq).2.2
  refine Elemental.maximoUnico ⟨fun i j => ⟨(cotasPi hq i j).1.le,(cotasPi hq i j).2.le⟩,ejesPi hq,
    fun o => (vacPos hq o).le⟩ (cotasPi hq) (vacPos hq) (fun f => w (cod f)) ?_ ?_
  · intro i j
    have hm : cuatro i j ∈ atomos n (raiz n) := memAtomo.mpr ⟨todaCelda _ _,.inl ⟨i,j,rfl⟩⟩
    have h := hw _ hm
    rw [if_pos (cardCuatro i j)] at h
    have hp := cotasPi hq i j
    have l := congrArg Real.log h
    change Real.log (pi n i j * (1 - pi n i j)^3) = _ at l
    rw [Real.log_exp,Real.log_mul hp.1.ne' (by have : 0 < 1 - pi n i j := by linarith [hp.2]
                                               positivity),Real.log_pow] at l
    push_cast at l
    rw [l,Elemental.abreLee]
    unfold cuatro
    rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_singleton]; omega),sum_singleton]
    simp only [cod,ReinasEnergia.idD,ReinasEnergia.idA]
    rw [show (3*(n:ℤ) + ((i:ℤ)-j)).toNat = 2*n+(n+i.val-j.val) by omega,
      show (4*(n:ℤ) + 1 + ((i:ℤ)+j)).toNat = 4*n+(i.val+j.val+1) by omega]
    ring
  · intro o
    have h := hw _ (memAtomo.mpr ⟨singleton_subset_iff.mpr (codMem (n:=n) (.inr o)),
      .inr ⟨_,codOblicua o,(memRaiz.mp (codMem _)).1,rfl⟩⟩)
    rw [if_neg (by rw [card_singleton]; decide),sum_singleton,← vacPi hq] at h
    rw [h,Real.log_exp]

theorem determinantePi (hn : 0 < n) : detEscala n (1/(n:ℝ)) = Elemental.pdet (Elemental.S (pi n)) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  rw [← Elemental.pdetS hn (cotasPi hq) (vacPos hq)]
  let e : Linea n ≃ Fin (raiz n).card := Equiv.ofBijective (fun f => (raiz n).equivFin ⟨cod f,codMem f⟩) (by
    constructor
    · intro f f' h
      exact codIny (Subtype.mk.inj ((raiz n).equivFin.injective h))
    · intro k
      obtain ⟨f,hf⟩ := codTodo ((raiz n).equivFin.symm k).2
      exact ⟨f,by simp only [hf]; exact Equiv.apply_symm_apply _ _⟩)
  have he (f : Linea n) : enumera (raiz n) (e f) = cod f := by
    simp [enumera,e]
  unfold detEscala
  rw [← Matrix.det_submatrix_equiv_self e]
  congr 1
  ext f f'
  rw [Matrix.submatrix_apply,Matrix.of_apply,Matrix.add_apply,Matrix.of_apply,corregida]
  have hx (f : Linea n) : polar n (raiz n) (e f) = Elemental.xi f := by
    unfold polar
    rw [he]
    rcases f with (i | j) | o
    · simp [cod,Elemental.xi]
    · have : n + j.val < 2*n := by omega
      simp [cod,Elemental.xi,this]
    · have := codOblicua o
      rw [if_neg (by omega),if_neg (by omega)]; rfl
  rw [hx,hx,polarRaiz,Elemental.xiDos]
  congr 1
  have hf : familiaRaiz n (1/(n:ℝ)) = puntoEscala n (raiz n) 1 := by
    unfold familiaRaiz; rw [mul_one_div_cancel hn']
  unfold cruce
  rw [sum_filter]
  have h := sumaClases (n:=n) (fun x => x*(1-x)/(1-4*x)) (fun x => x) (fun T => cod f ∈ T ∧ cod f' ∈ T)
  simp only [reduce_mem,he,respuestaEscala,hf,mul_one_div_cancel hn',mul_one,one_mul]
  refine (Eq.trans (sum_congr rfl fun a _ => ?_) h).trans ?_
  · congr
  rw [add_comm]
  unfold Elemental.S
  rw [Matrix.of_apply]
  congr 1
  · by_cases hh : f = f'
    · subst hh
      rw [if_pos rfl]
      rcases f with e' | o
      · refine sum_eq_zero fun o _ => if_neg ?_
        rw [mem_singleton]
        have := codEje e'; have := codOblicua o
        omega
      · rw [sum_eq_single o]
        · rw [if_pos ⟨mem_singleton_self _,mem_singleton_self _⟩]; exact (vacPi hq o).symm
        · intro o' _ ho
          rw [if_neg]
          rintro ⟨a,_⟩
          exact ho (Sum.inr_injective (codIny (mem_singleton.mp a))).symm
        · intro h; exact (h (mem_univ _)).elim
    · rw [if_neg hh]
      refine sum_eq_zero fun o _ => if_neg ?_
      rintro ⟨a,b⟩
      exact hh (codIny ((mem_singleton.mp a).trans (mem_singleton.mp b).symm))
  · refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    have t := tocaIff f i j
    have t' := tocaIff f' i j
    by_cases a : toca f i j
    · by_cases b : toca f' i j
      · rw [if_pos ⟨t.mp a,t'.mp b⟩,if_pos a,if_pos b,one_mul,mul_one]; rfl
      · rw [if_neg fun h => b (t'.mpr h.2),if_neg b,mul_zero]
    · rw [if_neg fun h => a (t.mpr h.1),if_neg a,zero_mul,zero_mul]

/-- El predictor del proyecto es ℓ_n en el maximizador de la entropía. -/
theorem predictorPi (hn : 0 < n) : predictorCanonico n = Elemental.ell n (pi n) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  have hf : familiaRaiz n (1/(n:ℝ)) = puntoEscala n (raiz n) 1 := by
    unfold familiaRaiz; rw [mul_one_div_cancel hn']
  have e1 : entropiaEscala n (1/(n:ℝ)) = Elemental.H (pi n) := by
    have h := sumaClases (n:=n) (fun x => -x*Real.log x + 3*(1-x)*Real.log (1-x))
      (fun x => -x*Real.log x) (fun _ => True)
    simp only [if_true] at h
    unfold entropiaEscala tresLineas
    simp only [hf,mul_one_div_cancel hn',one_mul,if_neg (one_div_ne_zero hn'),div_one]
    rw [h]
    unfold Elemental.H
    have k : ∑ o, -masaBethe n (raiz n) {cod (n:=n) (.inr o)} *
        Real.log (masaBethe n (raiz n) {cod (n:=n) (.inr o)}) =
        -∑ o, vac (pi n) o * Real.log (vac (pi n) o) := by
      rw [← sum_neg_distrib]
      exact sum_congr rfl fun o _ => by rw [vacPi hq]; ring
    rw [k]; exact (sub_eq_add_neg _ _).symm
  have e2 : (n:ℝ)^2 * localEscala n (1/(n:ℝ)) = Elemental.Lcorr (pi n) := by
    have h := sumaClases (n:=n) (fun x => Real.log (1-4*x) - 4*Real.log (1-x)) (fun _ => 0) (fun _ => True)
    simp only [if_true,sum_const_zero,add_zero] at h
    unfold localEscala
    simp only [hf,mul_one_div_cancel hn',one_mul,mul_one]
    rw [h]
    unfold Elemental.Lcorr
    field_simp
    ring
  unfold predictorCanonico
  rw [e1,e2,determinantePi hq hn]
  unfold Elemental.ell
  ring

end Punto

/-- Desde un tamaño existe el punto de Bethe de la raíz: el valor por defecto no interviene. -/
theorem hayPunto : ∃ N, ∀ n ≥ N, 0 < n ∧ ∃ q, EsPunto n (raiz n) 1 q := by
  obtain ⟨r,hr,N,h⟩ := ReinasTramo.existeEscala
  obtain ⟨M,hM⟩ := exists_nat_gt (1/r)
  refine ⟨max N (M+1),fun n hn => ?_⟩
  have h1 : N ≤ n := (le_max_left _ _).trans hn
  have h2 : M+1 ≤ n := (le_max_right _ _).trans hn
  have hp : 0 < n := by omega
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  refine ⟨hp,?_⟩
  have := h n h1 hp (1/n) (by
    rw [abs_of_pos (by positivity),div_lt_comm₀ hp' hr]
    exact hM.trans (by exact_mod_cast (show M < n by omega)))
  rwa [mul_one_div_cancel hp'.ne'] at this

/-- El teorema del artículo en forma elemental, sin hipótesis. -/
theorem final : Elemental.Enunciado := by
  obtain ⟨N₀,hN₀⟩ := hayPunto
  obtain ⟨N₁,hN₁⟩ := Filter.eventually_atTop.mp ReinasMetas.identidadCanonica
  obtain ⟨c,d,h⟩ := ReinasExistenciaC2.existencia
  have traduce (p : (n : ℕ) → Fin n → Fin n → ℝ) (hp : ∃ N, ∀ n ≥ N, Elemental.Maximo (p n)) (x y : ℝ) :
      ConcluyeDos predictorFis x y ↔ (∃ N, ∀ n ≥ N, 0 < ReinasExistencia.Q n) ∧ ∀ ε > 0, ∃ N, ∀ n ≥ N,
      |Real.log (Elemental.cuenta n) - (Elemental.ell n (p n) + x/n + y/n^2)| ≤ ε/(n:ℝ)^2 := by
    obtain ⟨N₂,hN₂⟩ := hp
    have paso (n : ℕ) (hn : max (max N₀ N₁) N₂ ≤ n) : (0:ℝ) < (n:ℝ)^2 ∧
        (n:ℝ)^2 * (Real.log (Elemental.cuenta n) - (Elemental.ell n (p n) + x/n + y/n^2)) =
        (n:ℝ)^2 * (ReinasAnaliticas.residuoLog ReinasExistencia.Q predictorFis n - x/n) - y := by
      have a0 := hN₀ n ((le_max_left _ _).trans ((le_max_left _ _).trans hn))
      have a1 := hN₁ n ((le_max_right _ _).trans ((le_max_left _ _).trans hn))
      have a2 := (maximoPi a0.2).2 _ (hN₂ n ((le_max_right _ _).trans hn))
      have hp' : (0:ℝ) < n := by exact_mod_cast a0.1
      refine ⟨by positivity,?_⟩
      rw [ReinasAnaliticas.residuoLog,a1,predictorPi a0.2 a0.1,mismaCuenta,a2]
      field_simp
      ring
    refine and_congr_right fun _ => ?_
    rw [Metric.tendsto_atTop]
    constructor
    · intro t ε hε
      obtain ⟨N,hN⟩ := t ε hε
      refine ⟨max N (max (max N₀ N₁) N₂),fun n hn => ?_⟩
      have b := hN n ((le_max_left _ _).trans hn)
      obtain ⟨c0,c1⟩ := paso n ((le_max_right _ _).trans hn)
      rw [Real.dist_eq,← c1,abs_mul,abs_of_pos c0] at b
      rw [le_div_iff₀ c0,mul_comm]
      exact b.le
    · intro t ε hε
      obtain ⟨N,hN⟩ := t (ε/2) (by linarith)
      refine ⟨max N (max (max N₀ N₁) N₂),fun n hn => ?_⟩
      have b := hN n ((le_max_left _ _).trans hn)
      obtain ⟨c0,c1⟩ := paso n ((le_max_right _ _).trans hn)
      rw [Real.dist_eq,← c1,abs_mul,abs_of_pos c0]
      rw [le_div_iff₀ c0,mul_comm] at b
      linarith
  refine ⟨?_,⟨N₀,fun n hn => ⟨pi n,maximoPi (hN₀ n hn).2⟩⟩,(c,d),?_,?_⟩
  · obtain ⟨N,hN⟩ := h.1
    exact ⟨N,fun n hn => by have := hN n hn; rw [mismaCuenta] at this; exact_mod_cast this⟩
  · intro p hp
    exact ((traduce p hp c d).mp h).2
  · intro x hx
    have hp : ∃ N, ∀ n ≥ N, Elemental.Maximo (pi n) := ⟨N₀,fun n hn => (maximoPi (hN₀ n hn).2).1⟩
    have := (traduce pi hp x.1 x.2).mpr ⟨h.1,hx pi hp⟩
    exact Prod.ext (ReinasExistenciaC2.unicos this h).1 (ReinasExistenciaC2.unicos this h).2

end
end Puente
#print axioms Puente.final
#print axioms Puente.predictorPi
#print Elemental.Enunciado
