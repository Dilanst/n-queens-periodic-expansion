import ReinasTramo.Perfil
namespace ReinasTramo
open Finset ReinasPuente ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEquilibrio ReinasEstabilidad ReinasEnergia ReinasMomentos ReinasNewton
noncomputable section
open scoped Classical
set_option maxHeartbeats 2400000
variable {n : ℕ}
theorem divisorPos (hn : 0 < n) (i : Indice n) : 0 < divisorT i := by
  cases i <;> simp [divisorT,hn]

theorem valorSobre (hn : 0 < n) (x : Tabla n) (T : Finset ℕ) (hT : T ∈ atomos n (raiz n)) :
    pesoT hn (fun i => Real.exp (levanta x i)) T = valorX x T := by
  rcases (memAtomo.mp hT).2 with ⟨i,j,rfl⟩|⟨l,hl,hl',rfl⟩
  · rw [pesoT,indiceCelda,valorCelda hn]
    rfl
  · by_cases hd : l < 4*n
    · let k : Fin (2*n) := ⟨l-2*n,by omega⟩
      have hk : 2*n + k.val = l := by dsimp [k]; omega
      rw [← hk,pesoT,indiceD,valorX,sum_singleton,potXD]
      simp [levanta,divisorT]
    · let k : Fin (2*n) := ⟨l-4*n,by omega⟩
      have hk : 4*n + k.val = l := by dsimp [k]; omega
      rw [← hk,pesoT,indiceA,valorX,sum_singleton,potXA]
      simp [levanta,divisorT]

theorem margenSobre (hn : 0 < n) {x : Tabla n} (hx : Exacta x)
    (g : Indice n → ℝ) (hg : SumasCero (fun i => Real.exp (levanta x i) - g i))
    (l : ℕ) (hl : l ∈ raiz n) :
    (∑ T ∈ (atomos n (raiz n)).filter (fun T => l ∈ T), pesoT hn g T) = 1 := by
  have z := margenNulo hn _ hg l hl
  have f : pesoT hn (fun i => Real.exp (levanta x i) - g i) = fun T =>
      pesoT hn (fun i => Real.exp (levanta x i)) T - pesoT hn g T := by
    funext T
    simp only [pesoT,sub_div]
  rw [f,sum_sub_distrib] at z
  refine (sub_eq_zero.mp z).symm.trans (Eq.trans ?_ (margenExacta hn x hx l hl))
  exact sum_congr rfl (fun T hT => valorSobre hn x T (mem_filter.mp hT).1)

abbrev claveT (hn : 0 < n) (a : Ind n (raiz n)) :=
  indiceT hn (enumera (atomos n (raiz n)) a)

theorem tipoSobre (hn : 0 < n) (a : Ind n (raiz n)) :
    (divisorT (claveT hn a) = if (inc n (raiz n) a).card = 4 then (n:ℝ) else 1) ∧
    (factorCelda (claveT hn a) = if (inc n (raiz n) a).card = 4 then 1 else 0) := by
  rcases fq_tipo n (raiz n) a with ⟨h,i,j,e,_⟩|⟨h,l,e,_,hl,hl'⟩
  · simp [claveT,e,h,indiceCelda,divisorT,factorCelda]
  · by_cases hd : l < 4*n
    · let k : Fin (2*n) := ⟨l-2*n,by omega⟩
      have hk : 2*n + k.val = l := by dsimp [k]; omega
      rw [← hk] at e
      simp [claveT,e,h,indiceD,divisorT,factorCelda]
    · let k : Fin (2*n) := ⟨l-4*n,by omega⟩
      have hk : 4*n + k.val = l := by dsimp [k]; omega
      rw [← hk] at e
      simp [claveT,e,h,indiceA,divisorT,factorCelda]

theorem puntoSobre (hn : 0 < n) {x : Tabla n} (hx : Exacta x)
    {t : ℝ} (ht : |t| ≤ radioT bajo alto)
    {v : Indice n → ℝ} (hv : perfilMovido (levanta x) t
      (giroRaiz (levanta x) v) (giroMasa (levanta x) v))
    (hpos : ∀ i, 0 < masaNueva (levanta x) (giroMasa (levanta x) v) i)
    (hb : ∀ i, masaNueva (levanta x) (giroMasa (levanta x) v) i ≤ 2*alto) :
    EsPunto n (raiz n) ((n:ℝ)*t) (fun a =>
      pesoT hn (masaNueva (levanta x) (giroMasa (levanta x) v)) (enumera (atomos n (raiz n)) a)) := by
  let g := masaNueva (levanta x) (giroMasa (levanta x) v)
  have he : levanta x + giroRaiz (levanta x) v ∈ espacioNewton n :=
    (espacioNewton n).add_mem (raizTabla hx).1 hv.1
  obtain ⟨y,hy⟩ := (memEspacioNewton _).mp he
  have hp : 0 < (n:ℝ) := by positivity
  refine ⟨fun a => div_pos (hpos _) (divisorPos hn _),?_,?_,
    fun j => potencialX y (enumera (raiz n) j),?_⟩
  · intro j _
    have e := margenSobre hn hx g (cambioLineas hn hx v).2.2 _ (enum_mem (raiz n) j)
    rw [fp_sumaFiltro] at e
    simpa only [g,reduce_mem] using e
  · intro a ha
    change 4*((n:ℝ)*t)*(g (claveT hn a) / divisorT (claveT hn a)) < 1
    rw [(tipoSobre hn a).1,if_pos ha,show 4*((n:ℝ)*t)*(g (claveT hn a) / n) =
      4*(t*g (claveT hn a)) by field_simp; ring]
    have hm := (mul_le_mul ((le_abs_self t).trans ht) (hb (claveT hn a)) (hpos _).le
      ((abs_nonneg _).trans ht))
    have hr := (bolaCerrada bajoPos altoPos).1
    have h1 : 1 ≤ amplificaC bajo alto := by
      have h₁ := altoPos
      have h₂ := bajoPos
      unfold amplificaC
      exact le_add_of_nonneg_right (by unfold tasa; positivity)
    have hs := (le_mul_of_one_le_left hr.le h1).trans radioMedio
    have hu := altoPos
    have heq : radioT bajo alto * (2*alto) = radioC bajo alto / 50 := by
      unfold radioT
      field_simp
      ring
    rw [heq] at hm
    change t*g (claveT hn a) ≤ _ at hm
    linarith only [hs,hm]
  · intro a
    rw [← valorEnumX,← valorSobre hn y _ (enum_mem _ _)]
    let i := claveT hn a
    have hu : g i * (1 - t*factorCelda i*g i)^3 = Real.exp (levanta y i) := by
      rw [hy]
      exact hv.2.2 i
    change (if (inc n (raiz n) a).card = 4 then g i / divisorT i *
      (1 - (n:ℝ)*t*(g i / divisorT i))^3 else g i / divisorT i) =
      Real.exp (levanta y i) / divisorT i
    rw [← hu]
    unfold i
    rw [(tipoSobre hn a).1,(tipoSobre hn a).2]
    split_ifs <;> field_simp <;> ring

theorem puntoComunReal (hn : 0 < n) {x : Tabla n} (hx : Exacta x)
    {t : ℝ} (ht : |t| ≤ radioT bajo alto)
    {v : Indice n → ℂ} (hvb : bolaC (radioC bajo alto) v)
    (hvc : CampoC (levanta x) t v) :
    EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t) ∧
    ∀ a, masaC (levanta x) v (claveT hn a) =
        ((divisorT (claveT hn a) * familiaRaiz n t a:ℝ) : ℂ) := by
  let y := levanta x
  have ht' : ‖(t:ℂ)‖ ≤ radioT bajo alto := by simpa only [Complex.norm_real,Real.norm_eq_abs] using ht
  obtain ⟨w,⟨hw,hf,hu⟩,_⟩ := discoFisico hn hx ht
  have hfix := (realFijo hn y w t (radioC bajo alto)).mpr
    ⟨hw,(pasoEquiv _ _ _).mpr hf.2.2⟩
  have hve : v = (fun i => (w i : ℂ)) :=
    (picardC hn hx ht').1.unique
      ⟨hvb,(campoFijoC hn hx _ _).mp hvc⟩ hfix
  let g := masaNueva y (giroMasa y w)
  have hp (i : Indice n) : 0 < g i := (hu i).2.2
  have hreal (i : Indice n) : masaC y v i = (g i : ℂ) := by
    rw [hve]
    simp only [g,masaC,realProyC hn,masaNueva,giroMasa,Pi.sub_apply,Complex.ofReal_mul,
      Complex.ofReal_add,Complex.ofReal_one,Complex.ofReal_sub]
  have hb (i : Indice n) : g i ≤ 2*alto := by
    have e := (bandaCampos hn hx v hvb i).2.2
    change ‖masaC y v i‖ ≤ _ at e
    rwa [hreal,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hp i)] at e
  have hq := puntoSobre hn hx ht hf hp hb
  have hsel : EsPunto n (raiz n) ((n:ℝ)*t) (familiaRaiz n t) := puntoElegido ⟨_,hq⟩
  refine ⟨hsel,?_⟩
  intro a
  change masaC y v (claveT hn a) = _
  rw [hreal,puntoUnico hsel hq]
  change (g (claveT hn a) : ℂ) =
    ((divisorT (claveT hn a) * (g (claveT hn a) / divisorT (claveT hn a)) : ℝ) : ℂ)
  rw [mul_div_cancel₀ _ (divisorPos hn _).ne']

end
end ReinasTramo

