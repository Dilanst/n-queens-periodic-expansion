import ReinasPuente.TablasXMeta
import ReinasPuente.Lineas
import ReinasContinuacion.FisicoB3

namespace ReinasPuente
open Finset ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara
open ReinasEnergia ReinasEstabilidad ReinasExistencia ReinasPaso ReinasGanancia
open ReinasConjunto ReinasEquilibrio
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000
variable {n : ℕ}

/-- El factor de escala 1/n se carga en la fila. Así no altera las
vacantes y figura una sola vez en cada casilla. -/
def potencialX (x : Tabla n) (l : ℕ) : ℝ :=
  if h : l < n then x.r ⟨l,h⟩ - Real.log n
  else if h : l < 2*n then x.c ⟨l-n,by omega⟩
  else if h : l < 4*n then x.d ⟨l-2*n,by omega⟩
  else if h : l < 6*n then x.a ⟨l-4*n,by omega⟩ else 0

theorem potXR (x : Tabla n) (i : Fin n) :
    potencialX x i = x.r i - Real.log n := by
  rw [potencialX,dif_pos i.isLt]

theorem potXC (x : Tabla n) (j : Fin n) :
    potencialX x (n+j.val) = x.c j := by
  rw [potencialX,dif_neg (by omega),dif_pos (by omega)]
  exact congrArg x.c (Fin.ext (by dsimp; omega))

theorem potXD (x : Tabla n) (k : Fin (2*n)) :
    potencialX x (2*n+k.val) = x.d k := by
  rw [potencialX,dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
  exact congrArg x.d (Fin.ext (by dsimp; omega))

theorem potXA (x : Tabla n) (k : Fin (2*n)) :
    potencialX x (4*n+k.val) = x.a k := by
  rw [potencialX,dif_neg (by omega),dif_neg (by omega),dif_neg (by omega),dif_pos (by omega)]
  exact congrArg x.a (Fin.ext (by dsimp; omega))

def valorX (x : Tabla n) (T : Finset ℕ) : ℝ :=
  Real.exp (∑ l ∈ T, potencialX x l)

theorem valorCelda (hn : 0 < n) (x : Tabla n) (i j : Fin n) :
    valorX x (cuatro i j) = p x i j / n := by
  unfold valorX cuatro
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_insert,mem_singleton]; omega),
    sum_insert (by simp only [mem_singleton]; omega),sum_singleton,
    potXR,potXC,potXD,potXA]
  have he : x.r i - Real.log n + (x.c j + (x.d (idD i j) + x.a (idA i j))) =
      ReinasEquilibrio.z x i j - Real.log n := by unfold ReinasEquilibrio.z; ring
  rw [he,Real.exp_sub,Real.exp_log (by positivity : 0 < (n:ℝ))]
  rfl

/-- Cambio de suma en el soporte del átomo y en la enumeración de las
líneas. Conserva también las líneas oblicuas con vacante unitaria. -/
theorem valorEnumX (x : Tabla n) (t : Ind n (raiz n)) :
    valorX x (enumera (atomos n (raiz n)) t) =
      Real.exp (ReinasMascara.lectura (inc n (raiz n)) (fun i => potencialX x (enumera (raiz n) i)) t) := by
  let S := enumera (atomos n (raiz n)) t
  have hs : S ⊆ raiz n := (memAtomo.mp (enum_mem _ t)).1
  have he : (inc n (raiz n) t).image (enumera (raiz n)) = S := by
    unfold inc reduce
    rw [enum_filtro (raiz n) (fun i => i ∈ S)]
    ext i
    exact ⟨fun hi => (mem_filter.mp hi).2,fun hi => mem_filter.mpr ⟨hs hi,hi⟩⟩
  change Real.exp (∑ l ∈ S, potencialX x l) = _
  rw [← he,sum_image (fun _ _ _ _ h => enum_iny _ h)]
  rfl

/-- Descomposición de la suma de una línea en casillas y, si existe, el único
átomo de holgura. Ambas sumas retienen sus pesos. -/
theorem sumaRaizX (g : Finset ℕ → ℝ) (l : ℕ) (hl : l ∈ raiz n) :
    (∑ T ∈ (atomos n (raiz n)).filter (fun T => l ∈ T), g T) =
      (∑ i : Fin n, ∑ j : Fin n, if l ∈ cuatro i j then g (cuatro i j) else 0) +
      (if 2*n ≤ l then g {l} else 0) := by
  let E := (atomos n (raiz n)).filter (fun T => l ∈ T)
  let s := fun T : Finset ℕ => ∃ i j : Fin n, T = cuatro i j
  have hh : E.filter s =
      (univ.filter (fun e : Fin n × Fin n => l ∈ cuatro e.1 e.2)).image
        (fun e => cuatro e.1 e.2) := by
    ext T
    rw [mem_image,mem_filter]
    constructor
    · rintro ⟨ht,i,j,rfl⟩
      exact ⟨(i,j),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩,rfl⟩
    rintro ⟨e,he,rfl⟩
    exact ⟨mem_filter.mpr ⟨(ReinasTrayecto.celda _ _).mpr (todaCelda _ _),
        (mem_filter.mp he).2⟩,e.1,e.2,rfl⟩
  have hv : E.filter (fun T => ¬s T) =
      (if 2*n ≤ l then {{l}} else ∅ : Finset (Finset ℕ)) := by
    ext T
    rw [mem_filter]
    constructor
    · rintro ⟨ht,hns⟩
      obtain ⟨ha,h⟩ := mem_filter.mp ht
      rcases (memAtomo.mp ha).2 with hc|⟨k,hk,_,rfl⟩
      · exact (hns hc).elim
      rw [mem_singleton] at h
      rw [h,if_pos hk]
      exact mem_singleton_self _
    intro ht
    split_ifs at ht with hd
    · rw [mem_singleton] at ht
      subst T
      refine ⟨mem_filter.mpr ⟨memAtomo.mpr ⟨singleton_subset_iff.mpr hl,
        .inr ⟨l,hd,(memRaiz.mp hl).1,rfl⟩⟩,mem_singleton_self _⟩,?_⟩
      rintro ⟨i,j,hij⟩
      have hi : i.val ∈ cuatro i j := (filasOriginales _ _ _).mpr rfl
      rw [← hij,mem_singleton] at hi
      omega
    · simp at ht
  change (∑ T ∈ E, g T) = _
  rw [← sum_filter_add_sum_filter_not E s g,hh,hv,sum_image (fun _ _ _ _ e => fo_cuatroIny e),
    sum_filter,Fintype.sum_prod_type]
  split_ifs <;> simp

/-- La igualdad oblicua expresada con masas de celda divididas por n y
la masa sin escalar del hueco oblicuo. -/
theorem normalizaFibraX (hn : 0 < n) (x : Tabla n)
    (F : Fin n → Fin n → Fin (2*n)) (k : Fin (2*n)) (u : ℝ)
    (he : ReinasEquilibrio.fibra x F k + (n:ℝ)*u = n) :
    (∑ i : Fin n, ∑ j : Fin n, if F i j = k then p x i j / n else 0) + u = 1 := by
  have hc : ((n:ℝ) ≠ 0) := by positivity
  have hf : (∑ i : Fin n, ∑ j : Fin n, if F i j = k then p x i j / n else 0)
      = ReinasEquilibrio.fibra x F k / n := by
    unfold ReinasEquilibrio.fibra
    rw [Finset.sum_div]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_div]
    refine sum_congr rfl (fun j _ => ?_)
    split <;> simp
  rw [hf]
  field_simp
  linarith only [he]

/-- Las cuatro ecuaciones de Exacta son el equilibrio de todos los
átomos que sobreviven en la raíz después de quitar los dos índices cero. -/
theorem margenExacta (hn : 0 < n) (x : Tabla n) (hx : Exacta x)
    (l : ℕ) (hl : l ∈ raiz n) :
    (∑ T ∈ (atomos n (raiz n)).filter (fun T => l ∈ T), valorX x T) = 1 := by
  rw [sumaRaizX _ l hl]
  simp only [valorCelda hn]
  have hc : ((n:ℝ) ≠ 0) := by positivity
  by_cases hr : l < n
  · let r : Fin n := ⟨l,hr⟩
    have h (i j : Fin n) : l ∈ cuatro i j ↔ r = i := filasOriginales i j r
    rw [if_neg (by omega : ¬ 2*n ≤ l),add_zero]
    simp only [h]
    simp [Finset.sum_ite_irrel,← Finset.sum_div,hx.r,hc]
  by_cases hc' : l < 2*n
  · let c : Fin n := ⟨l-n,by omega⟩
    have h (i j : Fin n) : l ∈ cuatro i j ↔ c = j := by
      have eh : n+c.val = l := by simp [c]; omega
      exact eh ▸ colOriginal i j c
    rw [if_neg (by omega : ¬ 2*n ≤ l),add_zero]
    simp only [h]
    simp [← Finset.sum_div,hx.c,hc]
  rw [if_pos (by omega : 2*n ≤ l)]
  have h6 := (memRaiz.mp hl).1
  by_cases hd : l < 4*n
  · let k : Fin (2*n) := ⟨l-2*n,by omega⟩
    have hk : 2*n + k.val = l := by dsimp [k]; omega
    have h (i j : Fin n) : l ∈ cuatro i j ↔ idD i j = k := by
      simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff]
      omega
    have hu : valorX x {l} = Real.exp (x.d k) := by
      rw [valorX,sum_singleton,← hk,potXD]
    simp only [hu,h]
    exact normalizaFibraX hn x _ _ _ (hx.d k)
  · let k : Fin (2*n) := ⟨l-4*n,by omega⟩
    have hk : 4*n + k.val = l := by dsimp [k]; omega
    have h (i j : Fin n) : l ∈ cuatro i j ↔ idA i j = k := by
      simp only [cuatro,mem_insert,mem_singleton,Fin.ext_iff]
      omega
    have hu : valorX x {l} = Real.exp (x.a k) := by
      rw [valorX,sum_singleton,← hk,potXA]
    simp only [hu,h]
    exact normalizaFibraX hn x _ _ _ (hx.a k)

/-- Prueba de existencia a partir de una tabla, y de igualdad por
unicidad del punto a escala cero. Incluye su normalización en n. -/
theorem tablaDeExacta : LeyTablaDeExacta := by
  intro n hn x hx i j
  let w := fun r => potencialX x (enumera (raiz n) r)
  let q := fun a => Real.exp (ReinasMascara.lectura (inc n (raiz n)) w a)
  have hq : EsPunto n (raiz n) 0 q := by
    apply fx_puntoCero
    intro r _
    have h := margenExacta hn x hx _ (enum_mem (raiz n) r)
    rw [fp_sumaFiltro] at h
    simpa only [w,reduce_mem,valorEnumX] using h
  have he := puntoUnico (puntoElegido ⟨q,hq⟩) hq
  have hv : masaPoisson n (raiz n) (cuatro i j) = valorX x (cuatro i j) := by
    obtain ⟨u,hu⟩ := enum_ex ((ReinasTrayecto.celda i j).mpr (todaCelda i j))
    rw [masaPoisson,he,← hu,fp_pesoEnumera]
    exact (valorEnumX x u).symm
  rw [tablaRaiz,hv,valorCelda hn,mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]


end
end ReinasPuente
