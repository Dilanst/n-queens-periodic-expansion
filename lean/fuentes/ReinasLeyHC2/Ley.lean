import ReinasLeyHC2.FisicaMeta


namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {Ω X : Type}

theorem lecturaLista (l : List Ω) (w : Ω → ℝ≥0) (p : Ω → X) (f : X → ℝ≥0) :
    avg masas (l.map fun y => (w y,p y)) f = (l.map fun y => w y * f (p y)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,← ih]
    rfl

theorem lecturaTabla (S : Finset Ω) (w : Ω → ℝ≥0) (p : Ω → X) (f : X → ℝ≥0) :
    avg masas (tablaHC S w p) f = ∑ y ∈ S, w y * f (p y) := by
  rw [tablaHC,lecturaLista,Finset.sum_map_toList]
  apply sum_subset (filter_subset _ _)
  intro y hy hn
  have hw : w y = 0 := by
    by_contra h
    exact hn (mem_filter.mpr ⟨hy,h⟩)
  rw [hw,zero_mul]

theorem leyNucleo : LeyNucleo := by
  intro Ω X D t x
  let S := fibraHC D t x
  let m := ∑ y ∈ S, D.peso y
  unfold total nucleo
  dsimp only
  by_cases hm : m = 0
  · rw [if_pos hm,avg_point]; rfl
  rw [if_neg hm,lecturaTabla]
  change (∑ y ∈ S, D.peso y / m * 1) = 1
  simp only [mul_one,← Finset.sum_div]
  exact div_self hm

theorem leyFibra : LeyFibra := by
  intro Ω X D t x f
  let S := fibraHC D t x
  let m := ∑ y ∈ S, D.peso y
  by_cases hm : m = 0
  · change m * _ = ∑ y ∈ S, D.peso y * f (D.leer y)
    rw [hm,zero_mul]
    symm
    apply sum_eq_zero
    intro y hy
    have hh : D.peso y ≤ m := single_le_sum (f := D.peso) (fun _ _ => zero_le _) hy
    rw [le_antisymm (hh.trans_eq hm) (zero_le _),zero_mul]
  unfold nucleo
  dsimp only
  rw [if_neg hm,lecturaTabla,Finset.mul_sum]
  apply sum_congr rfl
  intro y _
  change m * (D.peso y / m * _) = _
  rw [← mul_assoc,mul_div_cancel₀ _ hm]

theorem leySoporte : LeySoporte := by
  intro Ω X D t x hx a ha
  unfold nucleo at ha
  dsimp only at ha
  rw [if_neg hx,tablaHC,List.mem_map] at ha
  obtain ⟨y,hy,rfl⟩ := ha
  rw [Finset.mem_toList,mem_filter] at hy
  obtain ⟨hy,hne⟩ := hy
  obtain ⟨hm,he⟩ := mem_filter.mp hy
  exact ⟨y,hm,fun h => hne (by rw [h,zero_div]),he,rfl⟩

theorem pasoDual (D : Niveles Ω X) {T t : ℕ} (h : Coherente D T) (ht : t < T)
    (f : X → ℝ≥0) :
    (∑ y ∈ D.nivel t, D.peso y * avg masas (nucleo D t (D.leer y)) f) =
      ∑ y ∈ D.nivel (t+1), D.peso y * f (D.leer y) := by
  let g := fun y => D.leer (D.padre t y)
  have hm : ∀ y ∈ D.nivel (t+1), g y ∈ (D.nivel (t+1)).image g :=
    fun _ hy => mem_image_of_mem _ hy
  rw [← h.2 t ht (fun x => avg masas (nucleo D t x) f)]
  rw [← sum_fiberwise_of_maps_to hm (fun y => D.peso y * avg masas (nucleo D t (g y)) f),
      ← sum_fiberwise_of_maps_to hm (fun y => D.peso y * f (D.leer y))]
  refine sum_congr rfl fun x _ => Eq.trans ?_ (leyFibra D t x f)
  rw [sum_mul]
  apply sum_congr rfl
  intro y hy
  have hh : g y = x := (mem_filter.mp hy).2
  exact congrArg (fun z => D.peso y * avg masas (nucleo D t z) f) hh

theorem futuroSuc (D : Niveles Ω X) (t k : ℕ) (x : X) (f : X → ℝ≥0) :
    futuroHC D t (k+1) x f =
      avg masas (nucleo D t x) (fun y => futuroHC D (t+1) k y f) := by
  unfold futuroHC
  rw [rutas,avg_bind]
  apply congrArg (avg masas (nucleo D t x))
  funext y
  exact avg_push masas _ (fun l => y::l) (fun l => f (ultimoHC x l))

theorem propagacion (D : Niveles Ω X) {T : ℕ} (h : Coherente D T)
    (t k : ℕ) (ht : t+k ≤ T) (f : X → ℝ≥0) :
    (∑ y ∈ D.nivel t, D.peso y * futuroHC D t k (D.leer y) f) =
      ∑ y ∈ D.nivel (t+k), D.peso y * f (D.leer y) := by
  induction k generalizing t with
  | zero =>
    apply sum_congr rfl
    intro y _
    rw [futuroHC,rutas,avg_point]
    rfl
  | succ k ih =>
    simp_rw [futuroSuc]
    rw [pasoDual D h (show t < T by omega) (fun x => futuroHC D (t+1) k x f),
      ih (t+1) (by omega),show t+1+k = t+k.succ by omega]

theorem leyNiveles : LeyNiveles := by
  intro Ω X D T h t ht f
  rw [← h.1 (fun x => futuroHC D 0 t x f),propagacion D h 0 t (by omega),zero_add]

end
end ReinasLeyHC2




namespace ReinasLeyHC2
open ArticuloA.RealFinita ArticuloA.Trayectoria ArticuloA.Trayectoria.ProfileKernel
open Finset
open scoped NNReal Classical
noncomputable section
set_option maxHeartbeats 2200000
open ReinasTrayecto ReinasEstabilidad ReinasPaso ReinasDiscrepancia
variable {n J : ℕ} {X : Proceso n} {b ρ C c γ U : ℝ}

theorem leyVista : LeyVista := by
  intro n D X b ρ h π a
  constructor
  · intro bad good
    exact bad ⟨π,rfl,good⟩
  rintro hh ⟨σ,he,ht,hg⟩
  have hp : ∀ i : Fin n, i.val < a.1 → σ i = π i := by
    intro i hi
    have hh' := congrArg (fun v : Vista n => v.2 i) he
    simpa only [vista,if_pos hi,Option.some.injEq] using hh'
  change a.1 = parada b n at ht
  change X.desvio σ (parada b n) a.2 < ρ at hg
  rw [h,← ht,prefijoTC D a.2 hp] at hg
  apply hh
  refine ⟨ht,?_⟩
  change X.desvio π (parada b n) a.2 < ρ
  rwa [h,← ht]

theorem pagaPadre (hr : 0 < ρ) (hz : Zona X J b ρ C c γ U)
    (π : OrdenFila n) {t : ℕ} (ht : t < parada b n)
    (a : Historia n) (ha : a ∈ tramoReal π ((para X b ρ).F π) t) :
    (∑ y ∈ hijosReales π ((para X b ρ).F π) t a, (tablero X b ρ).peso ⟨π,y⟩) =
      (tablero X b ρ).peso ⟨π,a⟩ := by
  apply NNReal.eq
  have aux := ReinasTrayecto.normal hr hz π t ht.le a ha
  rw [NNReal.coe_sum]
  simp only [tablero,NNReal.coe_div,NNReal.coe_natCast,← sum_div]
  rw [Real.coe_toNNReal _ aux.1, ← aux.2 ht]
  refine congrArg (fun r : ℝ => r / Fintype.card (OrdenFila n)) ?_
  exact sum_congr rfl fun y hy => Real.coe_toNNReal _
    (ReinasTrayecto.normal hr hz π (t+1) ht y (mem_filter.mp hy).1).1

theorem leyTablero : LeyTablero := by
  intro n J X b ρ C c γ U hr hz
  let L := tablero X b ρ
  have hn : (Fintype.card (OrdenFila n) : ℝ≥0) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero (α := OrdenFila n))
  constructor
  · intro f
    change (∑ y ∈ (univ : Finset (OrdenFila n)).sigma
      (fun π => tramoReal π ((para X b ρ).F π) 0), L.peso y * f (L.leer y)) = _
    rw [sum_sigma]
    have hzero (π : OrdenFila n) := (ReinasPaso.salida π ((para X b ρ).F π) 0).2.2.2
    simp only [hzero,sum_singleton,L,tablero,probRuta,range_zero,prod_empty,Real.toNNReal_one,
      vista,Nat.not_lt_zero,if_false,sum_const,card_univ,nsmul_eq_mul]
    rw [← mul_assoc,mul_div_cancel₀ _ hn,one_mul]
  intro t ht f
  change (∑ y ∈ (univ : Finset (OrdenFila n)).sigma
      (fun π => tramoReal π ((para X b ρ).F π) (t+1)), L.peso y * f (L.leer (L.padre t y))) =
    ∑ y ∈ (univ : Finset (OrdenFila n)).sigma
      (fun π => tramoReal π ((para X b ρ).F π) t), L.peso y * f (L.leer y)
  rw [sum_sigma,sum_sigma]
  apply sum_congr rfl
  intro π _
  have hp := (ReinasPaso.salida π ((para X b ρ).F π) t).2.2.1 t
  rw [← sum_fiberwise_of_maps_to hp (fun y =>
    L.peso ⟨π,y⟩ * f (L.leer (L.padre t ⟨π,y⟩)))]
  apply sum_congr rfl
  intro a ha
  rw [← pagaPadre hr hz π ht a ha,sum_mul]
  apply sum_congr rfl
  intro y hy
  have eq : prevReal π t y = a := (mem_filter.mp hy).2
  exact congrArg (fun z => L.peso ⟨π,y⟩ * f (vista π z)) eq

theorem leyMasaHC : LeyMasaHC := by
  intro n J D X b ρ C c γ U hd hr hz
  let L := tablero X b ρ
  let T := parada b n
  let f := mark masas (malaVista X b ρ)
  change masaMala (para X b ρ) (rutaPeso X) = (futuroHC L 0 T L.raiz f : ℝ)
  rw [leyNiveles L (leyTablero hr hz) T le_rfl f,NNReal.coe_sum]
  unfold masaMala
  change _ = ∑ y ∈ (univ : Finset (OrdenFila n)).sigma
    (fun π => tramoReal π ((para X b ρ).F π) T), ((L.peso y * f (L.leer y) : ℝ≥0) : ℝ)
  rw [sum_sigma,sum_div]
  apply sum_congr rfl
  intro π _
  rw [sum_div]
  apply sum_congr rfl
  intro a ha
  have hp := (ReinasTrayecto.normal hr hz π T le_rfl a ha).1
  change (if bueno (para X b ρ) π a then 0 else probRuta π (rutaPeso X π) a) /
    Fintype.card (OrdenFila n) =
    (((probRuta π (rutaPeso X π) a).toNNReal / (Fintype.card (OrdenFila n) : ℝ≥0) *
      mark masas (malaVista X b ρ) (vista π a) : ℝ≥0) : ℝ)
  rw [NNReal.coe_mul,NNReal.coe_div,NNReal.coe_natCast,Real.coe_toNNReal _ hp,mark]
  by_cases hg : bueno (para X b ρ) π a
  · rw [if_pos hg,if_neg (mt (leyVista hd π a).mp (not_not.mpr hg))]
    change (0 : ℝ) / _ = _ * (0 : ℝ)
    rw [zero_div,mul_zero]
  · rw [if_neg hg,if_pos ((leyVista hd π a).mpr hg)]
    exact (mul_one _).symm

end
end ReinasLeyHC2
