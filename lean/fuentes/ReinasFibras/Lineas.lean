import ReinasFirmada.Estrella
import ReinasFirmada.PesosMedios
import ReinasFirmada.Copias

namespace ReinasFibras.Fibra
open Finset Filter Topology MeasureTheory ReinasTaylor ReinasGanancia ReinasOperador
open ReinasEnergia ReinasFirmada ReinasFirmada.Doble
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2500

variable {n : ℕ} {x : Linea} {j : Fin 6} {t : ℝ}

/-- Se deja libre la columna para R y la fila para C, D y A. -/
def libre (i : Fin 6) : Fin 6 := if i.val = 0 then 1 else 0
def sx (i : Fin 6) : ℝ := if i.val = 0 then 0 else 1
def sy (i : Fin 6) : ℝ := if i.val = 0 then 1 else -ay i * ax i
def tx (x : Linea) : ℝ := if x.1.val = 0 then x.2 else 0
def ty (x : Linea) : ℝ := ay x.1 * x.2
def X (x : Linea) (t : ℝ) := sx x.1*t + tx x
def Y (x : Linea) (t : ℝ) := sy x.1*t + ty x
def a (x : Linea) : ℝ :=
  if x.1.val < 2 then 0 else if x.1.val < 4 then max 0 x.2 else max 0 (x.2-1)
def b (x : Linea) : ℝ :=
  if x.1.val < 2 then 1 else if x.1.val < 4 then min 1 (x.2+1) else min 1 x.2

def pendiente (i j : Fin 6) := ax j * sx i + ay j * sy i
def origen (x : Linea) (j : Fin 6) := ax j * tx x + ay j * ty x
def z (x : Linea) (j : Fin 6) (t : ℝ) := pendiente x.1 j * t + origen x j
def masa (i j : Fin 6) : ℝ :=
  if enlace i j then 1 / anchoHoja j * |pendiente i j| else 0
def dens (P : Perfil) (x : Linea) (t : ℝ) :=
  (P.fila (X x t) * P.columna (Y x t)) *
    (P.resta (X x t - Y x t) * P.suma (X x t + Y x t))
def valor (P : Perfil) (f : Linea → ℝ) (x : Linea) (j : Fin 6) (t : ℝ) :=
  dens P x t * f (j,z x j t)

theorem pasa (x : Linea) (t : ℝ) : PasaGeo (X x t) (Y x t) x := by
  rcases x with ⟨i,s⟩
  fin_cases i <;> norm_num [PasaGeo,X,Y,sx,sy,tx,ty,ax,ay]

theorem salida (x : Linea) (j : Fin 6) (t : ℝ) :
    ax j * X x t + ay j * Y x t = z x j t := by
  unfold X Y z pendiente origen
  ring

theorem libreAxial (i : Fin 6) : enlace i (libre i) ∧ (libre i).val < 2 := by
  fin_cases i <;> norm_num [libre,enlace,detL,ax,ay]

theorem libreExacta (x : Linea) (t : ℝ) : z x (libre x.1) t = t := by
  rcases x with ⟨i,s⟩
  fin_cases i <;> norm_num [z,pendiente,origen,sx,sy,tx,ty,libre,ax,ay]

theorem resuelve (x : Linea) (j : Fin 6) (h : enlace x.1 j) (t : ℝ) :
    puntoX (recta x j) (z x j t) = X x t ∧ puntoY (recta x j) (z x j t) = Y x t :=
  geoSol (x:=x) (y:=(j,z x j t)) h (pasa x t) (salida x j t)

theorem limites (hx : Dom x.1 x.2) :
    0 ≤ a x ∧ a x ≤ b x ∧ b x ≤ 1 := by
  rcases x with ⟨i,s⟩
  fin_cases i <;> norm_num [Dom,a,b,Set.mem_Icc,max_le_iff,le_min_iff] at hx ⊢ <;>
    repeat' apply And.intro
  all_goals linarith

theorem pertenece (hx : Dom x.1 x.2) (t : ℝ) :
    t ∈ Set.Icc (a x) (b x) ↔
      X x t ∈ Set.Icc (0:ℝ) 1 ∧ Y x t ∈ Set.Icc (0:ℝ) 1 := by
  rcases x with ⟨i,s⟩
  fin_cases i <;> norm_num [Dom,a,b,X,Y,sx,sy,tx,ty,ax,ay,Set.mem_Icc,
      max_le_iff,le_min_iff] at hx ⊢ <;>
    first | exact (fun _ _ => hx) | (constructor <;> intro h <;> repeat' apply And.intro)
  all_goals linarith

theorem dominioSalida {u v : ℝ} (hu : u ∈ Set.Icc (0:ℝ) 1)
    (hv : v ∈ Set.Icc (0:ℝ) 1) (j : Fin 6) :
    ax j*u+ay j*v ∈ Set.Icc (origenHoja j) (finHoja j) := by
  fin_cases j <;> norm_num [ax,ay,origenHoja,finHoja,anchoHoja,Fin.ext_iff,geo3val,Set.mem_Icc] <;>
    constructor <;> linarith [hu.1,hu.2,hv.1,hv.2]

theorem domHoja (j : Fin 6) (t : ℝ) :
    Dom j t ↔ t ∈ Set.Icc (origenHoja j) (finHoja j) := by
  fin_cases j <;> norm_num [Dom,origenHoja,finHoja,anchoHoja,Fin.ext_iff,geo3val]

theorem red (hn : 0 < n) (hx : LineaDiscreta n x) :
    Dom x.1 x.2 ∧ ∃ l r : ℕ, l ≤ r ∧ r ≤ n ∧ a x = (l:ℝ)/n ∧ b x = (r:ℝ)/n := by
  have hp : (0:ℝ) < n := by positivity
  have hd : Dom x.1 x.2 := by
    unfold Dom
    unfold LineaDiscreta at hx
    split_ifs at hx ⊢
    · obtain ⟨k,hk⟩ := hx
      rw [hk]
      exact geoMedio k
    all_goals
      obtain ⟨k,⟨hl,hr⟩,_,hk⟩ := hx
      rw [hk, Set.mem_Icc,le_div_iff₀ hp,div_le_iff₀ hp]
      norm_num
      constructor <;> norm_cast <;> omega
  refine ⟨hd,?_⟩
  have h := limites hd
  have aux (u : ℝ) (hu : 0 ≤ u) (he : ∃ k : ℤ, u*n = k) : ∃ k : ℕ, u = (k:ℝ)/n := by
    obtain ⟨k,hk⟩ := he
    have h₀ : 0 ≤ (k:ℝ) := by rw [← hk]; exact mul_nonneg hu hp.le
    refine ⟨k.toNat,(eq_div_iff hp.ne').mpr (hk.trans ?_)⟩
    exact_mod_cast (Int.toNat_of_nonneg (show 0 ≤ k by exact_mod_cast h₀)).symm
  have he : (∃ k : ℤ, a x * n = k) ∧ (∃ k : ℤ, b x * n = k) := by
    unfold a b
    unfold LineaDiscreta at hx
    by_cases hl : x.1.val < 2
    · simp only [if_pos hl]
      exact ⟨⟨0,by simp⟩,⟨n,by simp⟩⟩
    rw [if_neg hl] at hx
    obtain ⟨k,_,_,hk⟩ := hx
    have h₁ : ∃ u : ℤ, 0*(n:ℝ) = u := ⟨0,by simp⟩
    have h₂ : ∃ u : ℤ, 1*(n:ℝ) = u := ⟨n,by simp⟩
    have h₃ : ∃ u : ℤ, (k:ℝ)/n*n = u := ⟨k,by field_simp⟩
    have h₄ : ∃ u : ℤ, ((k:ℝ)/n+1)*n = u := ⟨k+n,by push_cast; field_simp⟩
    have h₅ : ∃ u : ℤ, ((k:ℝ)/n-1)*n = u := ⟨k-n,by push_cast; field_simp⟩
    simp only [if_neg hl,max_def,min_def,hk]
    split_ifs <;> constructor <;> assumption
  obtain ⟨l,hl⟩ := aux _ h.1 he.1
  obtain ⟨r,hr⟩ := aux _ (h.1.trans h.2.1) he.2
  rw [hl,hr,div_le_div_iff_of_pos_right hp,div_le_iff₀ hp,one_mul] at h
  exact ⟨l,r,by exact_mod_cast h.2.1,by exact_mod_cast h.2.2,hl,hr⟩

def indices (n : ℕ) (x : Linea) : Finset (Fin n) :=
  univ.filter fun k => medio k ∈ Set.Icc (a x) (b x)

def libres (i : Fin 6) (u v : Fin n) : Fin n := if i.val = 0 then v else u

theorem centro (hn : 0 < n) (hx : LineaDiscreta n x) (k : Fin n) (hk : k ∈ indices n x) :
    ∃ u v : Fin n, X x (medio k) = medio u ∧ Y x (medio k) = medio v := by
  obtain ⟨he,hl⟩ := libreAxial x.1
  have hy : LineaDiscreta n (libre x.1,medio k) := by
    simp only [LineaDiscreta,if_pos hl]
    exact ⟨k,rfl⟩
  obtain ⟨hu,hv⟩ := resuelve x _ he (medio k)
  rw [libreExacta] at hu hv
  have ht : medio k ∈ activo x (libre x.1) := by
    refine ⟨he,?_⟩
    rw [dentro,hu,hv]
    exact (pertenece (red hn hx).1 _).mp (mem_filter.mp hk).2
  obtain ⟨u,v,eu,ev⟩ := geoCentro hn hx hy ht
  exact ⟨u,v,hu.symm.trans eu,hv.symm.trans ev⟩

theorem coordenadas (u v : Fin n) (h : PasaGeo (medio u) (medio v) x) :
    X x (medio (libres x.1 u v)) = medio u ∧ Y x (medio (libres x.1 u v)) = medio v := by
  let t := medio (libres x.1 u v)
  have he := (libreAxial x.1).1
  have hy : PasaGeo (medio u) (medio v) (libre x.1,t) := by
    rcases x with ⟨i,s⟩
    fin_cases i <;> norm_num [PasaGeo,t,libres,libre,ax,ay]
  obtain ⟨hu,hv⟩ := resuelve x _ he t
  rw [libreExacta] at hu hv
  obtain ⟨pu,pv⟩ := geoSol he h hy
  exact ⟨hu.symm.trans pu,hv.symm.trans pv⟩

/-- Las oblicuas vistas desde R o C aportan dos medios. Desde una
oblicua sólo sobrevive la copia compatible y su pendiente tiene módulo dos. -/
theorem masaPorCara (i : Fin 6) (F : Fin 4 → ℝ) :
    (∑ j : Fin 6, masa i j * F (geoId j)) =
      ∑ d : Fin 4, if geoId i = d then 0 else F d := by
  fin_cases i <;>
    norm_num [Fin.sum_univ_succ,masa,enlace,detL,ax,ay,sx,sy,pendiente,
      anchoHoja,geoId,abs_of_nonneg,abs_of_nonpos] <;>
    simp +decide <;> ring

theorem cotasPendiente (i j : Fin 6) :
    |pendiente i j| ≤ 2 ∧ (enlace i j → pendiente i j ≠ 0) := by
  fin_cases i <;> fin_cases j <;>
    norm_num [pendiente,sx,sy,enlace,detL,ax,ay,abs_of_nonneg,abs_of_nonpos]

/-- El jacobiano es el módulo de la pendiente y se toma sobre la
sección completa, incluso cuando se recorre en sentido inverso. -/
theorem integralRecorte (F : ℝ → ℝ) (S : Set ℝ) {l r u v c d : ℝ}
    (hl : l ≤ r) (hu : u ≤ v) (hc : c ≠ 0)
    (hr : S ⊆ Set.Icc u v)
    (he : ∀ t : ℝ, c*t+d ∈ S ↔ t ∈ Set.Icc l r) :
    (∫ s in u..v, S.indicator F s) = |c| * ∫ t in l..r, F (c*t+d) := by
  have e : (∫ s in u..v, S.indicator F s) = ∫ s in S, F s := by
    have h : S = {s | (s-d)/c ∈ Set.Icc l r} := by
      ext s
      simpa only [Set.mem_setOf_eq,mul_div_cancel₀ _ hc,sub_add_cancel] using he ((s-d)/c)
    have m : MeasurableSet S := by
      rw [h]
      exact measurableSet_Icc.preimage ((measurable_id.sub measurable_const).div_const _)
    rw [intervalIntegral.integral_of_le hu,← integral_Icc_eq_integral_Ioc,
      setIntegral_indicator m,Set.inter_eq_right.mpr hr]
  have q := intervalIntegral.smul_integral_comp_mul_add (a:=l) (b:=r) F c d
  rw [smul_eq_mul] at q
  rw [e]
  rcases lt_or_gt_of_ne hc with h|h
  · have hs : S = Set.Icc (c*r+d) (c*l+d) := by
      ext s
      have w := he ((s-d)/c)
      rw [mul_div_cancel₀ _ hc,sub_add_cancel,Set.mem_Icc,le_div_iff_of_neg h,
        div_le_iff_of_neg h] at w
      rw [w,Set.mem_Icc]
      constructor <;> intro H <;> constructor <;> linarith
    have hp : c*r+d ≤ c*l+d := by linarith [mul_le_mul_of_nonpos_left hl h.le]
    rw [hs,abs_of_neg h,neg_mul,q,← intervalIntegral.integral_symm,
      intervalIntegral.integral_of_le hp,integral_Icc_eq_integral_Ioc]
  · have hs : S = Set.Icc (c*l+d) (c*r+d) := by
      ext s
      have w := he ((s-d)/c)
      rw [mul_div_cancel₀ _ hc,sub_add_cancel,Set.mem_Icc,le_div_iff₀ h,div_le_iff₀ h] at w
      rw [w,Set.mem_Icc]
      constructor <;> intro H <;> constructor <;> linarith
    have hp : c*l+d ≤ c*r+d := by linarith [mul_le_mul_of_nonneg_left hl h.le]
    rw [hs,abs_of_pos h,q,intervalIntegral.integral_of_le hp,integral_Icc_eq_integral_Ioc]

theorem integralSalida (P : Perfil) (f : Linea → ℝ) (hx : Dom x.1 x.2) (j : Fin 6) :
    1 / anchoHoja j * (∫ s in origenHoja j..finHoja j,
      (Hfis P x (j,s) - proy x.1 j) * f (j,s)) =
    masa x.1 j * ∫ t in a x..b x, valor P f x j t := by
  by_cases h : enlace x.1 j
  · let F := fun s => ReinasTaylor.densidad P (recta x j) s * f (j,s)
    have eq : (fun s => (Hfis P x (j,s) - proy x.1 j)*f (j,s)) =
        (activo x j).indicator F := by
      funext s
      simp only [Hfis,add_sub_cancel_right,ite_mul,zero_mul,Set.indicator,F]
    have hr : activo x j ⊆ Set.Icc (origenHoja j) (finHoja j) := by
      intro s hs
      have e := (rectas x (j,s) h).2
      have w := dominioSalida hs.2.1 hs.2.2 j
      rw [e] at w
      exact w
    have he (t : ℝ) : z x j t ∈ activo x j ↔ t ∈ Set.Icc (a x) (b x) := by
      rw [pertenece hx,activo,Set.mem_setOf_eq,dentro,(resuelve x j h t).1,
        (resuelve x j h t).2,and_iff_right h]
    have hu : origenHoja j ≤ finHoja j := by
      unfold finHoja anchoHoja
      split <;> linarith
    have ev : (fun t => F (pendiente x.1 j * t + origen x j)) = valor P f x j := by
      funext t
      obtain ⟨hu,hv⟩ := resuelve x j h t
      unfold puntoX at hu
      unfold puntoY at hv
      change F (z x j t) = _
      simp only [F,valor,dens,ReinasTaylor.densidad,hu,hv]
    rw [eq,integralRecorte F _ (d:=origen x j) (limites hx).2.1 hu
      ((cotasPendiente _ _).2 h) hr he,ev,masa,if_pos h,mul_assoc]
  · have e (s : ℝ) : s ∉ activo x j := fun hs => h hs.1
    simp only [Hfis,e,if_false,zero_add,sub_self,zero_mul,masa,if_neg h,
      intervalIntegral.integral_zero,mul_zero]

/-- Esta fórmula admite funciones que distinguen las copias.
La proyección axial queda fuera de las integrales de incidencia. -/
theorem integralFila (P : Perfil) (f : Linea → ℝ) (hx : Dom x.1 x.2)
    (hi : Integrable (fun y => Hfis P x y * f y) tab)
    (hf : ∀ j, IntervalIntegrable (fun t => f (j,t)) volume (origenHoja j) (finHoja j)) :
    (∫ y, Hfis P x y * f y ∂tab) =
      (∑ j : Fin 6, proy x.1 j * ∫ t in (0:ℝ)..1, f (j,t)) +
      ∑ j : Fin 6, masa x.1 j * ∫ t in a x..b x, valor P f x j t := by
  obtain ⟨hi',he⟩ := integralTab _ hi
  rw [he,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  have eq : (1 / anchoHoja j) * (∫ t in origenHoja j..finHoja j, proy x.1 j*f (j,t)) =
      proy x.1 j * ∫ t in (0:ℝ)..1, f (j,t) := by
    rw [intervalIntegral.integral_const_mul]
    by_cases hj : j.val < 2
    · have h : origenHoja j = 0 := by
        unfold origenHoja
        exact if_neg (by intro hh; rcases hh with rfl|rfl <;> norm_num [geo3val] at hj)
      simp [finHoja,h,anchoHoja,hj]
    · have h : proy x.1 j = 0 := by
        simp [proy,omegaRC,show j.val ≠ 0 by omega,show j.val ≠ 1 by omega]
      rw [h,zero_mul,zero_mul,mul_zero]
  rw [← eq,← integralSalida P f hx j]
  simp_rw [sub_mul]
  rw [intervalIntegral.integral_sub (hi' j) ((hf j).const_mul _)]
  ring

def Comun (f : Linea → ℝ) := ∀ i j : Fin 6, geoId i = geoId j → ∀ s : ℝ, f (i,s) = f (j,s)

theorem comunCarga {P : Perfil} {N : Nucleo Linea ReinasL2.Espacio}
    (hN : ReinasExtraccion.nucleoFisicoJ P N) : Comun (ReinasFirmada.Doble.carga P N) := by
  intro i j h s
  obtain ⟨h₁,h₂⟩ := cargasOblicuas hN s
  fin_cases i <;> fin_cases j <;> first | rfl | exact h₁ | exact h₁.symm | exact h₂ | exact h₂.symm | (norm_num [geoId] at h <;> contradiction)

theorem sumaCentro (P : Perfil) {f : Linea → ℝ} (hf : Comun f)
    (u v : Fin n) {k : Fin n} (hu : X x (medio k) = medio u) (hv : Y x (medio k) = medio v) :
    (∑ j : Fin 6, masa x.1 j * valor P f x j (medio k)) =
      ∑ d ∈ univ.filter (fun d : Fin 4 => geoId x.1 ≠ d),
        peso P u v * f (ReinasEnergia.caras u v d) := by
  rw [sum_filter]
  simp only [Ne,ite_not]
  rw [← masaPorCara]
  apply sum_congr rfl
  intro j _
  let y := ReinasEnergia.caras u v (geoId j)
  have he : geoId y.1 = geoId j := (geoCara u v _).2.1
  have ht : ax y.1 * medio u + ay y.1 * medio v = y.2 := (geoCara u v _).2.2
  rw [(geoAx he).1,(geoAx he).2] at ht
  have ez : z x j (medio k) = y.2 := by rw [← salida,hu,hv,ht]
  rw [valor,ez,hf _ _ he.symm]
  simp only [dens,hu,hv,peso]
  rfl

theorem sumaCruces (P : Perfil) {f : Linea → ℝ} (hf : Comun f)
    (hn : 0 < n) (i : Etiqueta n hn) :
    (∑ p ∈ estrella hn i, peso P p.1 p.2.1 *
      f (ReinasEnergia.caras p.1 p.2.1 p.2.2.2)) =
    ∑ j : Fin 6, masa (lineaFis i).1 j *
      ∑ k ∈ indices n (lineaFis i), valor P f (lineaFis i) j (medio k) := by
  let x := lineaFis i
  have hx : LineaDiscreta n x := ((lineasExactas n hn).2 x).mp ⟨i,rfl⟩
  let D := univ.filter (fun d : Fin 4 => geoId x.1 ≠ d)
  have datos (u v : Fin n) (c d : Fin 4) (hp : (u,v,c,d) ∈ estrella hn i) :
      c = geoId x.1 ∧ d ∈ D ∧ libres x.1 u v ∈ indices n x ∧
        X x (medio (libres x.1 u v)) = medio u ∧ Y x (medio (libres x.1 u v)) = medio v := by
    obtain ⟨hc,hi⟩ := (mem_filter.mp hp).2
    change c ≠ d at hc
    change geoTestigo hn u v c = i at hi
    have ex : ReinasEnergia.caras u v c = x := (geoFoto hn u v c).symm.trans (congrArg lineaFis hi)
    obtain ⟨_,h₁,h₂⟩ := geoCara u v c
    rw [ex] at h₁ h₂
    obtain ⟨hu,hv⟩ := coordenadas u v h₂
    refine ⟨h₁.symm,mem_filter.mpr ⟨mem_univ _,by rw [h₁]; exact hc⟩,
      mem_filter.mpr ⟨mem_univ _,?_⟩,hu,hv⟩
    rw [pertenece (red hn hx).1,hu,hv]
    exact ⟨geoMedio u,geoMedio v⟩
  simp_rw [mul_sum]
  rw [sum_comm (s:=univ) (t:=indices n (lineaFis i))]
  change _ = ∑ k ∈ indices n x, ∑ j, masa x.1 j * valor P f x j (medio k)
  let uv (k : Fin n) := if h : k ∈ indices n x then
      ((centro hn hx k h).choose,(centro hn hx k h).choose_spec.choose) else (k,k)
  have coord (k : Fin n) (hk : k ∈ indices n x) :
      X x (medio k) = medio (uv k).1 ∧ Y x (medio k) = medio (uv k).2 := by
    simp only [uv,dif_pos hk]
    exact (centro hn hx k hk).choose_spec.choose_spec
  have enfila (k : Fin n) (hk : k ∈ indices n x) :
      (∑ j, masa x.1 j * valor P f x j (medio k)) = ∑ d ∈ D,
        peso P (uv k).1 (uv k).2 * f (ReinasEnergia.caras (uv k).1 (uv k).2 d) :=
    sumaCentro P hf _ _ (coord k hk).1 (coord k hk).2
  rw [sum_congr rfl enfila,← Finset.sum_product']
  apply Finset.sum_bij (fun p _ => (libres x.1 p.1 p.2.1,p.2.2.2))
  · rintro ⟨u,v,c,d⟩ hp
    have h := datos u v c d hp
    exact mem_product.mpr ⟨h.2.2.1,h.2.1⟩
  · rintro ⟨u,v,c,d⟩ hp ⟨u',v',c',d'⟩ hq he
    obtain ⟨e,ed⟩ := Prod.mk.inj he
    obtain ⟨hc,_,_,hu,hv⟩ := datos u v c d hp
    obtain ⟨hc',_,_,hu',hv'⟩ := datos u' v' c' d' hq
    change libres x.1 u v = libres x.1 u' v' at e
    change d = d' at ed
    rw [e,hu'] at hu
    rw [e,hv'] at hv
    rw [geoMedioIny hn hu,geoMedioIny hn hv,hc,hc',ed]
  · rintro ⟨k,d⟩ hk
    obtain ⟨hk,hd⟩ := mem_product.mp hk
    obtain ⟨hu,hv⟩ := coord k hk
    have hp := pasa x (medio k)
    rw [hu,hv] at hp
    have e : libres x.1 (uv k).1 (uv k).2 = k := by
      apply geoMedioIny hn
      have h := libreExacta x (medio k)
      rw [← salida,hu,hv] at h
      unfold libres
      unfold libre at h
      split_ifs at h ⊢ <;> norm_num [ax,ay] at h <;> exact h
    refine ⟨((uv k).1,(uv k).2,geoId x.1,d),mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hd).2,?_⟩,
      Prod.ext e rfl⟩
    apply (lineasExactas n hn).1
    exact (geoFoto hn _ _ _).trans (geoRestituye _ _ hx hp)
  · rintro ⟨u,v,c,d⟩ hp
    obtain ⟨_,_,hk,hu,hv⟩ := datos u v c d hp
    obtain ⟨hu',hv'⟩ := coord _ hk
    dsimp only
    rw [geoMedioIny hn (hu'.symm.trans hu),geoMedioIny hn (hv'.symm.trans hv)]

theorem sumaAxial (f : Linea → ℝ) (hn : 0 < n) (i : Fin 6) :
    (∑ q : Etiqueta n hn, proy i (hojaFis q) * f (lineaFis q)) =
      ∑ j : Fin 6, proy i j * ∑ k : Fin n, f (j,medio k) := by
  have aux (j : Fin 6) :
      (∑ q : Etiqueta n hn, if hojaFis q = j then proy i j * f (lineaFis q) else 0) =
      proy i j * ∑ k : Fin n, f (j,medio k) := by
    by_cases h : j.val < 2
    · rw [← sum_filter,mul_sum]
      have e (k : Fin n) : ∃ q : Etiqueta n hn, lineaFis q = (j,medio k) := by
        apply ((lineasExactas n hn).2 _).mpr
        simp only [LineaDiscreta,if_pos h]
        exact ⟨k,rfl⟩
      symm
      apply sum_bij (fun k _ => (e k).choose)
      · intro k _
        exact mem_filter.mpr ⟨mem_univ _,congrArg Prod.fst (e k).choose_spec⟩
      · intro k _ l _ he
        apply geoMedioIny hn
        exact congrArg Prod.snd ((e k).choose_spec.symm.trans
          ((congrArg lineaFis he).trans (e l).choose_spec))
      · intro q hq
        have hj := (mem_filter.mp hq).2
        have ht : LineaDiscreta n (j,nodoFis q) := by
          rw [← hj]
          exact ((lineasExactas n hn).2 _).mp ⟨q,rfl⟩
        simp only [LineaDiscreta,if_pos h] at ht
        obtain ⟨k,hk⟩ := ht
        exact ⟨k,mem_univ _,(lineasExactas n hn).1
          ((e k).choose_spec.trans (Prod.ext hj.symm hk.symm))⟩
      · intro k _
        rw [(e k).choose_spec]
    · have he : proy i j = 0 := by
        simp [proy,omegaRC,show j.val ≠ 0 by omega,show j.val ≠ 1 by omega]
      simp [he]
  simp_rw [← aux]
  rw [sum_comm (s:=univ (α:=Fin 6))]
  simp

/-- Para una salida que no distingue las copias, el cambio de
coordenadas produce exactamente los mismos pesos en la malla. -/
theorem filaFisica (P : Perfil) {f : Linea → ℝ} (hf : Comun f)
    (hn : 0 < n) (i : Etiqueta n hn) :
    (∑ q : Etiqueta n hn, Hfis P (lineaFis i) (lineaFis q) * f (lineaFis q)) =
    (∑ j : Fin 6, proy (lineaFis i).1 j * ∑ k : Fin n, f (j,medio k)) +
      ∑ j : Fin 6, masa (lineaFis i).1 j *
        ∑ k ∈ indices n (lineaFis i), valor P f (lineaFis i) j (medio k) := by
  rw [unaFila,desdeCeldas,sumaAxial,sumaCruces P hf hn i]
  rfl


open ReinasExtraccion (nucleoFisicoJ)
open ReinasDoble.Inversa (NucleoL discrepancia)
variable {P : Perfil} {N : NucleoL}

def celda (k : Fin n) : ℝ × ℝ := ((k.val:ℝ)/n,((k.val:ℝ)+1)/n)
def celdas (S : Finset (Fin n)) := S.image celda

theorem inyectiva : Function.Injective (@celda n) := by
  intro k m he
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  have h : (k.val:ℝ)/n = (m.val:ℝ)/n := congrArg Prod.fst he
  exact Fin.ext (by exact_mod_cast (div_left_inj' hp.ne').mp h)

theorem largo (k : Fin n) :
    (celda k).1 < (celda k).2 ∧ (n:ℝ)*((celda k).2-(celda k).1) = 1 := by
  have hp : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  simp only [celda,div_lt_div_iff_of_pos_right hp]
  constructor
  · linarith
  · field_simp

theorem familia (S : Finset (Fin n)) : FamiliaMedia 0 1 n (celdas S) := by
  constructor
  · intro p hp
    obtain ⟨k,_,rfl⟩ := mem_image.mp hp
    have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
    refine ⟨?_,(largo k).1,?_,(largo k).2.trans_le (by norm_num)⟩
    · change (0:ℝ) ≤ (k.val:ℝ)/n
      positivity
    · simp only [celda,div_le_iff₀ hn,one_mul]
      exact_mod_cast k.isLt
  intro p hp q hq t h₁ h₂
  obtain ⟨k,_,rfl⟩ := mem_image.mp hp
  obtain ⟨m,_,rfl⟩ := mem_image.mp hq
  have hn : (0:ℝ) < n := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  simp only [celda,Set.mem_Ioc,div_lt_iff₀ hn,le_div_iff₀ hn] at h₁ h₂
  have e : k.val < m.val + 1 := by exact_mod_cast h₁.1.trans_le h₂.2
  have e' : m.val < k.val + 1 := by exact_mod_cast h₂.1.trans_le h₁.2
  rw [show k = m by omega]

theorem numero (S : Finset (Fin n)) : ((celdas S).card:ℝ) ≤ 1*n := by
  rw [one_mul]
  exact_mod_cast (card_image_le (f:=celda) (s:=S)).trans (show S.card ≤ n by simpa using card_le_univ S)

theorem mallaMedios {l r : ℕ} (hn : 0 < n) (k : Fin n) :
    medio k ∈ Set.Icc ((l:ℝ)/n) ((r:ℝ)/n) ↔ k.val ∈ Ico l r := by
  have hp : (0:ℝ) < n := by positivity
  rw [medio,Set.mem_Icc,div_le_div_iff_of_pos_right hp,div_le_div_iff_of_pos_right hp,mem_Ico]
  constructor
  · rintro ⟨h₁,h₂⟩
    have h : (l:ℝ) < k.val+1 := by linarith
    have h' : (k.val:ℝ) < r := by linarith
    exact ⟨Nat.le_of_lt_succ (by exact_mod_cast h),by exact_mod_cast h'⟩
  · rintro ⟨h₁,h₂⟩
    have h : (l:ℝ) ≤ k.val := by exact_mod_cast h₁
    have h' : (k.val:ℝ)+1 ≤ r := by exact_mod_cast h₂
    constructor <;> linarith

theorem subcelda (hn : 0 < n) (hx : LineaDiscreta n x)
    {q : ℝ × ℝ} (hq : q ∈ celdas (indices n x)) :
    Set.Icc q.1 q.2 ⊆ Set.Icc (a x) (b x) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hq
  obtain ⟨l,r,_,_,hl,hr⟩ := (red hn hx).2
  have h := (mem_filter.mp hk).2
  rw [hl,hr,mallaMedios hn,mem_Ico] at h
  have hp : (0:ℝ) < n := by positivity
  rw [hl,hr]
  apply Set.Icc_subset_Icc <;> simp only [celda,div_le_div_iff_of_pos_right hp]
  · exact_mod_cast h.1
  · exact_mod_cast h.2

def error (S : Finset (Fin n)) (f : ℝ → ℝ) :=
  (n:ℝ)*∑ q ∈ celdas S, defectoMedio f q.1 q.2

theorem errorExacto {S : Finset (Fin n)} {f : ℝ → ℝ} {l r : ℕ}
    (hn : 0 < n) (hlr : l ≤ r) (hr : r ≤ n)
    (he : ∀ k : Fin n, k ∈ S ↔ k.val ∈ Ico l r)
    (hi : ∀ p ∈ celdas S, IntervalIntegrable f volume p.1 p.2) :
    error S f = n * ((1/(n:ℝ)) * (∑ k ∈ S, f (medio k)) - ∫ t in (l:ℝ)/n..(r:ℝ)/n, f t) := by
  have hp : (0:ℝ) < n := by positivity
  let d := fun m : ℕ => (m:ℝ)/n
  have h (k : Fin n) : (celda k).1 = d k.val ∧ (celda k).2 = d (k.val+1) := by
    simp [celda,d]
  have ht : ∀ k ∈ Set.Ico l r, IntervalIntegrable f volume (d k) (d (k+1)) := by
    intro k hk
    let m : Fin n := ⟨k,hk.2.trans_le hr⟩
    have w := hi (celda m) (mem_image_of_mem _ ((he m).mpr (mem_Ico.mpr hk)))
    rw [(h m).1,(h m).2] at w
    exact w
  have hi' : (∑ k ∈ S, ∫ t in (celda k).1..(celda k).2, f t) =
      ∫ t in d l..d r, f t := by
    rw [← intervalIntegral.sum_integral_adjacent_intervals_Ico (a:=d) hlr ht]
    apply Finset.sum_bij (fun k _ => k.val)
    · exact fun k hk => (he k).mp hk
    · exact fun _ _ _ _ e => Fin.ext e
    · intro k hk
      let m : Fin n := ⟨k,(mem_Ico.mp hk).2.trans_le hr⟩
      exact ⟨m,(he m).mpr hk,rfl⟩
    · intro k _
      rw [(h k).1,(h k).2]
  rw [error,celdas,sum_image inyectiva.injOn]
  simp only [defectoMedio,sum_sub_distrib]
  rw [hi',mul_sum (s:=S)]
  congr 2
  apply sum_congr rfl
  intro k _
  have h₁ : (celda k).2 - (celda k).1 = 1/(n:ℝ) := by
    rw [eq_div_iff hp.ne',mul_comm]
    exact (largo k).2
  have h₂ : ((celda k).1+(celda k).2)/2 = medio k := by
    simp only [celda,medio]
    ring
  rw [h₁,h₂]

variable {S : ∀ n : ℕ, Finset (Fin n)} {F : ℕ → ℝ → ℝ}

theorem errorTiende (hf : PesoMedio (fun n => celdas (S n)) F) :
    Tendsto (fun n => error (S n) (F n)) atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n => ?_) hf.2
  rw [Real.norm_eq_abs,error,abs_mul,Nat.abs_cast]
  exact mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

theorem integrableCeldas (hf : PesoMedio (fun n => celdas (S n)) F) (n : ℕ) :
    ∀ q ∈ celdas (S n), IntervalIntegrable (F n) volume q.1 q.2 := by
  obtain ⟨B,_,h⟩ := hf.1
  intro q hq
  exact ContinuousOn.intervalIntegrable_of_Icc ((familia _).1 q hq).2.1.le
    (lipEnIntervalo (h n q hq)).continuousOn

theorem afines {u v c : ℝ} {f : ℝ → ℝ} (hf : ∃ B, Cero u v B f)
    (hc : |c| ≤ 2) (d : ℕ → ℝ)
    (hr : ∀ n, ∀ q ∈ celdas (S n), ∀ t ∈ Set.Icc q.1 q.2, c*t+d n ∈ Set.Icc u v) :
    PesoMedio (fun n => celdas (S n)) (fun n t => f (c*t+d n)) := by
  apply pesoAfinMedio (fun n => familia (S n)) hf.choose_spec d hr
  intro n q hq
  obtain ⟨k,_,rfl⟩ := mem_image.mp hq
  rw [mul_left_comm,(largo k).2,mul_one]
  exact hc

def UniformeHoja (f : Linea → ℝ) :=
  ∀ j, ∃ B : ℝ, Cero (origenHoja j) (finHoja j) B (fun t => f (j,t))

theorem regularCarga (hN : nucleoFisicoJ P N) : UniformeHoja (ReinasFirmada.Doble.carga P N) := by
  obtain ⟨B,hB,_,h₁,h₂⟩ := controlesCarga hN
  intro j
  exact ⟨B,hB,fun _ _ => h₁ _,fun s hs t ht =>
    h₂ j s t ((domHoja _ _).mpr hs) ((domHoja _ _).mpr ht)⟩

theorem pesoSalida (hP : Fisico P) {f : Linea → ℝ} (hf : UniformeHoja f)
    (i j : Fin 6) (s : ℕ → ℝ)
    (hr : ∀ n, ∀ q ∈ celdas (S n), ∀ t ∈ Set.Icc q.1 q.2,
      X (i,s n) t ∈ Set.Icc (0:ℝ) 1 ∧ Y (i,s n) t ∈ Set.Icc (0:ℝ) 1) :
    PesoMedio (fun n => celdas (S n)) (fun n => valor P f (i,s n) j) := by
  have h : |sx i| ≤ 2 ∧ |sy i| ≤ 2 ∧ |sx i - sy i| ≤ 2 ∧ |sx i + sy i| ≤ 2 := by
    fin_cases i <;> norm_num [sx,sy,ax,ay,abs_of_nonneg,abs_of_nonpos]
  have hu := afines (S:=S) hP.r h.1 (fun n => tx (i,s n)) (fun n q hq t ht => (hr n q hq t ht).1)
  have hv := afines (S:=S) hP.c h.2.1 (fun n => ty (i,s n)) (fun n q hq t ht => (hr n q hq t ht).2)
  have hd : PesoMedio (fun n => celdas (S n))
      (fun n t => P.resta (X (i,s n) t - Y (i,s n) t)) := by
    have eq (n : ℕ) (t : ℝ) : X (i,s n) t - Y (i,s n) t =
        (sx i - sy i)*t + (tx (i,s n) - ty (i,s n)) := by simp only [X,Y]; ring
    simp_rw [eq]
    apply afines (S:=S) hP.d h.2.2.1 (fun n => tx (i,s n) - ty (i,s n))
    intro n q hq t ht
    obtain ⟨u,v⟩ := hr n q hq t ht
    rw [← eq]
    constructor <;> linarith [u.1,u.2,v.1,v.2]
  have hs : PesoMedio (fun n => celdas (S n))
      (fun n t => P.suma (X (i,s n) t + Y (i,s n) t)) := by
    have eq (n : ℕ) (t : ℝ) : X (i,s n) t + Y (i,s n) t =
        (sx i + sy i)*t + (tx (i,s n) + ty (i,s n)) := by simp only [X,Y]; ring
    simp_rw [eq]
    apply afines (S:=S) hP.s h.2.2.2 (fun n => tx (i,s n) + ty (i,s n))
    intro n q hq t ht
    obtain ⟨u,v⟩ := hr n q hq t ht
    rw [← eq]
    constructor <;> linarith [u.1,u.2,v.1,v.2]
  have hz : PesoMedio (fun n => celdas (S n)) (fun n t => f (j,z (i,s n) j t)) := by
    apply afines (S:=S) (hf j) (cotasPendiente i j).1 (fun n => origen (i,s n) j)
    intro n q hq t ht
    obtain ⟨u,v⟩ := hr n q hq t ht
    change z (i,s n) j t ∈ Set.Icc (origenHoja j) (finHoja j)
    rw [← salida]
    exact dominioSalida u v j
  have hm := fun n => familia (S n)
  have hn := fun n => numero (S n)
  exact ((hu.producto hv hm hn).producto (hd.producto hs hm hn) hm hn).producto hz hm hn

def resto (n : ℕ) (x : Linea) (F : ℝ → ℝ) :=
  (n:ℝ)*((1/(n:ℝ)) * (∑ k ∈ indices n x, F (medio k)) - ∫ t in a x..b x, F t)

def axial (n : ℕ) (f : Linea → ℝ) (j : Fin 6) :=
  (n:ℝ)*((1/(n:ℝ)) * (∑ k : Fin n, f (j,medio k)) - ∫ t in (0:ℝ)..1, f (j,t))

theorem restoCelda (hn : 0 < n) (hx : LineaDiscreta n x) (g : ℝ → ℝ)
    (hi : ∀ p ∈ celdas (indices n x), IntervalIntegrable g volume p.1 p.2) :
    error (indices n x) g = resto n x g := by
  obtain ⟨l,r,hlr,hr,hl,he⟩ := (red hn hx).2
  unfold resto
  rw [hl,he]
  apply errorExacto hn hlr hr _ hi
  intro k
  simp only [indices,mem_filter,mem_univ,true_and,hl,he,mallaMedios hn]

/-- Se puede cambiar de etiqueta con n. La malla es vacía en los tamaños
en que la etiqueta no pertenece a la hoja elegida. -/
theorem tiendeResto (hP : Fisico P) {f : Linea → ℝ} (hf : UniformeHoja f)
    (w : ℕ → Linea) (hw : ∀ n, 0 < n → LineaDiscreta n (w n)) (i j : Fin 6) :
    Tendsto (fun n => if (w n).1 = i then resto n (w n) (valor P f (w n) j) else 0)
      atTop (𝓝 0) := by
  let T : ∀ n : ℕ, Finset (Fin n) := fun n => if (w n).1 = i then indices n (w n) else ∅
  let u := fun n => (i,(w n).2)
  have hu (n : ℕ) (he : (w n).1 = i) : u n = w n := Prod.ext he.symm rfl
  have hf' : PesoMedio (fun n => celdas (T n)) (fun n => valor P f (u n) j) := by
    apply pesoSalida (S:=T) hP hf i j (fun n => (w n).2)
    intro n q hq t ht
    change X (u n) t ∈ Set.Icc (0:ℝ) 1 ∧ Y (u n) t ∈ Set.Icc (0:ℝ) 1
    by_cases he : (w n).1 = i
    · rw [hu n he]
      simp only [T,if_pos he] at hq
      have hn : 0 < n := by
        obtain ⟨k,_,_⟩ := mem_image.mp hq
        exact Nat.zero_lt_of_lt k.isLt
      exact (pertenece (red hn (hw n hn)).1 t).mp (subcelda hn (hw n hn) hq ht)
    · simp [T,he,celdas] at hq
  refine (errorTiende (S:=T) hf').congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hi := integrableCeldas (S:=T) hf' n
  by_cases he : (w n).1 = i
  · simp only [T,if_pos he,hu n he] at hi ⊢
    exact restoCelda hn (hw n hn) _ hi
  · simp [T,he,error,celdas]

theorem tiendeAxial {f : Linea → ℝ} (hf : UniformeHoja f) (j : Fin 6) (hj : j.val < 2) :
    Tendsto (fun n => axial n f j) atTop (𝓝 0) := by
  have he : origenHoja j = 0 ∧ finHoja j = 1 := by
    fin_cases j <;> norm_num [origenHoja,finHoja,anchoHoja,Fin.ext_iff,geo3val] at hj ⊢
  obtain ⟨B,hB⟩ := hf j
  rw [he.1,he.2] at hB
  let T := fun n : ℕ => univ (α:=Fin n)
  have hp := pesoFijoMedio (fun n => familia (T n)) hB
  refine (errorTiende (S:=T) hp).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hpn : (n:ℝ) ≠ 0 := by positivity
  have hw (k : Fin n) : k ∈ T n ↔ k.val ∈ Ico 0 n := by simp [T,k.isLt]
  have h := errorExacto hn (Nat.zero_le n) le_rfl hw (integrableCeldas (S:=T) hp n)
  simpa only [Nat.cast_zero,zero_div,div_self hpn] using h

def parte (P : Perfil) (f : Linea → ℝ) (n : ℕ) (x : Linea) (j : Fin 6) :=
  proy x.1 j * axial n f j + masa x.1 j * resto n x (valor P f x j)

theorem tiendeParte (hP : Fisico P) {f : Linea → ℝ} (hf : UniformeHoja f)
    (w : ℕ → Linea) (hw : ∀ n, 0 < n → LineaDiscreta n (w n)) (j : Fin 6) :
    Tendsto (fun n => parte P f n (w n) j) atTop (𝓝 0) := by
  have h (i : Fin 6) :
      Tendsto (fun n => if (w n).1 = i then parte P f n (w n) j else 0) atTop (𝓝 0) := by
    have hr := (tiendeResto hP hf w hw i j).const_mul (masa i j)
    have ha : Tendsto (fun n => if (w n).1 = i then proy i j * axial n f j else 0)
        atTop (𝓝 0) := by
      by_cases hj : j.val < 2
      · have ht := ((tiendeAxial hf j hj).const_mul (proy i j)).abs
        rw [mul_zero,abs_zero] at ht
        refine squeeze_zero_norm (fun n => ?_) ht
        rw [Real.norm_eq_abs]
        by_cases e : (w n).1 = i <;> simp [e]
      · have e : proy i j = 0 := by
          simp [proy,omegaRC,show j.val ≠ 0 by omega,show j.val ≠ 1 by omega]
        simp only [e,zero_mul,ite_self]
        exact tendsto_const_nhds
    have hh := ha.add hr
    rw [mul_zero,add_zero] at hh
    refine hh.congr (fun n => ?_)
    unfold parte
    by_cases he : (w n).1 = i <;> simp [he]
  have he := tendsto_finset_sum univ (fun i _ => h i)
  simpa using he

theorem falloEscalado (hN : nucleoFisicoJ P N) (hn : 0 < n) (q : Etiqueta n hn) :
    -((n:ℝ) * fallo P N hn q) =
    ∑ j, parte P (ReinasFirmada.Doble.carga P N) n (lineaFis q) j := by
  let f := ReinasFirmada.Doble.carga P N
  have hx : LineaDiscreta n (lineaFis q) := ((lineasExactas n hn).2 _).mp ⟨q,rfl⟩
  have hi : Integrable (fun y => Hfis P (lineaFis q) y * f y) tab := by
    rw [← hN.choose_spec.1]
    exact (falloEsError hN hn q).1
  have hf (j : Fin 6) : IntervalIntegrable (fun t => f (j,t)) volume (origenHoja j) (finHoja j) := by
    have hj : origenHoja j ≤ finHoja j := by
      unfold finHoja anchoHoja
      split <;> linarith
    exact ContinuousOn.intervalIntegrable_of_Icc hj
      (lipEnIntervalo (regularCarga hN j).choose_spec).continuousOn
  rw [(falloEsError hN hn q).2,discrepancia,hN.choose_spec.1,
    integralFila P f (red hn hx).1 hi hf,filaFisica P (comunCarga hN) hn q]
  simp only [parte,axial,resto,sum_add_distrib]
  have e (A B C : Fin 6 → ℝ) :
      (∑ j, A j * ((n:ℝ)*(1/n * B j - C j))) =
      (n:ℝ)*(1/n * (∑ j, A j * B j) - (∑ j, A j * C j)) := by
    rw [mul_sum,← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,e]
  unfold f
  ring

/-- Un único testigo para la carga máxima en cada tamaño. -/
theorem maximo (hN : nucleoFisicoJ P N) :
    ∃ A : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)*A n) atTop (𝓝 0) ∧
      ∀ {n : ℕ} (hn : 0 < n), 0 ≤ A n ∧ ∀ i, |fallo P N hn i| ≤ A n := by
  have sel (n : ℕ) (hn : 0 < n) : ∃ q : Etiqueta n hn,
      ∀ i, |fallo P N hn i| ≤ |fallo P N hn q| := by
    let q₀ := geoTestigo hn ⟨0,hn⟩ ⟨0,hn⟩ 0
    obtain ⟨q,_,hq⟩ := exists_max_image univ (fun i => |fallo P N hn i|) ⟨q₀,mem_univ _⟩
    exact ⟨q,fun i => hq i (mem_univ _)⟩
  let w := fun n => if hn : 0 < n then lineaFis (sel n hn).choose else ((0,0) : Linea)
  let A := fun n => if hn : 0 < n then |fallo P N hn (sel n hn).choose| else 0
  have hw (n : ℕ) (hn : 0 < n) : LineaDiscreta n (w n) := by
    simp only [w,dif_pos hn]
    exact ((lineasExactas n hn).2 _).mp ⟨_,rfl⟩
  refine ⟨A,?_,?_⟩
  · have ht := (tendsto_finset_sum univ
      (fun j _ => tiendeParte hN.choose (regularCarga hN) w hw j)).abs
    rw [sum_const_zero,abs_zero] at ht
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [w,A,dif_pos hn,← falloEscalado hN,abs_neg,abs_mul,Nat.abs_cast]
  · intro n hn
    simp only [A,dif_pos hn]
    exact ⟨abs_nonneg _,(sel n hn).choose_spec⟩

theorem primerRetorno (hN : nucleoFisicoJ P N) :
    ∃ B : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)*B n) atTop (𝓝 0) ∧
      ∀ {n : ℕ} (hn : 0 < n), 0 ≤ B n ∧ ∀ i, |vuelta P N hn i| ≤ B n := by
  obtain ⟨A,ht,hA⟩ := maximo hN
  obtain ⟨M,C,hM,_,hm⟩ := cotasMalla hN
  refine ⟨fun n => costeD M*A n,?_,?_⟩
  · have h := ht.const_mul (costeD M)
    rw [mul_zero] at h
    exact h.congr (fun n => mul_left_comm _ _ _)
  intro n hn
  obtain ⟨ha,h⟩ := hA hn
  have hz : ReinasGanancia.Filas
      (pasoInv (1/(n:ℝ)) (Hm N hn) - pasoInv (1/(n:ℝ)) (Hm N hn)) (0*(1/(n:ℝ))^2) := by
    intro j
    simp
  exact ⟨mul_nonneg (by unfold costeD; positivity) ha,
    porFilas (defectoDoble (hm hn) le_rfl hz).1 ha h⟩

theorem retornoCelda (hN : nucleoFisicoJ P N) :
    ∃ B : ℕ → ℝ, Tendsto (fun n : ℕ => (n:ℝ)*B n) atTop (𝓝 0) ∧
      ∀ {n : ℕ} (hn : 0 < n), 0 ≤ B n ∧ ∀ p, |regresa P N hn p| ≤ B n := by
  obtain ⟨A,ht,hA⟩ := primerRetorno hN
  refine ⟨fun n => 4*A n,?_,?_⟩
  · have h := ht.const_mul 4
    rw [mul_zero] at h
    exact h.congr (fun n => mul_left_comm _ _ _)
  intro n hn
  obtain ⟨ha,h⟩ := hA hn
  refine ⟨by positivity,?_⟩
  intro p
  unfold regresa
  exact cuatro (fun _ => h _)

end
end ReinasFibras.Fibra
