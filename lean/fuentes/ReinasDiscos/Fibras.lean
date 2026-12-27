import ReinasDiscos.Contactos

namespace ReinasDiscos
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasTramo
open ReinasExtraccion hiding Linea
open ReinasCorrespondencia ReinasUnica ReinasComponentes
open scoped Classical
noncomputable section
set_option maxHeartbeats 200000
set_option maxRecDepth 500
variable {n : ℕ}

open ReinasTaylor

/-- El perfil elevado a una potencia solo sirve para integrar sus pesos.
La ecuación de equilibrio sigue correspondiendo al perfil original. -/
def perfilPot (P : Perfil) (k : ℕ) : Perfil :=
  ⟨fun x => P.fila x ^ k, fun x => P.columna x ^ k,
    fun x => P.resta x ^ k, fun x => P.suma x ^ k⟩

theorem campoPot (P : Perfil) (k : ℕ) (x y : ℝ) :
    campoM (perfilPot P k) x y = (campoM P x y)^k := by
  simp only [campoM,perfilPot,mul_pow]

theorem pesoPot (P : Perfil) (k : ℕ) (i j : Fin n) :
    ReinasEnergia.peso (perfilPot P k) i j = (ReinasEnergia.peso P i j)^k :=
  campoPot P k (medio i) (medio j)

def costePot (p : ℕ) (B : ℝ) : ℕ → ℝ
  | 0 => 1
  | k+1 => 2^(p+1)*costePot p B k*B

theorem costePotPos {B : ℝ} (hb : 0 ≤ B) (p k : ℕ) : 0 ≤ costePot p B k := by
  induction k with
  | zero => exact zero_le_one
  | succ k ih => rw [costePot]; positivity

theorem suavePot {a b B : ℝ} {p : ℕ} {f : ℝ → ℝ} (h : Suave a b p B f) (k : ℕ) :
    Suave a b p (costePot p B k) (fun x => (f x)^k) := by
  induction k with
  | zero => simpa only [costePot,pow_zero,abs_one] using ReinasTaylor.constante a b 1 p
  | succ k ih => simpa only [costePot,pow_succ] using productoSuave ih h

def areaC (a b : ℝ) (f : ℝ → ℝ) : ℝ :=
  if h : ∃ z, Area a b f z then h.choose else 0

theorem areaPrimitivaC {a b : ℝ} {F f : ℝ → ℝ} (hab : a ≤ b)
    (hF : Deriva a b F f) : areaC a b f = F b - F a := by
  have h : Area a b f (F b - F a) :=
    primitivaArea hF ⟨le_rfl,hab⟩ ⟨hab,le_rfl⟩
  have he : ∃ z, Area a b f z := ⟨_,h⟩
  rw [areaC,dif_pos he]
  exact unicaArea he.choose_spec h

def ReglaRectas (P : Perfil) (D : ℝ) : Prop :=
  ∀ {m : ℕ}, 0 < m → ∀ {l r : ℝ} {L : Seccion} {g : Fin m → ℝ},
    0 ≤ l → l ≤ r → r ≤ 1 → |L.sx| ≤ 1 → |L.sy| ≤ 1 →
    (∀ t ∈ Set.Icc l r, L.sx*t+L.tx ∈ Set.Icc (0:ℝ) 1) →
    (∀ t ∈ Set.Icc l r, L.sy*t+L.ty ∈ Set.Icc (0:ℝ) 1) →
    CeldasMargen l r (densidad P L) g →
    |(1/(m:ℝ))*(∑ j, g j) - areaC l r (densidad P L)| ≤ D/(m:ℝ)^2

theorem pagoDeRama {p : Prop} [Decidable p] {v w e : ℝ}
    (hv : 0 ≤ v) (hw : e ≤ w) (ht : ¬p → e ≤ v) :
    e ≤ v + if p then w else 0 := by
  by_cases h : p
  · rw [if_pos h]
    exact hw.trans (le_add_of_nonneg_left hv)
  · rw [if_neg h,add_zero]
    exact ht h

theorem contieneParedC (U : Finset ℝ) (j : Fin n) (x : ℝ)
    (hx : x ∈ U) (hi : (j.val:ℝ)/n < x ∧ x < ((j.val:ℝ)+1)/n) :
    j ∈ U.biUnion (dentroCeldaM n) := by
  apply Finset.mem_biUnion.mpr
  exact ⟨x,hx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,hi⟩⟩

theorem cubreParedC (U : Finset ℝ) (hu : (U.biUnion (dentroCeldaM n)).card ≤ 196) :
    ∃ T : Finset (Fin n), T.card ≤ 196 ∧ ∀ j : Fin n, j ∉ T →
      ∀ x ∈ U, ¬ ((j.val:ℝ)/n < x ∧ x < ((j.val:ℝ)+1)/n) := by
  refine ⟨_,hu,?_⟩
  intro j hj x hx h
  exact hj (contieneParedC U j x hx h)

/-- Por encima de las paredes se usa solamente la cota Lipschitz.
En las demás celdas el punto medio cancela la parte lineal. -/
theorem integraPorRamas (hn : 0 < n) {l r B C : ℝ} {L : Seccion}
    {f : ℝ → ℝ} {g : Fin n → ℝ} (hl : 0 ≤ l) (hlr : l ≤ r) (hr : r ≤ 1)
    (hf : Cero l r B f) (hc : 0 ≤ C)
    (hs : ∀ u v, l ≤ u → u ≤ v → v ≤ r →
      (∀ x ∈ paredesM L, ¬ (u < x ∧ x < v)) → Suave u v 1 C f)
    (hg : CeldasMargen l r f g) :
    |(1/(n:ℝ))*(∑ j, g j) - areaC l r f| ≤ (C+196*B)/(n:ℝ)^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨F,_,hF⟩ := ReinasTaylor.primitiva hlr hf.1 hf.2.2
  let c := fun x : ℝ => min r (max l x)
  let G := fun j : ℕ => F (c ((j:ℝ)/n))
  have ht : (∑ j : Fin n, (G (j.val+1) - G j.val)) = areaC l r f := by
    rw [Fin.sum_univ_eq_sum_range (fun j => G (j+1) - G j),sum_range_sub,
      areaPrimitivaC hlr hF]
    simp only [G,c,div_self hp.ne',max_eq_right (hlr.trans hr),min_eq_left hr,
      Nat.cast_zero,zero_div,max_eq_left hl,min_eq_right hlr]
  rw [← ht,Finset.mul_sum,← Finset.sum_sub_distrib]
  obtain ⟨T,ht,hT⟩ := cubreParedC (n:=n) (paredesM L) (numTocadasM hn L)
  refine sumaMedioM hn T ht B C hf.1 _ ?_
  intro j
  let u := (j.val:ℝ)/n
  let v := ((j.val:ℝ)+1)/n
  let m := ((j.val:ℝ)+1/2)/n
  have hu : u ≤ m := div_le_div_of_nonneg_right (by linarith) hp.le
  have hv : m ≤ v := div_le_div_of_nonneg_right (by linarith) hp.le
  have h := hu.trans hv
  have hd : v-u = 1/(n:ℝ) := by dsimp only [v,u]; ring
  have hm : m = (u+v)/2 := by dsimp only [m,u,v];ring
  simp only [G,Nat.cast_add,Nat.cast_one]
  change |1/(n:ℝ)*g j - (F (c v) - F (c u))| ≤ _
  rcases hg j with ⟨h₁,h₂,h₃⟩ | ⟨h₁,h₂⟩
  · change l ≤ u at h₁
    change v ≤ r at h₂
    change g j = f m at h₃
    have cu : c u = u := by simp only [c,max_eq_right h₁,min_eq_right (h.trans h₂)]
    have cv : c v = v := by simp only [c,max_eq_right (h₁.trans h),min_eq_right h₂]
    rw [cu,cv,h₃,← hd]
    apply pagoDeRama (mul_nonneg hc (pow_nonneg (sub_nonneg.mpr h) 3))
    · rw [show B*(v-u)^2 = (v-u)*(B*(v-u)) by ring]
      exact margenTrozo (m:=m) hF hf.1 hf.2.2 h₁ h₂ ⟨hu,hv⟩
    · intro hj
      exact medioSuaveM hu hv hm (hF.recorte h₁ h₂) (hs u v h₁ h h₂ (hT j hj))
  · have he : c u = c v := by
      rcases h₁ with h₁|h₁
      · change v ≤ l at h₁
        simp only [c,max_eq_left h₁,max_eq_left (h.trans h₁)]
      · simp only [c,min_eq_left (h₁.trans (le_max_right l u)),
          min_eq_left ((h₁.trans h).trans (le_max_right l v))]
    rw [he,h₂,sub_self,mul_zero,sub_zero,abs_zero]
    have hb := hf.1
    exact add_nonneg (by positivity) (by split <;> positivity)

theorem rectasPot {P : Perfil} (hp : Fisico P) (k : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ReglaRectas (perfilPot P k) D := by
  obtain ⟨B,hB⟩ := cotaM hp
  have hb : 0 ≤ B := (hB 0 1 (fun t => t) (fun t => t) (fun _ ht => ht)
    (fun _ ht => ht) (by intro x _ y _;rw [one_mul]) (by intro x _ y _;rw [one_mul])).1
  obtain ⟨Z,hZ,hA⟩ := seccionesAdmisibles hp 1
  let C := ReinasTaylor.precio 1 Z (max 1 (2*1))
  have hc : 0 ≤ C := by unfold C ReinasTaylor.precio; dsimp only; positivity
  refine ⟨costePot 1 C k + 196*costePot 0 B k,add_nonneg (costePotPos hc _ _)
    (mul_nonneg (by norm_num) (costePotPos hb _ _)),?_⟩
  intro m hm l r L g hl hlr hr sx sy hx hy hg
  have lip (s t : ℝ) (h : |s| ≤ 1) : Lip l r 1 (fun x => s*x+t) := by
    intro x _ y _
    rw [show s*y+t - (s*x+t) = s*(y-x) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right h (abs_nonneg _)
  have he : densidad (perfilPot P k) L = fun x => (densidad P L x)^k :=
    funext fun _ => campoPot P k _ _
  have hf : Cero l r B (densidad P L) := hB l r _ _ hx hy (lip _ _ sx) (lip _ _ sy)
  refine integraPorRamas (L:=L) hm hl hlr hr ?_ (costePotPos hc 1 k) ?_ hg
  · rw [he]
    exact suavePot (p:=0) hf k
  · intro u v hu huv hv hlp
    have hw {t : ℝ} (ht : t ∈ Set.Icc u v) : t ∈ Set.Icc l r :=
      ⟨hu.trans ht.1,ht.2.trans hv⟩
    have limpio : SeccionLimpia 1 u v L :=
      limpiaM huv (fun t ht => hx t (hw ht)) (fun t ht => hy t (hw ht)) hlp
    have hs : Suave u v 1 C (densidad P L) := ReinasTaylor.pesoFisico (hA huv sx sy limpio)
    rw [he]
    exact suavePot hs k

def filaC (P : Perfil) (x : ℝ) := areaC 0 1 (campoM P x)
def columnaC (P : Perfil) (y : ℝ) := areaC 0 1 (fun x => campoM P x y)
def diferenciaC (P : Perfil) (d : ℝ) :=
  areaC (max 0 (-d)) (min 1 (1-d)) (fun y => campoM P (d+y) y)
def sumaC (P : Perfil) (s : ℝ) :=
  areaC (max 0 (s-1)) (min 1 s) (fun y => campoM P (s-y) y)
def cuatroAreas (P : Perfil) (x y : ℝ) :=
  filaC P x + columnaC P y + diferenciaC P (x-y) + sumaC P (x+y)

section Margenes
variable {P : Perfil} {D : ℝ}

theorem densidadRectaC (Q : Perfil) (L : Seccion) :
    densidad Q L = fun z => campoM Q (L.sx*z+L.tx) (L.sy*z+L.ty) := rfl

theorem reglaFila (h : ReglaRectas P D) (hn : 0 < n) {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |(1/(n:ℝ))*(∑ j : Fin n, campoM P x (medio j)) - filaC P x| ≤ D/(n:ℝ)^2 := by
  have s := h hn (l:=0) (r:=1) (L:=⟨0,x,1,0⟩) (g:=fun j => campoM P x (medio j))
    le_rfl zero_le_one le_rfl (by norm_num) (by norm_num)
  simp only [densidadRectaC,zero_mul,one_mul,add_zero,zero_add] at s
  exact s (fun _ _ => hx) (fun _ ht => ht)
    (fun j => Or.inl ⟨(marCelda j).1,(marCelda j).2,rfl⟩)

theorem reglaColumna (h : ReglaRectas P D) (hn : 0 < n) {y : ℝ} (hy : y ∈ Set.Icc (0:ℝ) 1) :
    |(1/(n:ℝ))*(∑ i : Fin n, campoM P (medio i) y) - columnaC P y| ≤ D/(n:ℝ)^2 := by
  have s := h hn (l:=0) (r:=1) (L:=⟨1,0,0,y⟩) (g:=fun i => campoM P (medio i) y)
    le_rfl zero_le_one le_rfl (by norm_num) (by norm_num)
  simp only [densidadRectaC,zero_mul,one_mul,add_zero,zero_add] at s
  exact s (fun _ ht => ht) (fun _ _ => hy)
    (fun i => Or.inl ⟨(marCelda i).1,(marCelda i).2,rfl⟩)

theorem reglaDiferencia (h : ReglaRectas P D) (hn : 0 < n) (k : Fin (2*n)) :
    |(1/(n:ℝ))*fibraOblicua idD (ReinasEnergia.peso P) k -
      diferenciaC P ((k.val:ℝ)/n-1)| ≤ D/(n:ℝ)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hk : (k.val:ℝ)/n ∈ Set.Icc (0:ℝ) 2 :=
    ⟨by positivity,(div_le_iff₀ hn').mpr (by exact_mod_cast k.isLt.le)⟩
  let d := (k.val:ℝ)/n-1
  have h₁ : -1 ≤ d := by dsimp only [d]; linarith only [hk.1]
  have h₂ : d ≤ 1 := by dsimp only [d]; linarith only [hk.2]
  have hLR : max 0 (-d) ≤ min 1 (1-d) :=
    max_le (le_min zero_le_one (by linarith)) (le_min (by linarith) (by linarith))
  have hm {t : ℝ} (ht : t ∈ Set.Icc (max 0 (-d)) (min 1 (1-d))) :
      d+t ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨ha,hb⟩ := max_le_iff.mp ht.1
    obtain ⟨hc,he⟩ := le_min_iff.mp ht.2
    exact ⟨⟨by linarith,by linarith⟩,ha,hc⟩
  have s := h hn (L:=⟨1,d,1,0⟩)
    (g:=fun j => ∑ i, if idD i j = k then ReinasEnergia.peso P i j else 0)
    (le_max_left _ _) hLR (min_le_left _ _) (by norm_num) (by norm_num)
  have hd : ∀ z : ℝ, z+d=d+z := fun z => add_comm z d
  have he (Q : Perfil) (L : Seccion) :
      densidad Q L = fun z => campoM Q (L.sx*z+L.tx) (L.sy*z+L.ty) := rfl
  simp only [he,one_mul,add_zero,hd] at s
  rw [fibraOblicua,sum_comm]
  exact s (fun _ ht => (hm ht).1) (fun _ ht => (hm ht).2) (marD P k)

theorem reglaSuma (h : ReglaRectas P D) (hn : 0 < n) (k : Fin (2*n)) :
    |(1/(n:ℝ))*fibraOblicua idA (ReinasEnergia.peso P) k -
      sumaC P ((k.val:ℝ)/n)| ≤ D/(n:ℝ)^2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  let q := (k.val:ℝ)/n
  have h₁ : 0 ≤ q := by unfold q; positivity
  have h₂ : q ≤ 2 := (div_le_iff₀ hn').mpr (by exact_mod_cast k.isLt.le)
  have hLR : max 0 (q-1) ≤ min 1 q :=
    max_le (le_min zero_le_one h₁) (le_min (by linarith) (by linarith))
  have hm {t : ℝ} (ht : t ∈ Set.Icc (max 0 (q-1)) (min 1 q)) :
      q-t ∈ Set.Icc (0:ℝ) 1 ∧ t ∈ Set.Icc (0:ℝ) 1 := by
    obtain ⟨ha,hb⟩ := max_le_iff.mp ht.1
    obtain ⟨hc,he⟩ := le_min_iff.mp ht.2
    exact ⟨⟨by linarith,by linarith⟩,ha,hc⟩
  have s := h hn (L:=⟨-1,q,1,0⟩)
    (g:=fun j => ∑ i, if idA i j = k then ReinasEnergia.peso P i j else 0)
    (le_max_left _ _) hLR (min_le_left _ _) (by norm_num) (by norm_num)
  have hq : ∀ z : ℝ, -z+q=q-z := by intro z;ring
  have he (Q : Perfil) (L : Seccion) :
      densidad Q L = fun z => campoM Q (L.sx*z+L.tx) (L.sy*z+L.ty) := rfl
  simp only [he,one_mul,neg_one_mul,add_zero,hq] at s
  rw [fibraOblicua,sum_comm]
  exact s (fun _ ht => (hm ht).1) (fun _ ht => (hm ht).2) (marA P k)

theorem errorCuatroAreas (h : ReglaRectas P D) (hn : 0 < n) (p : PuntoV n) :
    |margenContacto (ReinasEnergia.peso P) p -
      cuatroAreas P (medio p.1) (medio p.2)| ≤ 4*D/(n:ℝ)^2 := by
  have hn' : 0 < (n:ℝ) := by positivity
  have hd := reglaDiferencia h hn (idD p.1 p.2)
  have ha := reglaSuma h hn (idA p.1 p.2)
  have ht : p.2.val ≤ n + p.1.val := by omega
  have hd' : ((idD p.1 p.2).val:ℝ)/n-1 = medio p.1 - medio p.2 := by
    simp only [idD,Nat.cast_sub ht,Nat.cast_add,medio]
    field_simp
    ring
  have ha' : ((idA p.1 p.2).val:ℝ)/n = medio p.1 + medio p.2 := by
    simp only [idA,Nat.cast_add,Nat.cast_one,medio]
    ring
  rw [hd'] at hd
  rw [ha'] at ha
  have hr := reglaFila h hn (marCentro p.1)
  have hc := reglaColumna h hn (marCentro p.2)
  rw [margenContacto,porFamilias hn,cuatroAreas,mul_add,mul_add,mul_add,
    add_sub_add_comm,add_sub_add_comm,add_sub_add_comm]
  refine (abs_add_le _ _).trans ?_
  refine (add_le_add ((abs_add_le _ _).trans (add_le_add
    ((abs_add_le _ _).trans (add_le_add hr hc)) hd)) ha).trans_eq ?_
  ring

end Margenes

def contactoIntegrado (P : Perfil) (X : MatV n) :=
  promedioPlano fun p : PuntoV n =>
    3*factorParV (ReinasEnergia.peso P) X p (21/4) *
      cuatroAreas (perfilPot P 2) (medio p.1) (medio p.2)

theorem costeContactoIntegrado {P : Perfil} {D B : ℝ}
    (h : ReglaRectas (perfilPot P 2) D) (hn : 0 < n) (X : MatV n)
    (hb : ∀ p, |factorParV (ReinasEnergia.peso P) X p (21/4)| ≤ B) :
    |mediaTresV (ReinasEnergia.peso P) X - contactoIntegrado P X| ≤ (3*B)*(4*D)/(n:ℝ)^2 := by
  have hq : (fun i j : Fin n => (ReinasEnergia.peso P i j)^2) =
      ReinasEnergia.peso (perfilPot P 2) := funext fun i => funext fun j => (pesoPot P 2 i j).symm
  rw [mediaPorMargen hn,hq,contactoIntegrado,mul_div_assoc]
  apply precioMargen hn _ (errorCuatroAreas h hn)
  intro p
  rw [abs_mul,abs_of_pos (show (0:ℝ)<3 by norm_num)]
  exact mul_le_mul_of_nonneg_left (hb p) (by norm_num)

/-- Solo se necesita acotar el peso exterior. El perfil del integrando
interior puede sustituirse por sus cuatro integrales antes de amplificar. -/
theorem cotaFactorExterior {r s : ∀ n, Fin n → Fin n → ℝ} {X Y : ∀ n, MatV n}
    (h : CercanasV r s X Y) (a : ℝ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n : ℕ in atTop, ∀ p, |factorParV (s n) (Y n) p a| ≤ B := by
  obtain ⟨hr,hd,he⟩ := h
  have hu := cambiaIndicesPV he (fun _ p _ => p) (fun _ p _ => p)
  have hf : ParalelasV (fun n p _ => factorParV (r n) (X n) p a)
      (fun n p _ => factorParV (s n) (Y n) p a) :=
    sumaPV (productoPV (fijaPV a) (cuadradoPV hr))
      (productoPV (productoPV (restaPV hu hd) hr) (fijaPV (1/2)))
  obtain ⟨A,B,ha,hb,hf⟩ := hf
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with n hn h₀
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast h₀
  intro p
  obtain ⟨hx,hy⟩ := hn p p
  have ht := abs_sub (factorParV (r n) (X n) p a)
    (factorParV (r n) (X n) p a - factorParV (s n) (Y n) p a)
  rw [sub_sub_cancel] at ht
  exact ht.trans (add_le_add hx (hy.trans (div_le_self hb (one_le_pow₀ hn'))))

def amplificadaC (P : Perfil) (X : MatV n) :=
  mediaDosV (ReinasEnergia.peso P) X - contactoIntegrado P X - mediaCuatroV (ReinasEnergia.peso P) X

theorem precioCuatroFibras :
    ∃ (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio) (K : ℝ),
      nucleoFisicoJ P N ∧ 0 ≤ K ∧ ∀ᶠ n : ℕ in atTop,
      |casillasFisicasV (corta nucleoV.J 1 n) -
        amplificadaC P (cortaPerfilV P N.J n)| ≤ K/(n:ℝ)^2 := by
  obtain ⟨P,N,hN,h⟩ := comparaMuestreoV
  obtain ⟨K,hk,hK⟩ := precioMediasV h
  obtain ⟨B,hb,hB⟩ := cotaFactorExterior h (21/4)
  obtain ⟨D,hd,hD⟩ := rectasPot hN.choose 2
  refine ⟨P,N,K+(3*B)*(4*D),hN,by positivity,?_⟩
  filter_upwards [hK,hB,eventually_ge_atTop 1] with n h₁ h₂ h₀
  have hn : 0 < n := by omega
  let X := cortaPerfilV P N.J n
  have ht := costeContactoIntegrado hD hn X h₂
  rw [tresDimensionesV hn,add_div]
  refine (abs_sub_le _ (tresMediasV (ReinasEnergia.peso P) X) _).trans (add_le_add h₁ ?_)
  rw [amplificadaC,tresMediasV,sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,abs_sub_comm]
  exact ht

def mallaFibras (P : Perfil) (J : Linea → Linea → ℝ) (n : ℕ) :=
  (n:ℝ)*amplificadaC P (cortaPerfilV P J n) + cuboSegundoV (corta nucleoV.J 1 n)

theorem limiteCuatroFibras :
    ∃ (P : Perfil) (N : Nucleo Linea ReinasL2.Espacio), nucleoFisicoJ P N ∧
      Tendsto (fun n => mallaV nucleoV.J n - mallaFibras P N.J n) atTop (𝓝 0) := by
  obtain ⟨P,N,K,hN,_,h⟩ := precioCuatroFibras
  refine ⟨P,N,hN,?_⟩
  have h0 : Tendsto (fun n : ℕ => K/(n:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun n : ℕ => (n:ℝ) * (casillasFisicasV (corta nucleoV.J 1 n) -
      amplificadaC P (cortaPerfilV P N.J n))) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ h0
    filter_upwards [h,eventually_ge_atTop 1] with n hn h₀
    have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos hn']
    refine (mul_le_mul_of_nonneg_left hn hn'.le).trans_eq ?_
    field_simp
    ring
  have ht := limiteCasillasFisicasV.add hm
  rw [add_zero] at ht
  apply ht.congr'
  filter_upwards with n
  unfold mallaFibras
  ring

def perfilIntegradoC := limiteCuatroFibras.choose
def nucleoIntegradoC := limiteCuatroFibras.choose_spec.choose

theorem fisicoIntegradoC : nucleoFisicoJ perfilIntegradoC nucleoIntegradoC :=
  limiteCuatroFibras.choose_spec.choose_spec.1

def juntaFibras (s : ℝ) (n : ℕ) :=
  mallaFibras perfilIntegradoC nucleoIntegradoC.J n - n*s

theorem restoJuntaC (s : ℝ) :
    Tendsto (fun n => juntaPerfil s n - juntaFibras s n) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun n => mallaV nucleoV.J n -
      mallaFibras perfilIntegradoC nucleoIntegradoC.J n) atTop (𝓝 0) :=
    limiteCuatroFibras.choose_spec.choose_spec.2
  have h := h₁.sub (restoMuestreado s)
  rw [sub_zero] at h
  apply h.congr'
  filter_upwards with n
  unfold juntaFibras
  ring

theorem juntaFibrasIff (s b : ℝ) :
    Tendsto (juntaPerfil s) atTop (𝓝 b) ↔
      Tendsto (juntaFibras s) atTop (𝓝 b) := by
  constructor
  · intro h
    have h' := h.sub (restoJuntaC s)
    rw [sub_zero] at h'
    simpa only [sub_sub_cancel] using h'
  · intro h
    have h' := (restoJuntaC s).add h
    rw [zero_add] at h'
    simpa only [sub_add_cancel] using h'

end
end ReinasDiscos
