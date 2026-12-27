import ReinasC2Gamma
import ReinasPuente.Torres

/-! Sin inserciones, toda rama lee el mismo coeficiente del tablero de
torres de lado uno. El argumento conserva la marca y la suma firmada. -/
namespace ReinasC2Campo.Marca
open Finset ReinasCorrespondencia ReinasUnica ReinasInserta ReinasRecorte
open ReinasExtraccion hiding lee leeSuma
open ReinasRamas ReinasRefina ReinasComponentes ReinasDiscos ReinasMetas.Exterior
open ReinasConjunto ReinasCoste ReinasUnion ReinasOperador
open ReinasC2Paso ReinasC2Gamma ReinasC2Avance
open ReinasMetas.Puertos (aristaInicial lecturaCero sinNombresCoste)
open ReinasCierreDos.Borde (bajoU bajoV)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3200000
set_option maxRecDepth 3200

variable {n s J p : ℕ} {b B K r : ℝ} {D L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r D L R C w)

def origen (n s : ℕ) (R C : Finset ℕ) :=
  dTorres (soporte n R) (soporte n C) (s:ℝ)

theorem campo (i j : ReinasExtraccion.Linea) :
    campoZ (Balance.motor Y).etiquetas i j 0 = (origen n s R C i j : ℂ) := by
  refine (aristaInicial (soporte n L) (eTorres (soporte n R) (soporte n C) s)
    (tramosTorres (soporte n R) (soporte n C) s) (Ensamble.indice Y)
    (ordenInsercion J n) i j).trans ?_
  simp [totalPaq,eTorres,atomoPaq,origen]

include Y in
theorem familias (i j : ReinasExtraccion.Linea) (hi : i ∈ soporte n L) (hj : j ∈ soporte n L) :
    origen n s R C i j = campoTorres s i j := by
  rcases ReinasFisica.Ordinarios.ejes Y with ⟨h₁,h₂⟩|⟨h₁,h₂⟩ <;>
    simp only [origen,dTorres,filaT,h₁,h₂,Extremos.filaSoporte hi,Extremos.filaSoporte hj,
      Extremos.columnaSoporte hi,Extremos.columnaSoporte hj,campoTorres] <;>
    cases i.1 <;> cases j.1 <;> simp [neg_div]

theorem plano :
    Extremos.Plano (tableroZ (Balance.motor Y).T (fun _ _ => 0) (origen n s R C)) s := by
  refine ⟨fun _ _ => rfl,rfl,?_,?_⟩
  · intro F hF
    change (((soporte n L).filter (fun i => i.1 = F)).image Prod.snd).card = s
    rw [card_image_of_injOn]
    · rcases ReinasUnion.Vacio.familia Y F hF with h|h
      · rw [h,ReinasMetas.Exterior.cardinal,Y.H.nr]
      · rw [h,ReinasMetas.Exterior.cardinal,Y.H.nc]
    intro x hx y hy he
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) he
  · intro i j hi hj
    exact familias Y i j ((Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) i).mp hi)
      ((Extremos.vivaEnTablero (n:=n) (s:=s) (L:=L) j).mp hj)

theorem peso (d : Diagrama) (hv : d.Valido) (g : ℕ) (hg : d.coste = (g:ℤ)) :
    (s:ℂ)^g * Ensamble.inventario Y d (Ensamble.matrizRama Y) 0 g =
    (ReinasCoste.valor (torresLazos 1) d : ℂ) := by
  have hx : ∀ F i j, sitioZ (Balance.motor Y).etiquetas F i j 0 = ((0:ℝ):ℂ) := by
    intro F i j
    simp [sitioZ,genera]
  rw [← Ensamble.redFinita Y d hv,ordenes,lecturaCero _ hv hg,
    contraccionEnReal (a:=fun _ _ => 0) hx (campo Y) d,
    Extremos.valorPlano (plano Y) (Extremos.torresPlano s) hv,
    ← Complex.ofReal_natCast,← Complex.ofReal_pow,← Complex.ofReal_mul,
    ReinasPuente.Fondo.escalaDiagrama hv hg Y.hs]

theorem descarta (j g : ℕ) (hne : j ≠ g) :
    Ensamble.sector Y (sumasFinitas j (Balance.motor Y).T).2.choose 0 g = 0 := by
  unfold Ensamble.sector
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hv,_,_,hc⟩ := ((sumasFinitas j _).2.choose_spec.1 d).mp hd
  rw [← Ensamble.redFinita Y d hv]
  unfold porGrados
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨ha,hg⟩ := Prod.mk.inj (show
    (gradoSitios (fichasRed (Balance.motor Y).etiquetas d i),
      gradoAuxiliar (fichasRed (Balance.motor Y).etiquetas d i)) = (0,g) from
    (mem_filter.mp hi).2)
  have := sinNombresCoste _ hv ha
  omega

theorem sector (g : ℕ) :
    (s:ℂ)^g * Ensamble.sector Y (sumasFinitas g (Balance.motor Y).T).2.choose 0 g =
    (ReinasCoste.V g (torresLazos 1) : ℂ) := by
  have ht := (sumasFinitas g (Balance.motor Y).T).2.choose_spec
  have hu := (sumasFinitas g (torresLazos 1)).2.choose_spec
  rw [Ensamble.sector,mul_sum,hu.2,Complex.ofReal_sum]
  refine sum_congr (Finset.ext fun d => (ht.1 d).trans (hu.1 d).symm) fun d hd => ?_
  obtain ⟨hv,_,_,hc⟩ := (hu.1 d).mp hd
  exact peso Y d hv g hc

theorem universal (g : ℕ) (hg : 2 ≤ g) :
    Ensamble.marcadas Y 0 g = (ReinasCoste.V g (torresLazos 1) : ℂ) := by
  cases g with
  | zero => omega
  | succ j =>
    dsimp only [Ensamble.marcadas]
    rw [if_neg (show ¬ (j+1 = 0 ∨ 0 = (1:ℕ)) by omega),
      if_neg (show ¬ ((0:ℕ) = 0 ∧ j+1 = 1) by omega),
      if_neg (show ¬ ((0:ℕ) = 2 ∧ j+1 = 1) by omega),sum_eq_single j]
    · exact sector Y _
    · intro k _ hk
      exact descarta Y _ _ (by omega)
    · exact fun h => (h (mem_range.mpr (by omega))).elim

open ReinasPuente.Fondo (Ax escalar coef)

/-- Sólo nudos axiales, con la marca única y sin etiquetas de líneas. -/
def nudos (g : ℕ) : Finset Diagrama :=
  (sumasFinitas g (torresLazos 1)).2.choose.filter fun d =>
    d.q = 0 ∧ ∀ i : Fin d.m, Ax (d.fam i)

theorem escalarV (g : ℕ) :
    ReinasCoste.V g (torresLazos 1) = ∑ d ∈ nudos g, escalar d := by
  have hu := (sumasFinitas g (torresLazos 1)).2.choose_spec
  rw [hu.2,nudos,sum_filter]
  refine sum_congr rfl fun d hd => ?_
  have hv := ((hu.1 d).mp hd).1
  by_cases hq : d.q = 0
  · rw [ReinasPuente.Fondo.sumaAxial hv hq (by decide : 0 < (1:ℕ))]
    simp only [Nat.cast_one,one_pow,one_mul,div_one]
    split
    · rfl
    next hn =>
      have hc : coef d = 0 := by
        by_contra he
        exact hn ⟨hq,ReinasPuente.Fondo.esAxial hv hq he⟩
      simp [escalar,hc]
  · simp [hq,ReinasPuente.Fondo.nulo hq]

/-- Se incorpora la frontera cúbica ya evaluada en el proyecto. -/
def firma : ℕ → ℂ
  | 0 => 0
  | 1 => 3/8
  | g+2 => ((∑ d ∈ nudos (g+2), escalar d : ℝ) : ℂ)

theorem firmaRama (g : ℕ) (h : ¬ bajoV 0 g) :
    Ensamble.marcadas Y 0 g = firma g := by
  have hg : 2 ≤ g := by unfold bajoV at h; omega
  rw [universal Y g hg,escalarV]
  match g with
  | 0 | 1 => omega
  | _+2 => rfl

open ReinasMarca

/-- Momento desnudo tras extraer la única variable del centro. -/
def centro (g : ℕ) : ℂ := (wick (varV * PowerSeries.coeff PolVW (2*g+1)
  (expFis accionVW)) : ℂ)

theorem observa (g : ℕ) : diferenciaW 0 (g+1) = centro g := by
  rw [diferenciaCentro,leeW,show 2*(g+1) = 2*g+1+1 by omega,
    PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_C_mul,pow_zero,mul_one]
  rfl

section Apertura
open PowerSeries

/-- Nudo axial de valencia k+3. Se han sumado todas las elecciones
del puerto que toca la marca, quedando k+2 puertos numerados. -/
def nudo (k : ℕ) : PolVW :=
  (-(varV + varW))^(k+2) + (-(varV - varW))^(k+2)

theorem abreLado (P : PolVW) (hP : Polynomial.derivative P = 1) (k : ℕ) :
    coeff PolVW (k+1) (dv (ReinasMarca.lado P)) = (-P)^(k+2) := by
  have h := congrArg (coeff PolVW (k+1+1)) (derivLado P hP)
  rw [coeff_succ_X_mul,map_add,map_sub,invEje,coeff_mk,coeff_one,
    if_neg (Nat.succ_ne_zero _),coeff_succ_X_mul,coeff_C,if_neg (Nat.succ_ne_zero _),
    sub_zero,add_zero] at h
  exact h

theorem deriva (k : ℕ) : coeff PolVW (k+1) (dv accionVW) = nudo k := by
  rw [accionVW,dvMas,map_add,abreLado _ derivR,abreLado _ derivC,nudo]

theorem extraeV (P : PolVW) :
    wick (varV * P) = wick (Polynomial.derivative P) / 4 := by
  have h := wick_ibp P
  rw [wick_resta,mul_assoc,show (4:PolVW) = ((4:ℕ):PolVW) by norm_num,wick_nat] at h
  change wick (Polynomial.X * P) = _
  norm_num at h
  linarith

def abierta (g : ℕ) : ℝ :=
  (∑ k ∈ range (2*g+1), wick (nudo k * coeff PolVW (2*g-k) (expFis accionVW))) / 4

theorem abreCentro (g : ℕ) : centro g = (abierta g : ℂ) := by
  have hz : coeff PolVW 0 (dv accionVW) = 0 := by
    rw [leeDv,coeff_zero_eq_constantCoeff_apply,inicialAccion,map_zero]
  have h (l : ℕ) : coeff PolVW (l+1) (dv (expFis accionVW)) =
      ∑ k ∈ range (l+1), nudo k * coeff PolVW (l-k) (expFis accionVW) := by
    rw [dvExpFis inicialAccion,mul_comm,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ']
    simp only [hz,zero_mul,add_zero,deriva,Nat.succ_sub_succ_eq_sub]
  rw [centro,extraeV,← leeDv,h,abierta]
  have aux (m : ℕ) (f : ℕ → PolVW) : wick (∑ k ∈ range m, f k) = ∑ k ∈ range m, wick (f k) :=
    map_sum wickLineal f (range m)
  rw [aux]

/-- Con el nudo en cualquiera de los dos ejes, la identidad de su
misma familia y los dos campos firman juntos el factor gaussiano. -/
theorem factorMarca (F : Fam) (hF : Ax F) :
    (1 - campoTorres 1 (.R,0) (F,0) - campoTorres 1 (.C,0) (F,0)) / 2 =
      (1:ℝ)/4 := by
  rcases hF with rfl|rfl <;> simp [campoTorres] <;> norm_num

end Apertura

/-- La componente que contiene la marca deja un momento sin marca en
el complemento. Es una identidad universal de dos variables reales. -/
def Componentes (G : ℕ) : Prop :=
  ∀ g, 1 ≤ g → g < G →
    (abierta g : ℂ) = ∑ j ∈ range (g+2), firma j * brutoW 0 (g+1-j)

theorem reconstruye {G : ℕ} (hc : Componentes G) (R : Finset ℕ) (k g : ℕ)
    (hk : g < k) (hg : g ≤ G) :
    Interior.inicial R (Interior.marca R) k g = firma g := by
  induction k generalizing g with
  | zero => omega
  | succ k ih =>
    rw [Interior.inicial]
    have he : (∑ j ∈ range g, Interior.inicial R (Interior.marca R) k j *
        Interior.axial R ∅ (g-j)) = ∑ j ∈ range g, firma j * brutoW 0 (g-j) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [ih j (by omega) (by omega)]
      simp [Interior.axial,cuentaFila]
    rw [he,Interior.marca,show cuentaFila R ∅ = 0 by simp [cuentaFila]]
    match g with
    | 0 => simp [diferenciaCero,firma]
    | 1 => simp [valorUno,firma]
    | m+2 =>
      have hh := hc (m+1) (by omega) (by omega)
      rw [sum_range_succ,Nat.sub_self,brutoInicial,mul_one] at hh
      rw [observa,abreCentro,hh,add_sub_cancel_left]

theorem sinSitios {G : ℕ} (hc : Componentes G) (g : ℕ) (hg : g ≤ G) (h : ¬ bajoV 0 g) :
    Interior.inicial R (Interior.marca R) (g+1) g = Ensamble.marcadas Y 0 g :=
  (reconstruye hc R _ g (Nat.lt_succ_self g) hg).trans (firmaRama Y g h).symm

section Margenes
open ReinasFibras.Insercion (caminoDeRama)
open Raiz (activos evalua Respuesta fuenteU fuenteV redU redV)
open Filter Topology

/-- Diferenciación del margen de cualquier línea viva a todo orden positivo. -/
theorem margen (i : ℕ) (hi : i ∈ L) (k : ℕ) :
    (∑ e ∈ activos n D L with i ∈ e, escalon (2*r) (viva L Y.x e) k) = 0 := by
  have h : (fun z => ∑ e ∈ ramaFila (catalogo n D) L i, viva L Y.x e z)
      =ᶠ[𝓝 0] (fun _ => (1:ℂ)) := Y.hm.mono fun _ hm => margenVivo hm i hi
  have t := jetCongr h (k+1)
  rw [ReinasExtraccion.jetFinito (ramaFila (catalogo n D) L i) (viva L Y.x)
    (fun e he => (caminoDeRama Y).pesos e (mem_filter.mp he).1),jetConstante] at t
  change (∑ e ∈ ramaFila (catalogo n D) L i, escalon (2*r) (viva L Y.x e) k) = 0
  simp only [escalon,← mul_sum,t,mul_zero]

def lineal (u : ℕ → ℕ → ℕ → ℂ) : Respuesta :=
  fun e a g => ∑ i ∈ e, u i a g

/-- La respuesta a cualquier potencial de líneas desaparece antes de
hacer las sumas entre grados. -/
theorem anula (u : ℕ → ℕ → ℕ → ℂ) (a g : ℕ) : evalua Y a g (lineal u) = 0 := by
  change (∑ e ∈ activos n D L, ∑ k ∈ range (a+1),
    (((k:ℂ)+1) * escalon (2*r) (viva L Y.x e) k) * lineal u e (a-k) g) = 0
  rw [sum_comm]
  refine sum_eq_zero fun k _ => ?_
  have he (e : Finset ℕ) (he : e ∈ activos n D L) :
      lineal u e (a-k) g = ∑ i ∈ L, if i ∈ e then u i (a-k) g else 0 := by
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr (mem_filter.mp he).2]
    rfl
  rw [sum_congr rfl (fun e he' => congrArg
    ((((k:ℂ)+1) * escalon (2*r) (viva L Y.x e) k) * ·) (he e he'))]
  simp only [mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_eq_zero fun i hi => ?_
  rw [← sum_filter,← sum_mul,← mul_sum,margen Y i hi k,mul_zero,zero_mul]

/-- Se fija una fila y una columna para las diferencias mixtas. -/
def ajuste (R C : Finset ℕ) (x y : ℕ) (F : Respuesta) (i a g : ℕ) :=
  if i ∈ R then F {i,y} a g else
  if i ∈ C then F {x,i} a g - F {x,y} a g else F {i} a g

def mixta (R C : Finset ℕ) (x y : ℕ) (F : Respuesta) :=
  F - lineal (ajuste R C x y F)

theorem proyecta (x y a g : ℕ) (F : Respuesta) :
    evalua Y a g (mixta R C x y F) = evalua Y a g F := by
  rw [mixta,map_sub,anula,sub_zero]

theorem vacante (x y a g i : ℕ) (F : Respuesta) (hi : i ∉ R) (hj : i ∉ C) :
    mixta R C x y F {i} a g = 0 := by
  simp [mixta,lineal,ajuste,hi,hj]

theorem torre (x y a g i j : ℕ) (F : Respuesta) (hd : Disjoint R C)
    (hi : i ∈ R) (hj : j ∈ C) :
    mixta R C x y F {i,j} a g =
      F {i,j} a g - F {i,y} a g - F {x,j} a g + F {x,y} a g := by
  have hn := disjoint_left.mp hd.symm hj
  have hne : i ≠ j := fun h => hn (h ▸ hi)
  simp [mixta,lineal,ajuste,hi,hj,hn,hne]
  ring

def borde (R C : Finset ℕ) (x y : ℕ) (e : Finset ℕ) : Prop :=
  (∃ i, i ∉ R ∧ i ∉ C ∧ e = {i}) ∨
  (∃ i ∈ R, ∃ j ∈ C, (i = x ∨ j = y) ∧ e = {i,j})

def interior (n : ℕ) (D L R C : Finset ℕ) (x y : ℕ) :=
  (activos n D L).filter (fun e => ¬ borde R C x y e)

def suma (x y a g : ℕ) (F : Respuesta) : ℂ :=
  ∑ e ∈ interior n D L R C x y, ∑ k ∈ range (a+1),
    (((k:ℂ)+1) * escalon (2*r) (viva L Y.x e) k) * mixta R C x y F e (a-k) g

theorem reduce (x y a g : ℕ) (F : Respuesta) :
    suma Y x y a g F = evalua Y a g F := by
  rw [← proyecta Y x y a g F]
  refine sum_subset (filter_subset _ _) fun e he h => ?_
  have hb : borde R C x y e := by
    by_contra hh
    exact h (mem_filter.mpr ⟨he,hh⟩)
  refine sum_eq_zero fun k _ => mul_eq_zero_of_right _ ?_
  rcases hb with ⟨i,hi,hj,rfl⟩|⟨i,hi,j,hj,hxy,rfl⟩
  · exact vacante _ _ _ _ _ _ hi hj
  rw [torre _ _ _ _ _ _ _ Y.H.separa hi hj]
  rcases hxy with rfl|rfl <;> ring

end Margenes

open Raiz (fuenteU fuenteV redU redV)

def Firmadas (x y : ℕ) : Prop :=
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, ¬ bajoU a g → suma Y x y a g (fuenteU Y - redU Y a g) = 0) ∧
  (∀ a < N, ∀ g ≤ G, ¬ bajoV (a+1) g → suma Y x y a g (fuenteV Y - redV Y a g) = 0)

theorem balanceado (hc : Componentes (gradoAux (ordenInsercion J n) J))
    {x y : ℕ} (hf : Firmadas Y x y) : Balanceado Y := by
  refine ⟨sinSitios Y hc,?_,?_⟩
  · intro a ha g hg h
    rw [← reduce Y x y]
    exact hf.1 a ha g hg h
  intro a ha g hg h
  rw [← reduce Y x y]
  exact hf.2 a ha g hg h

section Control
open PowerSeries

/-- Un monomio con su multiplicidad para el control en el segundo grado. -/
def mon (a i j : ℕ) : PolVW := (a:PolVW) * (varW^j * varV^i)

theorem momentoMon (a i j : ℕ) :
    wick (mon a i j) = (a:ℝ) * (momentoG (1/4:ℝ) i * momentoG (1/2:ℝ) j) := by
  rw [mon,wick_nat,wick,varW,varV,← map_pow,Polynomial.C_mul_X_pow_eq_monomial,
    gauss_monomio,← momento_mapa,Polynomial.C_mul_X_pow_eq_monomial,gauss_monomio]
  ring

theorem expDos :
    2 * coeff PolVW 2 (expFis accionVW) =
    2 * coeff PolVW 2 accionVW + (coeff PolVW 1 accionVW)^2 := by
  have hx : coeff PolVW 2 (accionVW^2) = (coeff PolVW 1 accionVW)^2 := by
    rw [pow_two,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    norm_num [sum_range_succ,coeff_zero_eq_constantCoeff_apply,inicialAccion,pow_two]
  have he : (2:PolVW) * escP ((2:ℝ)⁻¹) = 1 := by rw [← map_ofNat escP 2,← map_mul]; norm_num
  have es (x : ℝ) : esc x = PowerSeries.C PolVW (escP x) := rfl
  have hp : parcialExp accionVW 2 = 1 + accionVW +
      PowerSeries.C PolVW (escP ((2:ℝ)⁻¹)) * accionVW^2 := by
    simp [parcialExp,sum_range_succ,Nat.factorial,es]
  rw [expFis,coeff_mk,hp,map_add,map_add,coeff_C_mul,hx,coeff_one,if_neg (by decide),
    zero_add,mul_add,← mul_assoc 2 (escP _),he,one_mul]

theorem cuatroLado (P : PolVW) : 4 * coeff PolVW 2 (ReinasMarca.lado P) = -(P^4) := by
  have hu : (4:PolVW) * escP ((4:ℝ)⁻¹) = 1 := by rw [← map_ofNat escP 4,← map_mul]; norm_num
  rw [ReinasMarca.lado,coeff_mk]
  change (4:PolVW) * -(escP ((↑(1+3:ℕ):ℝ)⁻¹) * (-P)^4) = _
  rw [show 1+3 = (4:ℕ) by rfl,Nat.cast_ofNat]
  calc
    _ = -(4 * escP ((4:ℝ)⁻¹)) * (-P)^4 := by ring
    _ = _ := by rw [hu]; ring

def examen : PolVW :=
  mon 198 4 0 + mon 1188 2 2 + mon 198 0 4 + mon 32 8 0 + mon 224 6 2 +
    mon 480 4 4 + mon 288 2 6 - mon 72 0 6 - mon 192 6 0 - mon 1224 4 2 - mon 1584 2 4

theorem examenValor : wick examen = -63/4 := by
  simp only [examen,wick_resta,wick_suma,momentoMon]
  norm_num [momentoG]

theorem examenExp :
    (72*nudo 0 - 108) * coeff PolVW 2 (expFis accionVW) +
      72*nudo 1 * coeff PolVW 1 (expFis accionVW) + 72*nudo 2 = examen := by
  let P := (varV+varW)^3 + (varV-varW)^3
  let T := (varV+varW)^4 + (varV-varW)^4
  have h : 3*coeff PolVW 1 accionVW = P := by
    rw [accionVW,map_add,mul_add,tripleLado,tripleLado]
  have z : 4*coeff PolVW 2 accionVW = -T := by
    rw [accionVW,map_add,mul_add,cuatroLado,cuatroLado]
    unfold T
    ring
  have h₂ : 36 * coeff PolVW 2 (expFis accionVW) = -9*T + 2*P^2 := by
    calc
      _ = 18*(2*coeff PolVW 2 (expFis accionVW)) := by ring
      _ = 9*(4*coeff PolVW 2 accionVW) + 2*(3*coeff PolVW 1 accionVW)^2 := by
        rw [expDos]
        ring
      _ = _ := by rw [z,h]; ring
  rw [leePrimeroExp]
  calc
    _ = (2*nudo 0 - 3) * (36*coeff PolVW 2 (expFis accionVW)) +
        24*nudo 1 * (3*coeff PolVW 1 accionVW) + 72*nudo 2 := by ring
    _ = _ := by
      rw [h₂,h]
      unfold T P nudo examen mon
      push_cast
      ring

theorem controlDos : abierta 1 - (3/8:ℝ) * leeW 2 (expFis accionVW) = -7/128 := by
  have h := examenValor
  have h72 (P : PolVW) : wick (72 * P) = 72 * wick P := by simpa using wick_nat 72 P
  have h108 (P : PolVW) : wick (108 * P) = 108 * wick P := by simpa using wick_nat 108 P
  rw [← examenExp,sub_mul,mul_assoc (72:PolVW),mul_assoc (72:PolVW)] at h
  simp only [wick_suma,wick_resta,h72,h108] at h
  norm_num [abierta,leeW,sum_range_succ,coeff_zero_eq_constantCoeff_apply,expInicial]
  linarith

theorem marcaDos (R : Finset ℕ) :
    Interior.inicial R (Interior.marca R) 3 2 = -7/128 := by
  have h := congrArg Complex.ofReal controlDos
  push_cast at h
  have hb : brutoW 0 1 = (leeW 2 (expFis accionVW) : ℂ) := by simp [brutoW]
  have hv : diferenciaW 0 2 = (abierta 1 : ℂ) := (observa 1).trans (abreCentro 1)
  simpa [Interior.inicial,Interior.marca,Interior.axial,cuentaFila,sum_range_succ,
    diferenciaCero,valorUno,hb,hv] using h

end Control

end
end ReinasC2Campo.Marca
