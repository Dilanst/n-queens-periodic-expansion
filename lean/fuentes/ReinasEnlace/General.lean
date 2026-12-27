import ReinasTriple

/-! Diferencias de inserción para fuentes arbitrarias del catálogo. -/
namespace ReinasEnlace.General
open Finset Filter Topology ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasUnica ReinasComponentes ReinasMetas.Exterior ReinasRefina ReinasFibras.Insercion
open ReinasTrayecto hiding accion soporte
open ReinasMascara ReinasPaso ReinasEstabilidad ReinasExistencia
open ReinasUnica.Bloques ReinasMarca ReinasRamas ReinasSaldo ReinasTriple
open scoped Classical
noncomputable section
section Trabajo
set_option maxHeartbeats 3200000
set_option maxRecDepth 2800

variable {s n J p : ℕ} {b B K r : ℝ} {U : Atomos} {L R C D : Finset ℕ}
  {x w : Finset ℕ → ℂ → ℂ} {P : ℂ → ℂ}

def resta (U : Atomos) (L a : Finset ℕ) (F : Atomos → ℂ) (T : Atomos) : ℂ :=
  (if a ∈ disponibles U L T then F (insert a T) else 0) - F T

/-- La resta se mantiene incluso cuando a ya está en T o choca con él. -/
def ruta (U : Atomos) (L : Finset ℕ) (d : Finset ℕ → ℕ → ℂ)
    (F : Atomos → ℂ) (k : ℕ) : ℂ :=
  match k with
  | 0 => F ∅
  | k+1 => (∑ i ∈ range (k+1), ∑ a ∈ fibrasFila U L,
      (((i:ℂ)+1) * d a (i+1)) * ruta U L d (resta U L a F) (k-i)) / ((k:ℂ)+1)
termination_by k
decreasing_by omega

def fuenteG (P : ℂ → ℂ) (F : Atomos → ℂ) (T : Atomos) (z : ℂ) :=
  Complex.exp (P 0-P z) * F T

def masaG (U : Atomos) (L : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (F : Atomos → ℂ) :=
  Juegos.suma U L x (fuenteG P F)

theorem regular (W : Camino U L R x P) (F : Atomos → ℂ) :
    Juegos.Regular U L (fuenteG P F) :=
  fun _ _ => ((analyticAt_const.sub W.accionA).cexp).mul analyticAt_const

theorem paso (F : Atomos → ℂ) (T : Atomos) (z : ℂ)
    (hp : HasDerivAt P (∑ a ∈ fibrasFila U L, dx x z a) z) :
    Juegos.paso U L x (fuenteG P F) T z =
    ∑ a ∈ fibrasFila U L, dx x z a * fuenteG P (resta U L a F) T z := by
  have hd := (((hasDerivAt_const z (P 0)).sub hp).cexp).mul_const (F T)
  have hav : (∑ a ∈ disponibles U L T, dx x z a * fuenteG P F (insert a T) z) =
      ∑ a ∈ fibrasFila U L, if a ∈ disponibles U L T then
        dx x z a * fuenteG P F (insert a T) z else 0 := by
    have hsub : disponibles U L T ⊆ fibrasFila U L := filter_subset _ _
    rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]
  rw [Juegos.paso,hav,show deriv (fuenteG P F T) z = _ from hd.deriv]
  simp only [fuenteG,resta,mul_sub,mul_ite,mul_zero,sum_sub_distrib,← sum_mul]
  ring

theorem germenG (W : Camino U L R x P) (F : Atomos → ℂ) :
    Juegos.suma U L x (Juegos.paso U L x (fuenteG P F)) =ᶠ[𝓝 0]
    fun z => ∑ a ∈ fibrasFila U L, deriv (x a) z * masaG U L x P (resta U L a F) z := by
  filter_upwards [W.enlace] with z hz
  simp only [masaG,Juegos.suma,fun T => paso F T z hz.1,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun T _ => ?_
  exact mul_left_comm _ _ _

theorem lectura (H : FondoAxial U L R C s) (W : Camino U L R x P) (k : ℕ)
    (F : Atomos → ℂ) :
    jet (masaG U L x P F) k = ruta U L (fun a => jet (x a)) F k := by
  induction k using Nat.strong_induction_on generalizing F with
  | h k ih =>
    cases k with
    | zero => simp [ruta,jetCero,masaG,Juegos.cero H,fuenteG]
    | succ k =>
      have hz : (k:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
      rw [ruta,eq_div_iff hz,mul_comm,masaG,Juegos.coef W (regular W F),jetCongr (germenG W F)]
      rw [ReinasExtraccion.jetFinito (fibrasFila U L)
        (fun a z => deriv (x a) z * masaG U L x P (resta U L a F) z)
        (fun a ha => (W.pesos a ha).deriv.fun_mul (Juegos.analitica W (regular W _)))]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun a ha => ?_
      have hm : AnalyticAt ℂ (masaG U L x P (resta U L a F)) 0 :=
        Juegos.analitica W (regular W (resta U L a F))
      rw [jetProducto (W.pesos a ha).deriv hm]
      refine sum_congr rfl fun i hi => ?_
      rw [jetDeriv (W.pesos a ha),ih (k-i) (by omega)]

theorem identifica (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (F : ℕ → ℂ) :
    ReinasFibras.Insercion.masa U L R x P F =
    masaG U L x P (fun T => F (cuentaFila R T)) := by
  funext z
  unfold ReinasFibras.Insercion.masa masaG Juegos.suma
  refine sum_congr rfl fun T _ => ?_
  unfold ReinasExtraccion.pieza fuenteG
  ring

open ReinasOperador ReinasDiscos ReinasFirmada

def tabla (U : Atomos) (L R : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (r : ℝ) (F : ℕ → ℕ → ℂ) : Serie2 := fun k g =>
  ((2*r:ℝ):ℂ)^k * ruta U L (fun a => jet (x a)) (fun T => F (cuentaFila R T) g) k

theorem pondera (H : FondoAxial U L R C s) (W : Camino U L R x P) (r : ℝ)
    (F : ℕ → ℕ → ℂ) (k g : ℕ) :
    (∑ h ∈ range (k+1), F h g * conflictos U L R x P r k h) =
      tabla U L R x r F k g := by
  have hy : ∀ T ∈ juegos U L, AnalyticAt ℂ (ReinasExtraccion.pieza P x T) 0 :=
    fun _ hT => piezaAnalitica W.accionA
      fun e he => W.pesos e ((seleccionCabe (enJuegos.mp hT)).1 he)
  have hb (h : ℕ) : bruta U L x P (cuentaFila R) r k h =
      ∑ T ∈ juegos U L, if cuentaFila R T = h then
        ((2*r:ℝ):ℂ)^k * jet (ReinasExtraccion.pieza P x T) k else 0 := by
    simp only [bruta,juegos,sum_filter,ite_and,Complex.real_smul,Complex.ofReal_pow]
  rw [← tablaDirecta H W,tabla,← lectura H W,← identifica U L R x P (fun h => F h g)]
  unfold ReinasFibras.Insercion.masa
  rw [ReinasExtraccion.jetFinito (juegos U L)
    (fun T z => F (cuentaFila R T) g * ReinasExtraccion.pieza P x T z)
    (fun T hT => analyticAt_const.mul (hy T hT))]
  simp only [hb,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun T hT => ?_
  rw [jetEscala _ (hy T hT)]
  by_cases hk : cuentaFila R T ≤ k
  · rw [sum_eq_single_of_mem (cuentaFila R T) (mem_range.mpr (Nat.lt_succ_of_le hk)),if_pos rfl]
    · ring
    exact fun j _ hj => by rw [if_neg (Ne.symm hj),mul_zero]
  · have hh := (lt_of_not_ge hk).trans_le (cuentaPar H (seleccionCabe (enJuegos.mp hT))).2
    have hn := anulaPieza W.accionA
      (fun e he => W.pesos e ((seleccionCabe (enJuegos.mp hT)).1 he)) k hh
    simp [hn]

variable (Y : DatosRama n s J p b B K r D L R C w)

def fondo := tabla (catalogo n D) L R (viva L Y.x) r brutoW
def sello := tabla (catalogo n D) L R (viva L Y.x) r diferenciaW

theorem sin : fondoW (Balance.pares Y) = fondo Y :=
  funext fun k => funext fun g => pondera Y.H (caminoDeRama Y) r brutoW k g

theorem con : marcaWick (Balance.pares Y) = sello Y := by
  funext k g
  rw [sello,← pondera Y.H (caminoDeRama Y)]
  simp only [marcaWick,conContacto,fondoW,Balance.pares,diferenciaW,sub_mul,sum_sub_distrib]


/-- Desconvolución con productos de series de coeficientes, sin división
por pesos. Cada iteración es triangular en los dos índices. -/
def barre (A Z : Serie2) : ℕ → Serie2
  | 0 => fun _ _ => 0
  | l+1 => fun a g => Z a g + (barre A Z l a g - prodZ (barre A Z l) A a g)

theorem avanza (A : Serie2) (l : ℕ) :
    inversoFin A (l+1) = 1 + inversoFin A l * (1 - dos A) := by
  unfold inversoFin
  rw [sum_range_succ',sum_mul]
  simp only [pow_zero,pow_succ]
  rw [add_comm]

theorem barreLee (A : Serie2) (X : Dos) (l : ℕ) :
    lee (X * inversoFin A l) = barre A (lee X) l := by
  induction l with
  | zero =>
    funext a g
    simp [barre,inversoFin,leeCero]
  | succ l ih =>
    funext a g
    rw [avanza,mul_add,mul_one,← mul_assoc,mul_sub,mul_one,ReinasUnica.leeSuma,ReinasUnica.leeResta]
    rw [leePor (X * inversoFin A l) (dos A)]
    have hd : lee (dos A) = A := funext fun a => funext fun g => leeDos A a g
    simp only [ih,hd,barre,prodZ]

def arrastra (A : Serie2) : Serie2 := fun a g => ((a:ℂ)+1) * A (a+1) g

def fondoN (a g : ℕ) := barre (fondo Y) (arrastra (fondo Y)) (a+1+3*g) a g
def selloN (a g : ℕ) := barre (fondo Y) (sello Y) (a+1+3*g) a g

theorem sinCociente (a g : ℕ) :
    LocalU (Balance.motor Y) (fondoW (Balance.pares Y)) a g ↔
      fondoN Y a g = ((a:ℂ)+1) * lee (serieU (Balance.motor Y) (a+1+3*g)) (a+1) g := by
  have hd : lee (dz (dos (fondo Y))) = arrastra (fondo Y) := by
    funext i j
    rw [leeD,leeDos,arrastra]
  rw [LocalU,sin,aisladoU,barreLee,hd,leeD,fondoN]

theorem conCociente (a g : ℕ) :
    LocalV (Balance.motor Y) (fondoW (Balance.pares Y)) (marcaWick (Balance.pares Y)) a g ↔
      selloN Y a g = lee (serieV (Balance.motor Y) (a+3*g)) a g := by
  have hd : lee (dos (sello Y)) = sello Y := funext fun i => funext fun j => leeDos _ i j
  rw [LocalV,sin,con,aisladoV,barreLee,hd,selloN]

theorem juntos (M : Motor s K) (β : Serie2) (h : fondoW β 0 0 = 1) (a : ℕ) :
    (LeePares M β a ∧ lee (serieV M (a+1+3*1)) (a+1) 1 =
      blancoMarca (transformada β) (a+1)) ↔
    (LocalU M (fondoW β) a 1 ∧ LocalV M (fondoW β) (marcaWick β) (a+1) 1) := by
  have hd : transformada β 0 0 = 1 := by
    simpa [transformada,fondoW,brutoInicial] using h
  have hz : transformada β 0 1 = 0 := by simp [transformada]
  obtain ⟨hu,hv⟩ := nombresBrutos β
  have cm := criterioMarca M hd hz (a+1)
  rw [hu,hv] at cm
  rw [← cm]
  exact ⟨fun ⟨p,v⟩ => ⟨(criterioJunto M β a h v).mpr p,v⟩,
    fun ⟨u,v⟩ => ⟨(criterioJunto M β a h v).mp u,v⟩⟩

open ReinasFila ReinasFila.Fisico ReinasTasas ReinasTramo ReinasDiscrepancia

def resto :=
  let M := Balance.motor Y
  let N := ordenInsercion J n
  let G := gradoAux N J
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → 0 < a+g → (a ≠ 1 ∨ g ≠ 0) → (a ≠ 2 ∨ g ≠ 0) →
    fondoN Y a g = ((a:ℂ)+1) * lee (serieU M (a+1+3*g)) (a+1) g) ∧
  (1 ≤ G → ∀ a < N, 2 ≤ a →
    fondoN Y a 1 = ((a:ℂ)+1) * lee (serieU M (a+1+3*1)) (a+1) 1 ∧
    selloN Y (a+1) 1 = lee (serieV M (a+1+3*1)) (a+1) 1) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, selloN Y a g = lee (serieV M (a+3*g)) a g)

theorem rama :
    ReinasTriple.Fila.queda Y ↔
    (3 ≤ ordenInsercion J n → ReinasTriple.Fila.puertos Y = 6 * ReinasTriple.Catalogo.finitos Y) ∧
      resto Y := by
  dsimp only [ReinasTriple.Fila.queda,resto]
  simp only [juntos (Balance.motor Y) _ (Balance.origen Y),sinCociente Y,conCociente Y]


/-- La lectura por iteraciones satisface la convolución exacta a cada
índice, aunque las longitudes de los términos de la suma sean distintas. -/
theorem recompone (A Z : Serie2) (h : A 0 0 = 1) (a g : ℕ) :
    prodZ (fun i j => barre A Z (i+1+3*j) i j) A a g = Z a g := by
  have hr : Cerca (a+1) g (dos Z)
      ((dos Z * inversoFin A (a+1+3*g)) * dos A) :=
    (ReinasComponentes.derecha (invFinCerca h (a+1) g)).mpr (fun _ _ _ _ => rfl)
  have he := hr a (by omega) g le_rfl
  have hd : lee (dos Z) = Z := funext fun i => funext fun j => leeDos Z i j
  have ha : lee (dos A) = A := funext fun i => funext fun j => leeDos A i j
  rw [leePor,hd,ha] at he
  refine Eq.trans ?_ he.symm
  unfold prodZ estrella
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  rw [mem_range] at hi hj
  rw [filaInversa (a:=i) (g:=j) h (dos Z) (l:=a+1+3*g) (by omega),barreLee,hd]

theorem leyes (a g : ℕ) :
    prodZ (fondoN Y) (fondo Y) a g = ((a:ℂ)+1) * fondo Y (a+1) g ∧
    prodZ (selloN Y) (fondo Y) a g = sello Y a g := by
  have h : fondo Y 0 0 = 1 := by rw [← sin,Balance.origen]
  exact ⟨recompone _ (arrastra (fondo Y)) h a g,recompone _ (sello Y) h a g⟩


theorem sinLineal (g : ℕ) : fondoN Y 0 g = 0 ∧ selloN Y 1 g = 0 := by
  have hb : ∀ h, Balance.pares Y 1 h = 0 := fun _ => rfl
  have ha (j : ℕ) : fondo Y 1 j = 0 := by rw [← sin]; simp [fondoW,hb]
  have hz (j : ℕ) : sello Y 1 j = 0 := by
    rw [← con]
    simp [marcaWick,conContacto,fondoW,hb]
  have ha' (j : ℕ) : arrastra (fondo Y) 0 j = 0 := by simp [arrastra,ha]
  have u (l j : ℕ) : barre (fondo Y) (arrastra (fondo Y)) l 0 j = 0 := by
    induction l generalizing j with
    | zero => rfl
    | succ l ih => simp [barre,ha',prodZ,estrella,ih]
  have v (l j : ℕ) : barre (fondo Y) (sello Y) l 1 j = 0 := by
    induction l generalizing j with
    | zero => rfl
    | succ l ih => simp [barre,hz,prodZ,sum_range_succ,estrella,ha,ih]
  exact ⟨u (0+1+3*g) g,v (1+1+3*g) g⟩

theorem diagonalLineal (g : ℕ) :
    LocalV (Balance.motor Y) (fondoW (Balance.pares Y)) (marcaWick (Balance.pares Y)) 1 g ↔
      lee (serieV (Balance.motor Y) (1+3*g)) 1 g = 0 := by
  rw [conCociente,(sinLineal Y g).2,eq_comm]

end Trabajo
end
end ReinasEnlace.General
