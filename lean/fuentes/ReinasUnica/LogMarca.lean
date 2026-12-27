import ReinasUnica.Doble
import ReinasUnica.Separacion
namespace ReinasUnica
open Finset ReinasRecorte ReinasCorrespondencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

open PowerSeries

/-- Peso de soporte que no disminuye al multiplicar series ordinarias.
    Es el lado de la cota j ≤ a+3g que se usa para descartar la cola. -/
def Piso (j : ℕ) (F : Dos) : Prop := ∀ a g, a+3*g < j → lee F a g = 0

variable {i j N G : ℕ} {V W : Dos}

theorem Piso.por (hv : Piso i V) (hw : Piso j W) : Piso (i+j) (V*W) := by
  intro a g ha
  rw [leePor]
  unfold estrella
  refine sum_eq_zero fun k hk => sum_eq_zero fun l hl => ?_
  rw [mem_range] at hk hl
  by_cases hc : k+3*l < i
  · rw [hv k l hc,zero_mul]
  · rw [hw (a-k) (g-l) (by omega),mul_zero]

theorem pisoNulo (V : Dos) : Piso 0 V := fun _ _ h => (Nat.not_lt_zero _ h).elim

theorem Piso.pot (h : Piso 1 V) (l : ℕ) : Piso l (V^l) := by
  induction l with
  | zero => exact pisoNulo _
  | succ l ih => rw [pow_succ]; exact ih.por h

theorem Piso.menos (h : Piso i V) : Piso i (-V) := by
  intro a g ha
  rw [← zero_sub,leeResta,leeCero,h a g ha,sub_zero]

theorem Piso.cero (h : Piso i V) (hc : N+3*G ≤ i) : Cerca N G V 0 := by
  intro a ha g hg
  rw [h a g (by omega),leeCero]

def lambdaM (j : ℕ) : ℂ := (-1:ℂ)^j / ((j:ℂ)+1)
def logFin (V : Dos) (L : ℕ) :=
  ∑ j ∈ range L, fija (lambdaM j) * V^(j+1)

theorem dzUno : dz 1 = 0 := PowerSeries.derivativeFun_one
theorem dzProducto (X Y : Dos) : dz (X*Y) = X*dz Y + Y*dz X :=
  PowerSeries.derivativeFun_mul X Y

theorem dzPotencia (X : Dos) (j : ℕ) :
    dz (X^(j+1)) = ((j+1:ℕ):Dos) * X^j * dz X := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ X (j+1),dzProducto,ih,pow_succ]
    simp only [Nat.cast_add,Nat.cast_one]
    ring

theorem derivaPot (V : Dos) (j : ℕ) :
    dz (fija (lambdaM j) * V^(j+1)) = (-V)^j * dz V := by
  have hn : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have e : fija (lambdaM j) * ((j+1:ℕ):Dos) = (-1:Dos)^j := by
    rw [← map_natCast fija,← map_mul,lambdaM,Nat.cast_add,Nat.cast_one,
      div_mul_cancel₀ _ hn,map_pow,map_neg,map_one]
  have h : dz (fija (lambdaM j)) = 0 := PowerSeries.derivative_C _
  rw [dzProducto,h,mul_zero,add_zero,dzPotencia,← mul_assoc,← mul_assoc,e,
    ← mul_pow,neg_one_mul]

/-- El extremo (-V)^L queda explícito antes de limitar los dos grados. -/
theorem telescopio (V : Dos) (L : ℕ) :
    dz (logFin V L) * (1+V) + (-V)^L * dz V = dz V := by
  induction L with
  | zero => simp [logFin]
  | succ l ih =>
    rw [logFin,sum_range_succ,← logFin,map_add,derivaPot,pow_succ]
    calc
      _ = dz (logFin V l) * (1+V) + (-V)^l * dz V := by ring
      _ = dz V := ih

theorem logValido (hv : Piso 1 V) (L : ℕ) (hL : N+3*G ≤ L) :
    Cerca N G (dz (logFin V L) * (1+V)) (dz V) := by
  have hh := ((hv.menos.pot L).cero hL).por (dz V)
  rw [zero_mul] at hh
  intro a ha g hg
  have h := congrArg (fun x => lee x a g) (telescopio V L)
  dsimp only at h
  rw [leeSuma,hh a ha g hg,leeCero,add_zero] at h
  exact h

/-- Si el numerador marcado es V por el fondo sin marca, la derivada
    conjunta se obtiene sin permitir dos marcas en el producto físico. -/
theorem derivaConjunta {Z U F : Dos} {L : ℕ}
    (h0 : Cerca N G (dz W) (dz U * W))
    (h1 : Cerca (N+1) G Z ((1+V)*W))
    (hv : Piso 1 V) (hL : N+3*G ≤ L)
    (hf : Cerca N G (dz F) (dz (U+logFin V L))) :
    Cerca N G (dz Z) (dz F * Z) := by
  refine h1.deriva.trans ?_
  rw [dzProducto,map_add,dzUno,zero_add]
  refine Cerca.trans ?_ (hf.sim.por Z)
  have hZ := h1.baja.sim.por (dz (U+logFin V L))
  rw [mul_comm Z,mul_comm ((1+V)*W)] at hZ
  refine Cerca.trans ?_ hZ
  rw [mul_comm (1+V) (dz W),mul_comm W (dz V)]
  refine ((h0.por (1+V)).mas ((logValido hv L hL).sim.por W)).trans ?_
  rw [map_add,show dz U * W * (1+V) + dz (logFin V L)*(1+V)*W =
    (dz U + dz (logFin V L))*((1+V)*W) by ring]
  exact Cerca.refl _
end
end ReinasUnica

namespace ReinasUnica
open Finset ReinasRecorte ReinasCorrespondencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

open ReinasExtraccion
open ReinasCoste (composiciones ct_comp_suma)

def bloque (V : ℕ → Serie2) (p j : ℕ) : Dos :=
  ((composiciones p j).map fun l => dos (prodMarcas V l)).sum

theorem leeBloque (V : ℕ → Serie2) (p j a g : ℕ) :
    lee (bloque V p j) a g = ((composiciones p j).map fun l => prodMarcas V l a g).sum := by
  unfold bloque
  induction composiciones p j with
  | nil => simp only [List.map_nil,List.sum_nil,leeCero]
  | cons l r ih => simp only [List.map_cons,List.sum_cons,leeSuma,leeDos,ih]

theorem pisoDos {V : ℕ → Serie2} (hv : ∀ j, CabeEn j (V j)) (j : ℕ) :
    Piso j (dos (V j)) := by
  intro a g ha
  rw [leeDos]
  exact Classical.byContradiction fun hn => (not_le_of_gt ha) (hv j a g hn).2

theorem pisoBloque {V : ℕ → Serie2} (hv : ∀ j, CabeEn j (V j)) (p j : ℕ) :
    Piso j (bloque V p j) := by
  intro a g ha
  rw [leeBloque]
  suffices ∀ l : List (List ℕ), (∀ c ∈ l, c.sum = j) →
      (l.map fun c => prodMarcas V c a g).sum = 0 from this _ (ct_comp_suma p j)
  intro l
  induction l with
  | nil => simp
  | cons x r ih =>
    intro hl
    have hx := hl x (by simp)
    have he : prodMarcas V x a g = 0 := by
      by_contra hn
      have := (cabeLista hv x a g hn).2
      omega
    rw [List.map_cons,List.sum_cons,he,zero_add]
    exact ih (fun c hc => hl c (by simp [hc]))

theorem bloqueCero (V : ℕ → Serie2) (j : ℕ) :
    bloque V 0 j = if j = 0 then 1 else 0 := by
  apply extDos
  intro a g
  by_cases h : j = 0 <;> simp [leeBloque,composiciones,h,prodMarcas,leeUno,leeCero]

theorem bloqueMas (V : ℕ → Serie2) (p j : ℕ) :
    bloque V (p+1) j = ∑ i ∈ range j, dos (V (i+1)) * bloque V p (j-(i+1)) := by
  have e (i : ℕ) (cs : List (List ℕ)) :
      ((cs.map ((i+1) :: ·)).map fun l => dos (prodMarcas V l)).sum =
        dos (V (i+1)) * (cs.map fun l => dos (prodMarcas V l)).sum := by
    induction cs with
    | nil => simp
    | cons x r ih => simp only [List.map_cons,List.sum_cons,prodMarcas,dosConv,mul_add,ih]
  unfold bloque
  rw [composiciones]
  suffices ∀ t : ℕ, (((List.range t).flatMap fun i =>
      (composiciones p (j-(i+1))).map ((i+1)::·)).map fun l => dos (prodMarcas V l)).sum =
        ∑ i ∈ range t, dos (V (i+1)) * bloque V p (j-(i+1)) from this j
  intro t
  induction t with
  | zero => simp
  | succ t ih =>
    rw [List.range_succ,List.flatMap_append,List.map_append,List.sum_append,ih,sum_range_succ]
    simp only [List.flatMap_cons,List.flatMap_nil,List.append_nil,e,bloque]

theorem bloqueVacio (V : ℕ → Serie2) (p j : ℕ) (h : j < p) : bloque V p j = 0 := by
  induction p generalizing j with
  | zero => omega
  | succ p ih =>
    rw [bloqueMas]
    refine sum_eq_zero fun i hi => ?_
    rw [mem_range] at hi
    rw [ih _ (by omega),mul_zero]

def tot (A : ℕ → Serie2) (L : ℕ) : Dos := ∑ i ∈ range (L+1), dos (A i)
def pos (A : ℕ → Serie2) (L : ℕ) : Dos := ∑ i ∈ range L, dos (A (i+1))

theorem pisoPos {V : ℕ → Serie2} (hv : ∀ j, CabeEn j (V j)) (L : ℕ) :
    Piso 1 (pos V L) := by
  intro a g ha
  rw [pos,leeFin]
  exact sum_eq_zero fun i _ => pisoDos hv (i+1) a g (by omega)

theorem triangulo {L : ℕ} (f : ℕ → ℕ → ℂ) (h : ∀ i j, L ≤ i+j → f i j = 0) :
    ∑ a ∈ range (L+1), ∑ i ∈ range a, f i (a-(i+1)) =
    ∑ i ∈ range L, ∑ j ∈ range (L+1), f i j := by
  have e (a : ℕ) (ha : a ∈ range (L+1)) :
      ∑ i ∈ range a, f i (a-(i+1)) =
      ∑ i ∈ range L, if i < a then f i (a-(i+1)) else 0 := by
    rw [← sum_filter]
    have he : (range L).filter (fun i => i < a) = range a := by
      rw [mem_range] at ha
      ext i
      simp only [mem_filter,mem_range]
      omega
    rw [he]
  rw [sum_congr rfl e,sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_filter]
  calc
    _ = ∑ j ∈ (range (L+1)).filter (fun j => i+j < L), f i j := by
      apply sum_bij' (fun a _ => a-(i+1)) (fun j _ => i+j+1) <;>
        intros <;> simp only [mem_filter,mem_range] at * <;> try omega
    _ = _ := sum_subset (filter_subset _ _) (by
        intro j hj hx
        apply h i j
        exact le_of_not_gt (fun he => hx (mem_filter.mpr ⟨hj,he⟩)))

theorem potenciaBloques {V : ℕ → Serie2} (hv : ∀ j, CabeEn j (V j)) {L N G : ℕ}
    (hL : N+3*G ≤ L) (p : ℕ) :
    Cerca (N+1) G (∑ j ∈ range (L+1), bloque V p j) (pos V L ^ p) := by
  induction p with
  | zero =>
    simp only [bloqueCero,pow_zero,sum_ite_eq',mem_range,Nat.zero_lt_succ,if_true]
    exact Cerca.refl _
  | succ p ih =>
    have q := ih.por (pos V L)
    rw [← pow_succ,mul_comm _ (pos V L)] at q
    refine Cerca.trans ?_ q
    intro a ha g hg
    simp only [pos,leeFin,bloqueMas,sum_mul,mul_sum]
    conv_rhs => rw [sum_comm]
    refine triangulo (L:=L) (fun i j => lee (dos (V (i+1)) * bloque V p j) a g) ?_
    intro i j hj
    exact ((pisoDos hv (i+1)).por (pisoBloque hv p j)) a g (by omega)
end
end ReinasUnica

namespace ReinasUnica
open Finset ReinasRecorte ReinasCorrespondencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

open ReinasExtraccion
variable {A V : ℕ → Serie2} {N G L : ℕ}

theorem sumaOrden (V : ℕ → Serie2) {j L : ℕ} (hj : j ≤ L) (a g : ℕ) :
    (∑ p ∈ Icc 1 j, ((-1:ℂ)^(p-1)/(p:ℂ)) *
      ((ReinasCoste.composiciones p j).map fun c => prodMarcas V c a g).sum) =
    ∑ i ∈ range L, lambdaM i * lee (bloque V (i+1) j) a g := by
  calc
    _ = ∑ i ∈ range j, lambdaM i * lee (bloque V (i+1) j) a g := by
      refine sum_bij' (fun p _ => p-1) (fun i _ => i+1) ?_ ?_ ?_ ?_ ?_
      · intro p hp
        have hpp : 1 ≤ p ∧ p ≤ j := mem_Icc.mp hp
        apply mem_range.mpr
        show p-1 < j
        exact lt_of_lt_of_le (Nat.sub_lt hpp.1 (by decide)) hpp.2
      · intro i hi
        exact mem_Icc.mpr ⟨Nat.succ_pos _,Nat.succ_le_of_lt (mem_range.mp hi)⟩
      · intro p hp
        change p-1+1 = p
        exact Nat.sub_add_cancel (mem_Icc.mp hp).1
      · intro i hi
        change i+1-1 = i
        exact Nat.add_sub_cancel _ _
      · intro p hp
        rw [mem_Icc] at hp
        have e : p-1+1 = p := by omega
        rw [leeBloque,e,lambdaM,← Nat.cast_add_one,e]
    _ = _ := sum_subset (range_mono hj) (by
      intro i hi he
      rw [mem_range] at he
      rw [bloqueVacio _ _ _ (by omega),leeCero,mul_zero])

/-- La lista ordenada de marcas de coste positivo da el logaritmo del
    factor de marca única. Las dos operaciones coinciden sobre el mismo
    rectángulo de coeficientes, sin hipótesis de convergencia. -/
theorem corteMarca (A : ℕ → Serie2) (hv : ∀ j, CabeEn j (V j)) (hL : N+3*G ≤ L) :
    Cerca (N+1) G (tot (ReinasRecorte.marca A V) L)
      (tot A L + logFin (pos V L) L) := by
  intro a ha g hg
  simp only [tot,leeFin,leeSuma,leeDos,ReinasRecorte.marca,sum_add_distrib,
    logFin,leeFija]
  apply congrArg (fun z => (∑ j ∈ range (L+1), A j a g) + z)
  calc
    _ = ∑ j ∈ range (L+1), ∑ i ∈ range L,
        lambdaM i * lee (bloque V (i+1) j) a g := by
      refine sum_congr rfl fun j hj => sumaOrden _ ?_ _ _
      rw [mem_range] at hj
      omega
    _ = _ := by
      rw [sum_comm]
      refine sum_congr rfl fun i hi => ?_
      rw [← mul_sum,← leeFin,potenciaBloques hv hL (i+1) a ha g hg]

def dilata (s : ℕ) : Dos →+* Dos := PowerSeries.map (PowerSeries.rescale (s:ℂ))

theorem leeDilata (s : ℕ) (F : Dos) (a g : ℕ) :
    lee (dilata s F) a g = (s:ℂ)^g * lee F a g := by
  simp only [lee,dilata,PowerSeries.coeff_map,PowerSeries.coeff_rescale]

theorem dilataLog (s : ℕ) (X : Dos) (L : ℕ) :
    dilata s (logFin X L) = logFin (dilata s X) L := by
  rw [logFin,logFin,map_sum]
  refine sum_congr rfl fun i hi => ?_
  rw [map_mul,map_pow]
  have hd : dilata s (fija (lambdaM i)) = fija (lambdaM i) := by
    apply extDos
    intro a g
    rw [leeDilata]
    by_cases h : g = 0
    · rw [h,pow_zero,one_mul]
    · change (s:ℂ)^g * PowerSeries.coeff ℂ g (PowerSeries.coeff Aux a
        (PowerSeries.C Aux (PowerSeries.C ℂ (lambdaM i)))) = PowerSeries.coeff ℂ g
          (PowerSeries.coeff Aux a (PowerSeries.C Aux (PowerSeries.C ℂ (lambdaM i))))
      by_cases ha : a = 0 <;> simp [PowerSeries.coeff_C,ha,h]
  rw [hd]

theorem escalaMarca (s : ℕ) (A : ℕ → Serie2) (hv : ∀ j, CabeEn j (V j))
    (hL : N+3*G ≤ L) :
    Cerca (N+1) G (dilata s (tot (ReinasRecorte.marca A V) L))
      (dilata s (tot A L) + logFin (dilata s (pos V L)) L) := by
  rw [← dilataLog,← map_add]
  intro a ha g hg
  rw [leeDilata,leeDilata,corteMarca A hv hL a ha g hg]

theorem pisoEscala (s : ℕ) (hv : ∀ j, CabeEn j (V j)) (L : ℕ) :
    Piso 1 (dilata s (pos V L)) := by
  intro a g ha
  rw [leeDilata,pisoPos hv L a g ha,mul_zero]

theorem totalLee (s : ℕ) (hA : ∀ j, CabeEn j (A j)) (hL : N+3*G ≤ L)
    (a : ℕ) (ha : a < N) (g : ℕ) (hg : g ≤ G) :
    lee (dilata s (tot A L)) (a+1) g = lecturaG s A a g := by
  simp only [leeDilata,tot,leeFin,leeDos,lecturaG]
  apply congrArg ((s:ℂ)^g * ·)
  symm
  apply tsum_eq_sum
  intro j hj
  rw [mem_range] at hj
  by_contra hn
  have := (hA j (a+1) g hn).2
  omega
end
end ReinasUnica


namespace ReinasUnica
open Finset ReinasRecorte ReinasCorrespondencia
open scoped Classical
noncomputable section
set_option maxHeartbeats 1900000

open ReinasExtraccion ReinasInserta ReinasMarca
open ReinasOperador

/-- Sin marca y con una sola marca, incluida la parte libre de ésta.
    Se reparten los dos sectores antes de aplicar cualquier momento. -/
def fuentePar (m : Bool) (L R C : Finset ℕ) (Y : Atomos) : Formal :=
  expFis accionVW * ReinasMarca.evaluaSitios L (R ∪ C) (usos Y id) (factorEn R C)
    (if m then mitad*(invEje (varV+varW)+invEje (varV-varW))-1 else 1)
    (if m then PowerSeries.X^2 * mitad else 0)

theorem parteFuente (L R C : Finset ℕ) (Y : Atomos) :
    fuente L R C Y = fuentePar false L R C Y + fuentePar true L R C Y := by
  simp only [fuente,fuentePar,ReinasMarca.evaluaSitios,Bool.false_eq_true,if_false,if_true]
  ring

def lado (m : Bool) (U : Atomos) (L R C : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (r : ℝ) (k g : ℕ) : ℂ :=
  ∑ Y ∈ (fibrasFila U L).powerset, (leeW (2*g) (fuentePar m L R C Y):ℂ) *
    (((2*r)^k) • jet (pieza P x Y) k)

theorem parteFisica (U : Atomos) (L R C : Finset ℕ) (x : Finset ℕ → ℂ → ℂ)
    (P : ℂ → ℂ) (r : ℝ) (a g : ℕ) :
    numerador U L R C x P r a g =
    lado false U L R C x P r a g + lado true U L R C x P r a g := by
  simp only [numerador,lado,parteFuente,leeW,map_add,wick_suma,Complex.ofReal_add,
    add_mul,sum_add_distrib]

variable {U : Atomos} {L R C : Finset ℕ} {s J n G N : ℕ}
  {P : ℂ → ℂ} {x : Finset ℕ → ℂ → ℂ} {K r : ℝ}

def serieU (M : Motor s K) (t : ℕ) :=
  dilata s (tot (sinMarca M.X (ordenes M) M.ciclos) t)
def serieV (M : Motor s K) (t : ℕ) :=
  dilata s (pos (conMarca M.X (ordenes M)) t)
def serieF (M : Motor s K) (t : ℕ) :=
  dilata s (tot (ReinasRecorte.marca (sinMarca M.X (ordenes M) M.ciclos)
    (conMarca M.X (ordenes M))) t)

/-- Dos cortes distintos. La inserción pertenece al vacío sin marca.
    La componente que lleva la marca puede no recibir nombres. -/
structure DosSectores (M : Motor s K) (U : Atomos) (L R C : Finset ℕ)
    (x : Finset ℕ → ℂ → ℂ) (r : ℝ) (N G : ℕ) where
  vac : ℕ → Type
  una : ℕ → Type
  raiz : ℕ → Type
  con : ℕ → Type
  [fv : ∀ a, Fintype (vac a)]
  [fu : ∀ a, Fintype (una a)]
  [fr : ∀ a, Fintype (raiz a)]
  [fc : ∀ a, Fintype (con a)]
  sin : ∀ a, vac a → ℕ → ℂ
  unaM : ∀ a, una a → ℕ → ℂ
  ins : ∀ i, raiz i → ℕ → ℂ
  mar : ∀ i, con i → ℕ → ℂ
  cortaI : Desmonta sin ins N G
  cortaM : CortaMarca sin unaM mar N G
  sinPeso : ∀ a ≤ N, ∀ g ≤ G, (∑ v, sin a v g) =
    (a.factorial:ℂ)*lado false U L R C x (accion U x) r a g
  unaPeso : ∀ a ≤ N, ∀ g ≤ G, (∑ v, unaM a v g) =
    (a.factorial:ℂ)*lado true U L R C x (accion U x) r a g
  insPeso : ∀ i < N, ∀ g ≤ G, (∑ u, ins i u g) =
    ((i+1).factorial:ℂ)*lee (serieU M (N+3*G)) (i+1) g
  marPeso : ∀ i ≤ N, ∀ g ≤ G, (∑ u, mar i u g) =
    (i.factorial:ℂ)*lee (serieV M (N+3*G)) i g

theorem cortaAmbos {M : Motor s K} (h : DosSectores M U L R C x r N G) :
    Cerca N G (dz (dos (numerador U L R C x (accion U x) r)))
      (dz (serieF M (N+3*G)) * dos (numerador U L R C x (accion U x) r)) := by
  letI := h.fv
  letI := h.fu
  letI := h.fr
  letI := h.fc
  let A := sinMarca M.X (ordenes M) M.ciclos
  have hv := (soportesUV M.X (ordenes M) M.ciclos
    (registradas M.X (fichasRed M.etiquetas)) M.gradoC).2
  let W := lado false U L R C x (accion U x) r
  have hi : Cerca N G (dz (dos W)) (dz (serieU M (N+3*G)) * dos W) := by
    intro a ha g hg
    rw [leeD,leeDos,leePorD]
    have he := porInsercion (U:=fun i => lee (serieU M (N+3*G)) (i+1))
      h.cortaI h.sinPeso h.insPeso a ha g hg
    simp only [estrella,leeDos]
    exact he
  refine derivaConjunta hi ?_ (pisoEscala s hv (N+3*G)) le_rfl
    (escalaMarca s A hv (le_refl (N+3*G))).deriva
  intro a ha g hg
  rw [leeDos,parteFisica,add_mul,one_mul,leeSuma,leeDos,leePor]
  have he := porMarca h.cortaM h.sinPeso h.unaPeso h.marPeso a (by omega) g hg
  rw [he]
  simp only [prodZ,estrella,leeDos,W,serieV]

theorem crudaUnica (M : Motor s K) (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0) (h : DosSectores M U L R C x r N G) :
    DerivadaCruda momento (bruta U L x (accion U x) (cuentaFila R) r) (logRed M) N G := by
  have hp : AnalyticAt ℂ (accion U x) 0 := Finset.analyticAt_sum (f:=x) U hx
  obtain ⟨hu,hv⟩ := soportesUV M.X (ordenes M) M.ciclos
    (registradas M.X (fichasRed M.etiquetas)) M.gradoC
  have ef (i : ℕ) (hi : i < N) (k : ℕ) (hk : k ≤ G) :
      lee (serieF M (N+3*G)) (i+1) k = logRed M i k :=
    totalLee s (cabeMarca hu hv) (le_refl (N+3*G)) i hi k hk
  intro a ha g hg
  have hh := cortaAmbos h a ha g hg
  rw [leeD,leeDos,leePorD] at hh
  have he : ((a:ℂ)+1)*numerador U L R C x (accion U x) r (a+1) g =
      ∑ i ∈ range (a+1), ((i:ℂ)+1) * estrella (logRed M i)
        (numerador U L R C x (accion U x) r (a-i)) g := by
    rw [hh]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold estrella
    apply congrArg (((i:ℂ)+1) * ·)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [ef i (by omega) k (by omega),leeDos]
  rw [sum_range_succ,Nat.sub_self,constanteLibre H hp hx,conmuta (logRed M a),
    add_comm (∑ i ∈ range a, ((i:ℂ)+1) * estrella (logRed M i)
      (numerador U L R C x (accion U x) r (a-i)) g)] at he
  simp_rw [extrae H hp hx] at he
  exact he

theorem correspondenciaUnica (M : Motor s K) (H : FondoAxial U L R C s)
    (hx : ∀ e ∈ U, AnalyticAt ℂ (x e) 0)
    (h : DosSectores M U L R C x r (ordenInsercion J n)
      (ReinasOperador.gradoAux (ordenInsercion J n) J))
    (h0 : P 0 = logPlano s)
    (hp : ∀ a < ordenInsercion J n, ((2*r)^(a+1)) •
        coefGermen (relativo P (accion U x)) a = logCampo M J a) :
    Correspondencia M U R L x P r J n :=
  realizaCorrespondencia M h0 (crudaUnica M H hx h) hp
end
end ReinasUnica
