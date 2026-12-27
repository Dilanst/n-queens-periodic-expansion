import ReinasC2Respuesta.CosteCuatro

/-! Cancelación firmada de las parejas de casillas en el saldo físico. -/
namespace ReinasC2Catalogo.Fondo
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja ReinasTasas ReinasC2Gamma ReinasC2Conjunto
open ReinasC2Respuesta.Coste ReinasC2Comparacion ReinasC2Soportes
open ReinasEmpareja.Local (Sitio)
open ReinasInserta (diferenciaActiva)
open ReinasExtraccion (ejesLibres)
open ReinasNexos.Aisladas (cubierta)
open scoped Classical
noncomputable section
set_option maxHeartbeats 4500000
set_option maxRecDepth 3600

variable {s d : ℕ}

section General
variable {A : Finset (Sitio s)} {M : Fin s → Fin s → ℝ}
    {D : Sitio s → Sitio s → Prop} {f : ReinasC2Paso.Campo.Escalar s}
    {i j : Sitio s}

theorem una (hs : Symmetric D) (i : Sitio s) :
    Coef.pieza M D f {i} = 0 :=
  Aislada.cero hs (mem_singleton_self i)
    (fun _ h hne => False.elim (hne (mem_singleton.mp h)))

theorem dosPiezas (hs : Symmetric D) (hne : i ≠ j) (hd : D i j)
    (hl : ejesLibres {i,j}) :
    Log.x M D f {i,j} = -(M i.1 i.2 * M j.1 j.2 * Real.exp (f {i,j})) := by
  have hi : i ∉ ({j} : Finset (Sitio s)) := by simpa using hne
  have e := Oblicuas.par D hne hd
  rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Sitio s))] at e
  rw [Log.x,sum_erase_eq_sub (by simp),sum_powerset_insert hi]
  rw [show ({j} : Finset (Sitio s)) = insert j ∅ by rfl,
    sum_powerset_insert (not_mem_empty j),sum_powerset_insert (not_mem_empty j)]
  have hij : Coef.pieza M D f {i,j} = -(M i.1 i.2 * M j.1 j.2 * Real.exp (f {i,j})) := by
    rw [Coef.pieza,if_pos hl,e,prod_insert hi,prod_singleton]
    ring
  simp [una hs,hij]

theorem solo (hs : Symmetric D) (i : Sitio s) (d : ℕ) :
    Log.pol M D f d {i} = 0 := by
  have h : Log.x M D f {i} = 0 := by
    rw [Log.x,sum_erase_eq_sub (by simp),show ({i} : Finset (Sitio s)) = insert i ∅ by rfl,
      sum_powerset_insert (not_mem_empty i)]
    simp [una hs]
  simp [Log.pol,h,Log.logPol]

theorem parLog (hs : Symmetric D) (hne : i ≠ j) (hd : D i j)
    (hl : ejesLibres {i,j}) (d : ℕ) :
    diferenciaActiva (Log.pol M D f d) {i,j} =
      Log.logPol (3*d) (-(M i.1 i.2 * M j.1 j.2 * Real.exp (f {i,j}))) := by
  have h := ReinasTerna.Pares.forma hne (Log.pol M D f d)
  rw [Subsingleton.elim (α:=DecidableEq (Sitio s))
    (fun a b => Classical.propDecidable (a = b)) (inferInstance : DecidableEq (Sitio s))] at h
  rw [h,solo hs,solo hs]
  have hv : Log.pol M D f d ∅ = 0 := by simp [Log.pol,Log.x,Log.logPol]
  simp only [hv,sub_zero,add_zero,Log.pol,dosPiezas hs hne hd hl]
  simp [Log.x,Log.logPol]

theorem doble (F : Finset (Sitio s) → ℝ) (A : Finset (Sitio s)) :
    (∑ i ∈ A, ∑ j ∈ A, if i ≠ j then F {i,j} else 0) =
      2 * ∑ U ∈ A.powersetCard 2, F U := by
  let S := A.powersetCard 2
  let g := fun U : Finset (Sitio s) => fun i j : Sitio s =>
    if ({i,j} : Finset (Sitio s)) = U then F U else 0
  have hg (i) (hi : i ∈ A) (j) (hj : j ∈ A) :
      (if i ≠ j then F {i,j} else 0) = ∑ U ∈ S, g U i j := by
    by_cases h : i = j
    · subst j
      simp [g,S,mem_powersetCard]
    have hu : ({i,j} : Finset (Sitio s)) ∈ S := mem_powersetCard.mpr
      ⟨insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩,card_pair h⟩
    simp [g,h,hu]
  calc
    _ = ∑ i ∈ A, ∑ j ∈ A, ∑ U ∈ S, g U i j :=
      sum_congr rfl fun i hi => sum_congr rfl fun j hj => hg i hi j hj
    _ = ∑ i ∈ A, ∑ U ∈ S, ∑ j ∈ A, g U i j := sum_congr rfl fun _ _ => sum_comm
    _ = ∑ U ∈ S, ∑ i ∈ A, ∑ j ∈ A, g U i j := sum_comm
    _ = _ := by
      rw [mul_sum]
      refine sum_congr rfl fun U hU => ?_
      obtain ⟨hu,hc⟩ := mem_powersetCard.mp hU
      have h1 : (∑ i ∈ A, ∑ j ∈ A, g U i j) = ∑ i ∈ U, ∑ j ∈ A, g U i j := by
        symm
        refine sum_subset hu fun i _ hi => sum_eq_zero fun j _ => if_neg ?_
        intro h
        rw [← h] at hi
        simp at hi
      have h2 (i) : (∑ j ∈ A, g U i j) = ∑ j ∈ U, g U i j := by
        symm
        refine sum_subset hu fun j _ hj => if_neg ?_
        intro h
        rw [← h] at hj
        simp at hj
      rw [h1]
      simp_rw [h2]
      obtain ⟨a,b,h,rfl⟩ := card_eq_two.mp hc
      have h' : ({b,a} : Finset (Sitio s)) = {a,b} := by ext i; simp [or_comm]
      have haa : ({a,a} : Finset (Sitio s)) ≠ {a,b} := by
        intro he
        have hc := congrArg card he
        rw [card_pair h] at hc
        simp at hc
      have hbb : ({b,b} : Finset (Sitio s)) ≠ {a,b} := by
        intro he
        have hc := congrArg card he
        rw [card_pair h] at hc
        simp at hc
      simp only [sum_insert (show a ∉ ({b} : Finset (Sitio s)) by simpa using h),
        sum_singleton,g,if_neg haa,if_neg hbb,if_pos h',if_true,eq_self_iff_true,zero_add,add_zero,two_mul]

def grandes (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ)
    (D : Sitio s → Sitio s → Prop) (f : ReinasC2Paso.Campo.Escalar s) (d : ℕ) :=
  ∑ U ∈ A.powerset.filter (fun U => 3 ≤ U.card ∧ U.card ≤ d ∧ cubierta D U),
    diferenciaActiva (Log.pol M D f d) U

def corto (M : Fin s → Fin s → ℝ) (D : Sitio s → Sitio s → Prop)
    (f : ReinasC2Paso.Campo.Escalar s) (d : ℕ) (U : Finset (Sitio s)) :=
  if cubierta D U then diferenciaActiva (Log.pol M D f d) U else 0

theorem particion (hs : Symmetric D) (hd : 2 ≤ d) :
    Listas.peso A M D f d =
      grandes A M D f d + ∑ U ∈ A.powersetCard 2, corto M D f d U := by
  have h : Listas.peso A M D f d =
      Conteo.corte A D (Log.pol M D f d) d := (Listas.equivalencia (A:=A) (M:=M) (f:=f) hs d).symm
  rw [h,ReinasC2Soportes.Conteo.corte,grandes,powersetCard_eq_filter,
    sum_filter,sum_filter,sum_filter,← sum_add_distrib]
  refine sum_congr rfl fun U _ => ?_
  by_cases hc : 3 ≤ U.card
  · simp only [hc,true_and,if_neg (show U.card ≠ 2 by omega),add_zero]
  by_cases h2 : U.card = 2
  · simp [h2,hd,corto]
  by_cases h₀ : U.card = 0
  · have hv : Log.pol M D f d ∅ = 0 := by simp [Log.pol,Log.x,Log.logPol]
    rw [card_eq_zero.mp h₀]
    simp [diferenciaActiva,hv]
  obtain ⟨i,rfl⟩ := card_eq_one.mp (show U.card = 1 by omega)
  have hu : ¬ cubierta D {i} := by
    intro h
    obtain ⟨j,hj,hn,_⟩ := h i (mem_singleton_self i)
    exact hn (mem_singleton.mp hj)
  simp [hu]

theorem cubre (hs : Symmetric D) (hne : i ≠ j) :
    cubierta D {i,j} ↔ D i j := by
  constructor
  · intro h
    obtain ⟨k,hk,hki,hd⟩ := h i (mem_insert_self i {j})
    rwa [mem_singleton.mp ((mem_insert.mp hk).resolve_left hki)] at hd
  intro h k hk
  rcases mem_insert.mp hk with rfl|hk
  · exact ⟨j,by simp,hne.symm,h⟩
  rw [mem_singleton.mp hk]
  exact ⟨i,by simp,hne,hs h⟩

def inclina (M : Fin s → Fin s → ℝ) (f : ReinasC2Paso.Campo.Escalar s)
    (i j : Sitio s) :=
  M i.1 i.2 * M j.1 j.2 * Real.exp (f {i,j})

def total (A : Finset (Sitio s)) (D : Sitio s → Sitio s → Prop)
    (F : Sitio s → Sitio s → ℝ) :=
  ∑ i ∈ A, ∑ j ∈ A, if D i j then F i j else 0

theorem separacion (hs : Symmetric D)
    (hl : ∀ i j, D i j → i ≠ j ∧ ejesLibres {i,j}) (hd : 2 ≤ d) :
    Listas.peso A M D f d = grandes A M D f d +
      total A D (fun i j => Log.logPol (3*d) (-inclina M f i j)) / 2 := by
  rw [particion hs hd]
  have h : total A D (fun i j => Log.logPol (3*d) (-inclina M f i j)) =
      2 * ∑ U ∈ A.powersetCard 2, corto M D f d U := by
    rw [← doble,total]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases he : i = j
    · rw [if_neg (show ¬ D i j from fun h => (hl i j h).1 he),if_neg (not_not.mpr he)]
    rw [if_pos he,corto]
    by_cases ha : D i j
    · rw [if_pos ha,if_pos ((cubre hs he).mpr ha)]
      exact (parLog hs he ha (hl i j ha).2 d).symm
    rw [if_neg ha,if_neg (mt (cubre hs he).mp ha)]
  rw [h]
  ring

end General
section Fisica

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ}
  {u v : Fin (n-t) → ℝ} {C σ ζ χ δ : ℝ}

def sitio (R G : Fin s → Fin n) (i : Sitio s) := cuatro (R i.1) (G i.2)

theorem inyectiva (h : numerados π t z R G) : Function.Injective (sitio R G) := by
  intro i j e
  obtain ⟨hr,hg⟩ := cuatroIgual e
  exact Prod.ext (h.1 hr) (h.2.1 hg)

theorem ejes (h : numerados π t z R G)
    (i j : Sitio (n-t)) (hd : Precios.original R G i j) : i ≠ j ∧ ejesLibres {i,j} := by
  obtain ⟨hne,hij⟩ := hd
  change (R i.1).val + (G j.2).val = (R j.1).val + (G i.2).val ∨
    (R i.1).val + (G i.2).val = (R j.1).val + (G j.2).val at hij
  have hi : i.1 ≠ j.1 := by
    intro he
    apply hne
    apply Prod.ext he
    apply h.2.1
    apply Fin.ext
    rw [he] at hij
    omega
  have hj : i.2 ≠ j.2 := by
    intro he
    apply hne
    refine Prod.ext (h.1 (Fin.ext ?_)) he
    rw [he] at hij
    omega
  refine ⟨hne,?_⟩
  constructor
  all_goals
    intro a ha b hb he
    change a ∈ ({i,j} : Finset (Sitio (n-t))) at ha
    change b ∈ ({i,j} : Finset (Sitio (n-t))) at hb
    simp only [mem_insert,mem_singleton] at ha hb
    rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
      first | rfl | exact (hi he).elim | exact (hj he).elim | exact (hi he.symm).elim | exact (hj he.symm).elim

open ReinasEnergia (idD idA)

theorem unaComun (h : numerados π t z R G) {i j : Sitio (n-t)}
    (hi : i ∈ Precios.mascara π t z R G) (hne : i ≠ j) :
    ((ReinasC2Respuesta.Coste.diag n (vivas π t z)).filter
      (fun k => k ∈ sitio R G i ∧ k ∈ sitio R G j)).card =
      if Precios.original R G i j then 1 else 0 := by
  have hl := Precios.disponibleMascara i hi
  have hd : (R i.1).val ≠ (R j.1).val ∨ (G i.2).val ≠ (G j.2).val := by
    by_contra! hh
    exact hne (Prod.ext (h.1 (Fin.ext hh.1)) (h.2.1 (Fin.ext hh.2)))
  let E := (ReinasC2Respuesta.Coste.diag n (vivas π t z)).filter
      (fun k => k ∈ sitio R G i ∧ k ∈ sitio R G j)
  have hu (k : ℕ) : k ∈ E ↔
      2*n ≤ k ∧ k ∈ cuatro (R i.1) (G i.2) ∧ k ∈ cuatro (R j.1) (G j.2) := by
    simp only [E,ReinasC2Respuesta.Coste.diag,mem_filter,sitio]
    exact ⟨fun h => ⟨h.1.2,h.2⟩,fun h => ⟨⟨hl h.2.1,h.1⟩,h.2⟩⟩
  have hd' (a b : Fin n) (k : ℕ) :
      2*n ≤ k → (k ∈ cuatro a b ↔
        k = 2*n+(idD a b).val ∨ k = 4*n+(idA a b).val) := by
    simp only [cuatro,mem_insert,mem_singleton]
    omega
  have mem (k : ℕ) : k ∈ E ↔
      (k = 2*n+(idD (R i.1) (G i.2)).val ∧
       (idD (R i.1) (G i.2)).val = (idD (R j.1) (G j.2)).val) ∨
      (k = 4*n+(idA (R i.1) (G i.2)).val ∧
       (idA (R i.1) (G i.2)).val = (idA (R j.1) (G j.2)).val) := by
    rw [hu]
    by_cases hk : 2*n ≤ k
    · rw [hd' _ _ k hk,hd' _ _ k hk]
      omega
    omega
  by_cases ha : Precios.original R G i j
  · rw [if_pos ha]
    apply card_eq_one.mpr
    rcases ha.2 with hh|hh
    · change (R i.1).val + (G j.2).val = (R j.1).val + (G i.2).val at hh
      refine ⟨2*n+(idD (R i.1) (G i.2)).val,?_⟩
      ext k
      rw [mem,mem_singleton]
      simp only [cuatro,mem_insert,mem_singleton,idD,idA]
      omega
    · change (R i.1).val + (G i.2).val = (R j.1).val + (G j.2).val at hh
      refine ⟨4*n+(idA (R i.1) (G i.2)).val,?_⟩
      ext k
      rw [mem,mem_singleton]
      simp only [cuatro,mem_insert,mem_singleton,idD,idA]
      omega
  rw [if_neg ha,card_eq_zero]
  ext k
  rw [mem]
  simp only [Finset.not_mem_empty,iff_false]
  intro hh
  apply ha
  have diagonal (a b c d : Fin n) :
      ReinasExistencia.distancia a.val c.val = ReinasExistencia.distancia b.val d.val ↔
        (idD a b).val = (idD c d).val ∨ (idA a b).val = (idA c d).val := by
    simp only [ReinasExistencia.distancia,idD,idA]
    omega
  rw [Precios.porDistancia]
  refine ⟨hne,(diagonal (R i.1) (G i.2) (R j.1) (G j.2)).mpr ?_⟩
  exact hh.imp (fun h => h.2) (fun h => h.2)

theorem ordena (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) :
    pares n L w =
      ∑ S ∈ celdas n L, ∑ T ∈ celdas n L,
        if S ≠ T then
          (((ReinasC2Respuesta.Coste.diag n L).filter (fun k => k ∈ S ∧ k ∈ T)).card : ℝ) *
            (peso w S * peso w T)
        else 0 := by
  have hu (A : Finset (Finset ℕ)) (S : Finset ℕ) :
      A.erase S = A.filter (fun T => S ≠ T) := by
    ext T
    simp [and_comm,ne_comm]
  unfold pares
  simp_rw [hu,sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun S _ => ?_
  have ht (k : ℕ) (f : Finset ℕ → ℝ) :
      (if k ∈ S then ∑ T ∈ celdas n L, f T else 0) =
        ∑ T ∈ celdas n L, if k ∈ S then f T else 0 := by
    by_cases hk : k ∈ S <;> simp [hk]
  simp_rw [ht]
  rw [sum_comm]
  refine sum_congr rfl fun T _ => ?_
  by_cases h : S = T
  · simp [h]
  simp only [if_pos h]
  conv_rhs => rw [← nsmul_eq_mul,← sum_const,sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases hs : k ∈ S <;> simp [hs,h]

theorem fisica (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v) :
    pares n (vivas π t z) (Accion.campo R G u v) =
      total (Precios.mascara π t z R G) (Precios.original R G)
        (fun i j => M i.1 i.2 * M j.1 j.2) := by
  have hi : celdas n (vivas π t z) = (Precios.mascara π t z R G).image (sitio R G) :=
    (Precios.imagen h).symm
  rw [ordena,hi,total,sum_image (inyectiva h).injOn]
  refine sum_congr rfl fun i hi => ?_
  rw [sum_image (inyectiva h).injOn]
  refine sum_congr rfl fun j hj => ?_
  by_cases hh : i = j
  · subst j
    simp [Precios.original,Precios.atacan]
  rw [if_pos ((inyectiva h).ne hh),unaComun h hi hh]
  have hw (a) (ha : a ∈ Precios.mascara π t z R G) :
      peso (Accion.campo R G u v) (sitio R G a) = M a.1 a.2 := Accion.casilla h he _ _ ha
  rw [hw i hi,hw j hj]
  by_cases ha : Precios.original R G i j <;> simp [ha]

/-- La primera potencia de la pareja retira exactamente su masa sin inclinar. -/
def residuos (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ)
    (D : Sitio s → Sitio s → Prop) (f : ReinasC2Paso.Campo.Escalar s) (d : ℕ) :=
  total A D (fun i j => -(Log.logPol (3*d) (-inclina M f i j)) - M i.1 i.2 * M j.1 j.2) / 2

theorem cancela (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (f : ReinasC2Paso.Campo.Escalar (n-t)) (hd : 2 ≤ d) :
    let A := Precios.mascara π t z R G
    let D := Precios.original R G;
    (-(pares n (vivas π t z) (Accion.campo R G u v)) / 2) - Listas.peso A M D f d =
      residuos A M D f d - grandes A M D f d := by
  have hs : Symmetric (Precios.original R G) :=
    Precios.simetria (fun i => (R i).val) (fun j => (G j).val)
  dsimp only
  rw [fisica h he,separacion hs (ejes h) hd,residuos]
  have ht (A : Finset (Sitio (n-t))) (D : Sitio (n-t) → Sitio (n-t) → Prop)
      (F H : Sitio (n-t) → Sitio (n-t) → ℝ) :
      total A D (fun i j => -F i j - H i j) = -total A D F - total A D H := by
    simp only [total,← sum_neg_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases h : D i j <;> simp [h]
  rw [ht _ _ (fun i j => Log.logPol (3*d) (-inclina M f i j)) (fun i j => M i.1 i.2 * M j.1 j.2)]
  ring

theorem saldoPares (hn : 2 ≤ n) (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ) :
    let L := vivas π t z
    let w := Accion.campo R G u v
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let d := 5*Nat.clog 2 n
    saldo π t z R G u v p = fondo n (n-t) L - (ReinasFisica.Gamma.campo p.H p.W 0).re +
      (casillasDos (inc n L) (puntoEscala n L 0) - ∑ i, ∑ j, (M i j)^2) +
      ReinasC2Respuesta.Coste.distancia n L (prueba n L w) - colaCargas n L w +
      residuos A M D (Carta.valor p) d - grandes A M D (Carta.valor p) d := by
  have hd : 2 ≤ 5*Nat.clog 2 n := by
    have hh := Nat.le_pow_clog (by decide : 1 < 2) n
    by_contra h
    rw [show Nat.clog 2 n = 0 by omega,pow_zero] at hh
    omega
  dsimp only
  rw [saldoLimpio h he hp p]
  have hcan := cancela h he (Carta.valor p) hd
  try dsimp only at hcan
  linarith only [hcan]

end Fisica

section Resto

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ}
  {u v : Fin (n-t) → ℝ} {C σ ζ χ δ α : ℝ}

theorem restoLog {x r : ℝ} (hx : 0 ≤ x) (hb : x ≤ r) (hr : r ≤ 1/2)
    (hd : 1 ≤ d) :
    |-Log.logPol (3*d) (-x) - (x+x^2/2)| ≤ 5*r^3 := by
  have ha : |-x| ≤ r := by rwa [abs_neg,abs_of_nonneg hx]
  have h₁ := Log.resto ha hr (3*d)
  have h₂ := Log.resto ha hr 3
  have h₃ : r^(3*d) ≤ r^3 := pow_le_pow_of_le_one (hx.trans hb) (by linarith) (by omega)
  have h₄ := pow_le_pow_left₀ hx hb 3
  rw [← sub_eq_add_neg] at h₁ h₂
  norm_num [Log.logPol,sum_range_succ] at h₂
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2,h₃,h₄,pow_nonneg hx 3]

def dosTerminos (A : Finset (Sitio s)) (M : Fin s → Fin s → ℝ)
    (D : Sitio s → Sitio s → Prop) (f : ReinasC2Paso.Campo.Escalar s) :=
  total A D (fun i j =>
    M i.1 i.2 * M j.1 j.2 * (Real.exp (f {i,j}) - 1) + (inclina M f i j)^2/2) / 2

theorem estimaTotal (hc : Corto π t z α) (hα : 0 ≤ α)
    (h : numerados π t z R G)
    (F H : Sitio (n-t) → Sitio (n-t) → ℝ)
    {b : ℝ} (hb : 0 ≤ b)
    (hF : ∀ i ∈ Precios.mascara π t z R G, ∀ j ∈ Precios.mascara π t z R G,
      Precios.original R G i j → |F i j - H i j| ≤ b) :
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    |total A D F / 2 - total A D H / 2| ≤ α*((n-t:ℕ):ℝ)^3 * b := by
  let A := Precios.mascara π t z R G
  let D := Precios.original R G
  have hA : (A.card:ℝ) ≤ ((n-t:ℕ):ℝ)^2 := by
    exact_mod_cast ReinasC2Soportes.Conteo.leLado A
  have hj (i : Sitio (n-t)) (hi : i ∈ A) :
      |(∑ j ∈ A, if D i j then F i j else 0) -
       (∑ j ∈ A, if D i j then H i j else 0)| ≤ 2*α*((n-t:ℕ):ℝ)*b := by
    rw [← sum_filter,← sum_filter,← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _j ∈ A.filter (D i), b :=
        sum_le_sum fun j hj => hF i hi j (mem_filter.mp hj).1 (mem_filter.mp hj).2
      _ ≤ _ := by
        rw [sum_const,nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right
          (Precios.dosTramos hc h.1 h.2.1 Precios.disponibleMascara hi) hb
  change |total A D F / 2 - total A D H / 2| ≤ _
  rw [← sub_div,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),div_le_iff₀ (by norm_num : (0:ℝ) < 2),
    total,total,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hj).trans ?_)
  rw [sum_const,nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right hA
    (by positivity : 0 ≤ 2*α*((n-t:ℕ):ℝ)*b)).trans_eq (by ring)

theorem estimaPares (hc : Corto π t z α) (hα : 0 ≤ α) (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hσ : σ < 1) (hz : 0 < ζ)
    (p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ)
    (hv : Ventana.lista χ δ ζ (n-t)) (ha : 2 ≤ Carta.corto ζ C * ((n-t:ℕ):ℝ))
    (hr : (C/((n-t:ℕ):ℝ))^2 * Real.exp 2 ≤ 1/2) (hd : 1 ≤ d) :
    let A := Precios.mascara π t z R G
    let D := Precios.original R G
    let f := Carta.valor p
    |residuos A M D f d - dosTerminos A M D f| ≤
      5*α*(C^2 * Real.exp 2)^3 / ((n-t:ℕ):ℝ)^3 := by
  let r := (C/((n-t:ℕ):ℝ))^2 * Real.exp 2
  have hp : (0:ℝ) < ((n-t:ℕ):ℝ) := Nat.cast_pos.mpr he.1.tam
  have hc₀ : 0 ≤ C := zero_le_one.trans he.1.uno
  have hu (i : Sitio (n-t)) : 0 ≤ M i.1 i.2 ∧ M i.1 i.2 ≤ C / ((n-t:ℕ):ℝ) :=
    ⟨(he.1.entrada i.1 i.2).1,(le_div_iff₀ hp).mpr
      (by rw [mul_comm]; exact (he.1.entrada i.1 i.2).2)⟩
  have heq : 5*α*(C^2 * Real.exp 2)^3 / ((n-t:ℕ):ℝ)^3 =
      α*((n-t:ℕ):ℝ)^3 * (5*r^3) := by
    unfold r
    field_simp
    ring
  dsimp only
  rw [heq,residuos,dosTerminos]
  refine estimaTotal (b:=5*r^3) hc hα h _ _ (by unfold r; positivity) ?_
  intro i hi j hj hij
  obtain ⟨hne,hl⟩ := ejes h i j hij
  have h₁ : ({i,j} : Finset (Sitio (n-t))) ⊆ Precios.mascara π t z R G :=
    insert_subset_iff.mpr ⟨hi,singleton_subset_iff.mpr hj⟩
  have h₂ := (Carta.aplica he hσ hz hv p _ h₁ hl (by rw [card_pair hne,Nat.cast_ofNat]; exact ha)).1
  rw [card_pair hne,Nat.cast_ofNat] at h₂
  have h₃ : inclina M (Carta.valor p) i j ≤ r := by
    unfold r inclina
    rw [sq]
    exact mul_le_mul (mul_le_mul (hu i).2 (hu j).2 (hu j).1 (by positivity))
      (Real.exp_le_exp.mpr h₂) (Real.exp_pos _).le (by positivity)
  have h₄ : 0 ≤ inclina M (Carta.valor p) i j :=
    mul_nonneg (mul_nonneg (hu i).1 (hu j).1) (Real.exp_pos _).le
  refine le_trans (le_of_eq ?_) (restoLog h₄ h₃ hr hd)
  refine congrArg (fun x : ℝ => |x|) ?_
  unfold inclina
  ring

end Resto

section Cierre

variable {n t : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ}
  {u v : Fin (n-t) → ℝ} {C σ ζ χ δ α b : ℝ}

def reducido (π : OrdenFila n) (t : ℕ) (z : Posicion n)
    (R G : Fin (n-t) → Fin n) (u v : Fin (n-t) → ℝ)
    {M : Fin (n-t) → Fin (n-t) → ℝ}
    (p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ) :=
  let L := vivas π t z
  let w := Accion.campo R G u v
  let A := Precios.mascara π t z R G
  let D := Precios.original R G
  fondo n (n-t) L - (ReinasFisica.Gamma.campo p.H p.W 0).re +
    (casillasDos (inc n L) (puntoEscala n L 0) - ∑ i, ∑ j, (M i j)^2) +
    ReinasC2Respuesta.Coste.distancia n L (prueba n L w) - colaCargas n L w +
    dosTerminos A M D (Carta.valor p) - grandes A M D (Carta.valor p) (5*Nat.clog 2 n)

theorem uniforme (hb : 0 < b) (hb1 : b < 1) (hC : 1 ≤ C) (hσ : σ < 1)
    (hz : 0 < ζ) (hx : 0 < χ) (hd : 0 < δ) (hα : 0 ≤ α) :
    ∀ᶠ n : ℕ in atTop, ∀ (π : OrdenFila n) z, Corto π (parada b n) z α →
      EsPunto n (vivas π (parada b n) z) 0 (puntoEscala n (vivas π (parada b n) z) 0) →
      ∀ (R G : Fin (n-parada b n) → Fin n), numerados π (parada b n) z R G →
      ∀ {M : Fin (n-parada b n) → Fin (n-parada b n) → ℝ} {u v : Fin (n-parada b n) → ℝ},
      ReinasNexos.Escala.Equilibrio (Precios.mascara π (parada b n) z R G) C σ M u v →
      ∀ p : Carta.Datos (Precios.mascara π (parada b n) z R G) M ζ χ δ,
      |saldo π (parada b n) z R G u v p - reducido π (parada b n) z R G u v p| ≤
        (5*α*(C^2 * Real.exp 2)^3 / b^3) / (n:ℝ)^3 := by
  have hc := zero_lt_one.trans_le hC
  have ha : 0 < Carta.corto ζ C := by unfold Carta.corto; positivity
  have hinf := ReinasTransferencias.Llegada.tamano hb hb1
  have ht := (tendsto_natCast_atTop_atTop (R:=ℝ)).comp hinf
  obtain ⟨N,hN⟩ := ReinasTrayecto.corte hb hb1
  filter_upwards [hinf.eventually (Ventana.umbral hx.le hd hz),
    ht.eventually_ge_atTop (2/Carta.corto ζ C),ht.eventually_ge_atTop (2*C^2*Real.exp 2),
    eventually_ge_atTop N,eventually_ge_atTop 2] with n hV hA hR hn' hn
  have hn₀ : 0 < n := by omega
  let m := n - parada b n
  have hm : b*(n:ℝ) ≤ m := (hN n hn' hn₀).2.2 _ le_rfl
  have hm₀ : (0:ℝ) < m := lt_of_lt_of_le (by positivity) hm
  have hm₁ : 1 ≤ (m:ℝ) := by
    have h : 0 < m := by exact_mod_cast hm₀
    exact_mod_cast (show 1 ≤ m from h)
  have ha' : 2 ≤ Carta.corto ζ C * (m:ℝ) := (div_le_iff₀' ha).mp hA
  have hr' : (C/(m:ℝ))^2 * Real.exp 2 ≤ 1/2 := by
    change 2*C^2*Real.exp 2 ≤ (m:ℝ) at hR
    rw [div_pow,div_mul_eq_mul_div,div_le_iff₀ (by positivity : (0:ℝ) < (m:ℝ)^2)]
    linarith only [hR,mul_le_mul_of_nonneg_left hm₁ hm₀.le]
  intro π z hco hp R G h M u v he p
  have hk : 1 ≤ 5*Nat.clog 2 n := by
    have hh := Nat.le_pow_clog (by decide : 1 < 2) n
    by_contra h
    rw [show Nat.clog 2 n = 0 by omega,pow_zero] at hh
    omega
  rw [saldoPares hn h he hp p,reducido]
  try dsimp only
  rw [sub_sub_sub_cancel_right,add_sub_add_left_eq_sub]
  refine (estimaPares hco hα h he hσ hz p hV ha' hr' hk).trans ?_
  rw [div_div,← mul_pow]
  exact div_le_div_of_nonneg_left (by positivity) (by positivity)
    (pow_le_pow_left₀ (by positivity) hm 3)

end Cierre


end
end ReinasC2Catalogo.Fondo
