import CatalogoR6A
import EnsamblaFilas

/-! Catálogo, segunda parte: las dos columnas de cada par y el reparto de los nudos libres.
Con un diagrama fijo, la suma de sus columnas es un producto de pares por cada reparto. -/
namespace FilasR6.Cat
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasMarca
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open ReinasC2Pesos.Ventanas (todos)
open ReinasC2Pesos.Puertos (elige elecciones legal)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) (D : Diagrama)
  (y : Fin D.q → Fin M.T.n × Fin M.T.n) (l : Fin D.m → ℤ) (m : ℤ)

/-- Modo de un puerto cuando b señala los nudos que se toman libres. -/
def modoDe (b : Fin D.m → Bool) : Puerto → Modo
  | .sitio _ _ => .sitio
  | .nudo k _ => if h : k < D.m then (if b ⟨k,h⟩ then .libre else .nudo) else .nudo
  | .marca => .marca

def rotulo (b : Fin D.m → Bool) (p : Puerto) : Pto := (modoDe D b p,D.lineaP M.T y l m p)

/-- Peso del reparto de los nudos: 1/u - 1 por cada uno que se toma libre. -/
def reparto {n : ℕ} (b : Fin n → Bool) : DosL := ∏ k, if b k then ui - 1 else 1

def campoB (b : Fin D.m → Bool) (p : Puerto) (t : Perfil) : DosL :=
  signoM (modoDe D b p) * signoM (modoDe D b (D.par p)) *
    (extremo (modoDe D b p) t.1 * extremo (modoDe D b (D.par p)) t.2 *
      sube (caminos A t (D.lineaP M.T y l m p) (D.lineaP M.T y l m (D.par p))))

def identB (b : Fin D.m → Bool) (p : Puerto) : DosL :=
  if D.lineaP M.T y l m p = D.lineaP M.T y l m (D.par p)
    then identidad (modoDe D b p) (modoDe D b (D.par p)) else 0

theorem entradaPar (b : Fin D.m → Bool) (p : Puerto) :
    QC A (rotulo D y l m b p) (rotulo D y l m b (D.par p)) =
      (∑ t, campoB A D y l m b p t) + identB D y l m b p := by
  unfold QC arista campoB identB rotulo
  rw [add_comm,mul_sum]

theorem porPuertos (hv : D.Valido) {R : Type} [CommRing R] (f : Puerto → R) :
    ∏ p ∈ D.primeros, f p * f (D.par p) = ∏ p ∈ D.Puertos, f p := by
  have hi : Set.InjOn D.par D.primeros := by
    intro p hp q hq h
    rw [← (v_par hv (mem_filter.mp hp).1).2.1,h,(v_par hv (mem_filter.mp hq).1).2.1]
  have hd : Disjoint D.primeros (D.primeros.image D.par) := by
    rw [disjoint_left]
    intro p hp h
    obtain ⟨q,hq,rfl⟩ := mem_image.mp h
    exact ReinasC2Pesos.Puertos.unica D hv hq hp
  have he : D.Puertos = D.primeros ∪ D.primeros.image D.par := by
    ext p
    constructor
    · intro hp
      rcases ReinasC2Pesos.Puertos.orienta D hv hp with h|h
      · exact mem_union_left _ h
      · exact mem_union_right _ (mem_image.mpr ⟨_,h,(v_par hv hp).2.1⟩)
    · intro hp
      rcases mem_union.mp hp with h|h
      · exact (mem_filter.mp h).1
      · obtain ⟨q,hq,rfl⟩ := mem_image.mp h
        exact (v_par hv (mem_filter.mp hq).1).1
  rw [he,prod_union hd,prod_image hi,prod_mul_distrib]

/-! ## Un diagrama con sus columnas y sus perfiles -/

variable {D}
section Ficha
variable (z : Ficha D) (b : Fin D.m → Bool)

/-- Un puerto que impide que su nudo sea libre. -/
def frena (p : Puerto) : Prop :=
  ¬ (enCampo z p ∨ (D.tipo p = .identidad ∧ D.par p = .marca))

def cobroN (p : Puerto) : DosL := if modoDe D b p = .libre ∧ frena z p then 0 else 1
def cobroU (p : Puerto) : DosL := if p = .marca ∧ ¬ enCampo z p then sube u else 1

theorem signoModo (p : Puerto) :
    signoM (modoDe D b p) = num (if p.esNudo then 1 else -1) := by
  cases p with
  | sitio i F => simp [modoDe,signoM,num,Puerto.esNudo]
  | marca => simp [modoDe,signoM,num,Puerto.esNudo]
  | nudo k t =>
    simp only [modoDe,Puerto.esNudo,if_true,num,map_one]
    split
    · split <;> rfl
    · rfl

theorem extremoModo (p : Puerto) (hc : D.tipo p = .campo) (e : Bool) (he : enCampo z p ↔ e = true) :
    extremo (modoDe D b p) e = cobroU z p * cobroN z b p := by
  have hf : frena z p ↔ e = false := by
    unfold frena
    rw [he]
    simp [hc]
  unfold cobroU cobroN
  rw [hf,he]
  cases p with
  | sitio i F => cases e <;> simp [modoDe,extremo]
  | marca => cases e <;> simp [modoDe,extremo]
  | nudo k t =>
    simp only [modoDe]
    split
    · split <;> cases e <;> simp [extremo]
    · cases e <;> simp [extremo]

theorem identModo (hv : D.Valido) (p : Puerto) (hp : p ∈ D.Puertos) (hc : D.tipo p = .identidad)
    (y : Fin D.q → Fin M.T.n × Fin M.T.n) (l : Fin D.m → ℤ) (m : ℤ) :
    identB D y l m b p = num (pesoPar M.T D y l m p) *
      ((cobroU z p * cobroU z (D.par p)) * (cobroN z b p * cobroN z b (D.par p))) := by
  obtain ⟨_,hpp,hne,ht⟩ := v_par hv hp
  have hx := (v_ident hv hp hc).2
  have n1 : ¬ enCampo z p := fun h => by rw [h.1] at hc; cases hc
  have n2 : ¬ enCampo z (D.par p) := fun h => by rw [← ht,h.1] at hc; cases hc
  have nc : D.tipo p ≠ .campo := by rw [hc]; decide
  unfold identB cobroU cobroN frena pesoPar
  rw [if_neg nc,Diagrama.entrada,hpp,ht,hc]
  unfold delta
  generalize D.lineaP M.T y l m p = x1
  generalize D.lineaP M.T y l m (D.par p) = x2
  simp only [n1,n2]
  generalize D.par p = q at *
  by_cases hl : x1 = x2
  · subst hl
    cases p <;> cases q <;>
      simp_all [modoDe,Puerto.esNudo,identidad,num] <;> (try split_ifs) <;> (try simp_all [identidad]) <;> ring
  · cases p <;> cases q <;> simp_all [Puerto.esNudo,num]

/-- El reparto de los nudos libres: 1/u = 1 + (1/u - 1) en cada uno. -/
theorem repartoLibres : ∑ b : Fin D.m → Bool, reparto b * ∏ p ∈ D.Puertos, cobroN z b p =
    ui^(libres z).card := by
  have h (b : Fin D.m → Bool) : reparto b * ∏ p ∈ D.Puertos, cobroN z b p =
      ∏ k : Fin D.m, (if b k then (if k.val ∈ libres z then ui - 1 else 0) else 1) := by
    unfold reparto
    by_cases hh : ∀ k : Fin D.m, b k = true → k.val ∈ libres z
    · rw [prod_eq_one (s:=D.Puertos),mul_one]
      · refine prod_congr rfl fun k _ => ?_
        by_cases hb : b k = true
        · rw [if_pos hb,if_pos hb,if_pos (hh k hb)]
        · rw [if_neg hb,if_neg hb]
      · intro p hp
        unfold cobroN
        rw [if_neg]
        rintro ⟨h1,h2⟩
        cases p with
        | sitio i F => cases h1
        | marca => cases h1
        | nudo k t =>
          obtain ⟨hk,ht⟩ := (nudo_mem D k t).mp hp
          simp only [modoDe,dif_pos hk] at h1
          have hb : b ⟨k,hk⟩ = true := by
            by_contra hn
            rw [if_neg hn] at h1
            cases h1
          exact h2 ((mem_filter.mp (hh _ hb)).2 t ht)
    · push_neg at hh
      obtain ⟨k,hb,hk⟩ := hh
      refine Eq.trans ?_ (prod_eq_zero (mem_univ k) (by rw [if_pos hb,if_neg hk])).symm
      have : ∃ t < D.puertos k, frena z (.nudo k t) := by
        by_contra hn
        exact hk (mem_filter.mpr ⟨mem_range.mpr k.isLt,fun t ht =>
          not_not.mp (fun hf => hn ⟨t,ht,hf⟩)⟩)
      obtain ⟨t,ht,hf⟩ := this
      refine mul_eq_zero_of_right _ (prod_eq_zero ((nudo_mem D k t).mpr ⟨k.isLt,ht⟩) ?_)
      unfold cobroN
      rw [if_pos ⟨by simp [modoDe,hb],hf⟩]
  simp_rw [h]
  have e := Finset.prod_univ_sum (fun _ : Fin D.m => (univ : Finset Bool))
    (fun k (c : Bool) => (if c then (if k.val ∈ libres z then ui - 1 else 0) else 1 : DosL))
  rw [Fintype.piFinset_univ] at e
  rw [← e]
  simp only [Fintype.sum_bool,if_true,Bool.false_eq_true,if_false]
  rw [prod_congr rfl (fun (k : Fin D.m) _ => show ((if k.val ∈ libres z then ui - 1 else 0) + 1 : DosL) =
    if k.val ∈ libres z then ui else 1 by split <;> ring)]
  rw [Fin.prod_univ_eq_prod_range (fun k => if k ∈ libres z then ui else 1) D.m,
    ← prod_filter,prod_const]
  congr 2
  ext k
  rw [mem_filter]
  exact ⟨fun h => h.2,fun h => ⟨(mem_filter.mp h).1,h⟩⟩

theorem cobroMarca :
    ∏ p ∈ D.Puertos, cobroU z p = sube u^(marcaIdentidad z).card := by
  unfold cobroU marcaIdentidad
  by_cases hm : Puerto.marca ∈ D.Puertos
  · rw [prod_eq_single_of_mem _ hm (fun p _ hp => by simp [hp])]
    have he : Puerto.marca ∈ extremos z ↔ enCampo z .marca := by simp [extremos,hm]
    by_cases h : enCampo z .marca <;> simp [h,hm,he]
  · rw [prod_eq_one]
    · simp [hm]
    · intro p hp
      have : p ≠ .marca := fun h => hm (h ▸ hp)
      simp [this]
end Ficha

/-! ## La lectura de cada punto -/

theorem leeEscala (c : ℂ) (X : DosL) (a : ℕ) (g : ℤ) : leeL (num c * X) a g = c * leeL X a g := by
  have h : num c = PowerSeries.C Lau (HahnSeries.C c) := by
    unfold num sube fija
    simp only [RingHom.comp_apply,PowerSeries.map_C]
    rw [HahnSeries.ofPowerSeries_C]
  rw [h]
  unfold leeL
  rw [PowerSeries.coeff_C_mul,HahnSeries.C_mul_eq_smul]
  rfl

theorem leeUi (X : DosL) (a : ℕ) (g : ℤ) (k : ℕ) : leeL (ui^k * X) a g = leeL X a (g+k) := by
  induction k generalizing g with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',mul_assoc]
    have h (Y : DosL) (g : ℤ) : leeL (ui * Y) a g = leeL Y a (g+1) := by
      unfold leeL ui
      rw [PowerSeries.coeff_C_mul]
      have := HahnSeries.coeff_single_mul_add (r:=(1:ℂ)) (x:=PowerSeries.coeff Lau a Y) (a:=g+1) (b:=(-1:ℤ))
      rw [one_mul,show g+1+(-1) = g by ring] at this
      exact this
    rw [h,ih]
    congr 1
    push_cast
    ring

/-! ## Suma de las columnas de un diagrama -/

theorem enlacesPrimeros : enlaces D ⊆ D.primeros := fun _ hp =>
  mem_filter.mpr ⟨(mem_filter.mp hp).1,(mem_filter.mp hp).2.2⟩

theorem campoModo (hv : D.Valido) (b : Fin D.m → Bool) (t : ↥(enlaces D) → Perfil) (p : ↥(enlaces D)) :
    campoB A D y l m b p (t p) = num (pesoPar M.T D y l m p) *
      ((cobroU (molde 0 t) p * cobroU (molde 0 t) (D.par p)) *
        (cobroN (molde 0 t) b p * cobroN (molde 0 t) b (D.par p))) *
      sube (caminos A (t p) (D.lineaP M.T y l m p) (D.lineaP M.T y l m (D.par p))) := by
  obtain ⟨hp,hc,ho⟩ := mem_filter.mp p.2
  obtain ⟨_,hpp,_,ht⟩ := v_par hv hp
  have hf := congrFun (perfilMolde (D:=D) 0 t) p
  have e1 : enCampo (molde 0 t) p.1 ↔ (t p).1 = true := by
    rw [← hf]
    simp [enCampo,hc,ho,perfiles,perfil]
  have e2 : enCampo (molde 0 t) (D.par p.1) ↔ (t p).2 = true := by
    rw [← hf]
    simp [enCampo,hc,ht,hpp,ho.not_lt,perfiles,perfil]
  unfold campoB
  rw [extremoModo (molde 0 t) b p hc _ e1,extremoModo (molde 0 t) b _ (ht.trans hc) _ e2,
    signoModo,signoModo,← numMul]
  have hs : num ((if p.1.esNudo then 1 else -1) * (if (D.par p.1).esNudo then 1 else -1)) =
      num (pesoPar M.T D y l m p) := by
    apply congrArg num
    unfold pesoPar
    rw [if_pos hc]
    cases p.1.esNudo <;> cases (D.par p.1).esNudo <;> simp [ReinasC2Paso.Ensamble.signo]
  rw [hs]
  ring

theorem ladoFijo (hv : D.Valido) (t : ↥(enlaces D) → Perfil) :
    ∑ b : Fin D.m → Bool, reparto b * ((∏ p : ↥(enlaces D), campoB A D y l m b p (t p)) *
      ∏ p ∈ D.primeros \ enlaces D, identB D y l m b p) =
    num (prefactor M.T D y l m) * (ui^(ReinasCorrespondencia.libres (molde (D:=D) 0 t)).card *
      (sube u^(marcaIdentidad (molde (D:=D) 0 t)).card *
        ∏ p : ↥(enlaces D), sube (caminos A (t p) (D.lineaP M.T y l m p)
          (D.lineaP M.T y l m (D.par p))))) := by
  let z := molde (D:=D) 0 t
  let f : Puerto → DosL := fun p => if h : p ∈ enlaces D then
    sube (caminos A (t ⟨p,h⟩) (D.lineaP M.T y l m p) (D.lineaP M.T y l m (D.par p))) else 1
  have hf : ∏ p ∈ D.primeros, f p = ∏ p : ↥(enlaces D), sube (caminos A (t p) (D.lineaP M.T y l m p)
      (D.lineaP M.T y l m (D.par p))) := by
    rw [← prod_subset enlacesPrimeros (fun p _ hn => dif_neg hn),← prod_coe_sort]
    exact prod_congr rfl fun p _ => dif_pos p.2
  have h (b : Fin D.m → Bool) : (∏ p : ↥(enlaces D), campoB A D y l m b p (t p)) *
      ∏ p ∈ D.primeros \ enlaces D, identB D y l m b p =
      num (prefactor M.T D y l m) * (sube u^(marcaIdentidad z).card * ∏ p ∈ D.primeros, f p) *
        ∏ p ∈ D.Puertos, cobroN z b p := by
    rw [prefactor,num,map_prod,map_prod,← cobroMarca z,← porPuertos D hv,← porPuertos D hv]
    have e : ∀ p ∈ D.primeros, (if h : p ∈ enlaces D then campoB A D y l m b p (t ⟨p,h⟩)
        else identB D y l m b p) = num (pesoPar M.T D y l m p) *
          ((cobroU z p * cobroU z (D.par p)) * (cobroN z b p * cobroN z b (D.par p))) * f p := by
      intro p hp
      by_cases hh : p ∈ enlaces D
      · simp only [f,dif_pos hh]
        exact campoModo A y l m hv b t ⟨p,hh⟩
      · simp only [f,dif_neg hh,mul_one]
        have hp' := mem_filter.mp hp
        refine identModo z b hv p hp'.1 ?_ y l m
        cases hc : D.tipo p with
        | identidad => rfl
        | campo => exact (hh (mem_filter.mpr ⟨hp'.1,hc,hp'.2⟩)).elim
    have e' := prod_congr rfl e
    rw [← prod_sdiff enlacesPrimeros,mul_comm,← prod_coe_sort (enlaces D)] at e'
    simp only [prod_mul_distrib] at e'
    refine Eq.trans (congrArg₂ (·*·) ?_ ?_) (e'.trans ?_)
    · exact prod_congr rfl fun p _ => by rw [dif_pos p.2]
    · exact prod_congr rfl fun p hp => by rw [dif_neg (mem_sdiff.mp hp).2]
    · simp only [prod_mul_distrib,num]
      ring
  simp_rw [h,mul_left_comm (reparto _)]
  rw [← mul_sum,repartoLibres,hf]
  ring

theorem porPerfiles (b : Fin D.m → Bool) : (∏ p ∈ enlaces D, ∑ t, campoB A D y l m b p t) =
    ∑ t : ↥(enlaces D) → Perfil, ∏ p : ↥(enlaces D), campoB A D y l m b p (t p) := by
  rw [← prod_coe_sort (enlaces D)]
  have e := Finset.prod_univ_sum (fun _ : ↥(enlaces D) => (univ : Finset Perfil))
    (fun p t => campoB A D y l m b p t)
  rwa [Fintype.piFinset_univ] at e

/-- El punto de un diagrama con sus columnas dadas, sin corte de soporte ni desplazamientos de grado. -/
theorem porColumna (hv : D.Valido) (a g : ℕ) : Red.punto A D y l m a g =
    leeL (num (nudos M.T D) * (sube (polSitios M.etiquetas D y) * ∑ b : Fin D.m → Bool, reparto b *
      ((∏ p ∈ enlaces D, ∑ t, campoB A D y l m b p t) *
        ∏ p ∈ D.primeros \ enlaces D, identB D y l m b p))) a (g:ℤ) := by
  have e : ∑ b : Fin D.m → Bool, reparto b * ((∏ p ∈ enlaces D, ∑ t, campoB A D y l m b p t) *
        ∏ p ∈ D.primeros \ enlaces D, identB D y l m b p) =
      num (prefactor M.T D y l m) * ∑ t : ↥(enlaces D) → Perfil,
        (ui^(ReinasCorrespondencia.libres (molde (D:=D) 0 t)).card *
        (sube u^(marcaIdentidad (molde (D:=D) 0 t)).card *
        ∏ p : ↥(enlaces D), sube (caminos A (t p) (D.lineaP M.T y l m p)
          (D.lineaP M.T y l m (D.par p))))) := by
    rw [mul_sum]
    simp_rw [← ladoFijo A y l m hv,porPerfiles,sum_mul,mul_sum]
    exact sum_comm
  rw [e,mul_left_comm (sube _),← mul_assoc,← numMul,leeEscala,mul_sum,leeLSuma]
  have lado (t : ↥(enlaces D) → Perfil) (P : Dos) (k L : ℕ) :
      leeL (sube (polSitios M.etiquetas D y) * (ui^L * (sube u^k * sube P))) a (g:ℤ) =
        lee ((polSitios M.etiquetas D y * u^k) * P) a (g+L) := by
    rw [mul_left_comm,leeUi,← map_pow,← map_mul,← map_mul,← mul_assoc,← Nat.cast_add,leeSube]
  unfold Red.punto
  split
  next h =>
    dsimp only
    refine congrArg₂ (·*·) rfl (sum_congr rfl fun t _ => ?_)
    have hq : (∏ p : ↥(enlaces D), caminos A (t p) (D.lineaP M.T y l m p)
        (D.lineaP M.T y l m (D.par p))) = ∏ p : ↥(enlaces D),
          matrizFinita A.S A.β A.δ A.E A.N (t p) ⟨_,(h p).1⟩ ⟨_,(h p).2⟩ :=
      prod_congr rfl fun p _ => dif_pos (h p)
    rw [← map_prod,lado t,hq,Producto.producto]
  next h =>
    unfold Red.dentro at h
    push_neg at h
    obtain ⟨p,hp⟩ := h
    symm
    rw [sum_eq_zero,mul_zero]
    intro t _
    rw [prod_eq_zero (mem_univ p),mul_zero,mul_zero,mul_zero]
    · simp [leeL]
    · unfold caminos
      rw [dif_neg (fun hh => hp hh.1 hh.2),map_zero]


end
end FilasR6.Cat
