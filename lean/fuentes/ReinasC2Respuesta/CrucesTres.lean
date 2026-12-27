import ReinasC2Respuesta.CrucesDos

/-! Transporte de las líneas compartidas, con los dos colores del tablero.
Cada entero t corresponde a un desplazamiento desde la casilla exterior.
La variable auxiliar u subdivide los pares de enteros consecutivos. -/
namespace ReinasC2Respuesta.Lineas
open Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia
open ReinasEstabilidad ReinasMascara ReinasTramo
open ReinasRefina ReinasRefina.Centros ReinasComponentes
open ReinasC2Campo.Malla (caraP)
open scoped Classical
noncomputable section
set_option maxHeartbeats 600000
set_option maxRecDepth 2600

variable {n r : ℕ} {i : Fin 4}

def abre (t : ℤ) (u : Fin r) := 2*((r:ℤ)*(t/2)+u.val)+t%2

theorem abrePar (t : ℤ) (u : Fin r) : abre t u % 2 = t%2 := by
  unfold abre
  omega

theorem abreIny {t s : ℤ} {u v : Fin r} (h : abre t u = abre s v) :
    t=s ∧ u=v := by
  have hp : t%2 = s%2 := by rw [← abrePar t u,← abrePar s v,h]
  unfold abre at h
  have hu : (u.val:ℤ) < r := by exact_mod_cast u.isLt
  have hv : (v.val:ℤ) < r := by exact_mod_cast v.isLt
  have h₀ : (0:ℤ) ≤ r := by positivity
  have he : t/2=s/2 := by
    rcases lt_trichotomy (t/2) (s/2) with lt|eq|gt
    · have hl := mul_le_mul_of_nonneg_left (show t/2+1 ≤ s/2 by omega) h₀
      rw [mul_add,mul_one] at hl
      omega
    · exact eq
    have hl := mul_le_mul_of_nonneg_left (show s/2+1 ≤ t/2 by omega) h₀
    rw [mul_add,mul_one] at hl
    omega
  rw [he] at h
  exact ⟨by omega,Fin.ext (by omega)⟩

theorem abreSob (hr : 0<r) (z : ℤ) : ∃ t : ℤ, ∃ u : Fin r, abre t u = z := by
  have hr' : (0:ℤ)<r := by positivity
  have he := Int.emod_add_ediv (z/2) (r:ℤ)
  have hs := Int.emod_nonneg (z/2) (ne_of_gt hr')
  have ht := Int.emod_lt_of_pos (z/2) hr'
  let u : Fin r := ⟨((z/2)%(r:ℤ)).toNat,by omega⟩
  let t := 2*((z/2)/(r:ℤ))+z%2
  have ht₁ : t/2 = (z/2)/(r:ℤ) := by unfold t; omega
  have ht₂ : t%2 = z%2 := by unfold t; omega
  have hu : (u.val:ℤ) = (z/2)%(r:ℤ) := Int.toNat_of_nonneg hs
  refine ⟨t,u,?_⟩
  rw [abre,ht₁,ht₂,hu]
  omega

theorem abreRadio (t : ℤ) (u : Fin r) :
    |abre t u - (r:ℤ)*t| ≤ 2*r := by
  have hu : (u.val:ℤ) < r := by exact_mod_cast u.isLt
  have h : (r:ℤ)*t = 2*(r*(t/2))+r*(t%2) := by
    calc
      _ = (r:ℤ)*(2*(t/2)+t%2) := congrArg (fun x : ℤ => (r:ℤ)*x) (by omega)
      _ = _ := by ring
  rw [h,abre,abs_le]
  rcases show t%2=0 ∨ t%2=1 by omega with he|he <;> rw [he] <;>
    simp only [mul_one,mul_zero] <;> omega

def dx (i : Fin 4) (t : ℤ) := if i=0 then (0:ℤ) else t
def dy (i : Fin 4) (t : ℤ) := if i=1 then (0:ℤ) else if i=3 then -t else t

def ubica (p q : PuntoV n) (i : Fin 4) (t : ℤ) : Prop :=
  (q.1.val:ℤ) = p.1.val + dx i t ∧ (q.2.val:ℤ) = p.2.val + dy i t

def offset (p q : PuntoV n) (i : Fin 4) :=
  if i=0 then (q.2.val:ℤ)-p.2.val else (q.1.val:ℤ)-p.1.val

theorem rectaClave (p q : PuntoV n) (i : Fin 4) :
    q ∈ rectaDe p i ↔ clave q i = clave p i := by
  constructor
  · intro h
    have e := (mem_filter.mp h).2
    have he := coordenada q i
    rw [e,coordenada] at he
    apply Fin.ext
    exact_mod_cast (add_right_cancel he).symm
  exact fun h => mem_filter.mpr ⟨mem_univ _,claveCara q p _ h⟩

theorem enRecta {p q : PuntoV n} (h : q ∈ rectaDe p i) :
    ubica p q i (offset p q i) := by
  have he := congrArg Fin.val ((rectaClave p q i).mp h)
  fin_cases i <;> simp +decide [clave,idA,idD,ubica,dx,dy,offset] at he ⊢ <;> omega

theorem dato {p q : PuntoV n} {t : ℤ} (h : ubica p q i t) :
    q ∈ rectaDe p i ∧ offset p q i = t := by
  rw [rectaClave,Fin.ext_iff]
  fin_cases i <;> simp +decide [clave,idA,idD,ubica,dx,dy,offset] at h ⊢ <;> omega

theorem unica {p q z : PuntoV n} {t : ℤ} (h : ubica p q i t) (k : ubica p z i t) :
    q=z := by
  unfold ubica at h k
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem existePunto (p : PuntoV n) (i : Fin 4) (t : ℤ)
    (hx : 0 ≤ (p.1.val:ℤ)+dx i t ∧ (p.1.val:ℤ)+dx i t < n)
    (hy : 0 ≤ (p.2.val:ℤ)+dy i t ∧ (p.2.val:ℤ)+dy i t < n) :
    ∃ q : PuntoV n, ubica p q i t := by
  exact ⟨(⟨((p.1.val:ℤ)+dx i t).toNat,by omega⟩,
    ⟨((p.2.val:ℤ)+dy i t).toNat,by omega⟩),
    Int.toNat_of_nonneg hx.1,Int.toNat_of_nonneg hy.1⟩

def une (p : PuntoV n) (p' : PuntoV (r*n)) (i : Fin 4)
    (x : PuntoV n × Fin r) (z : PuntoV (r*n)) : Prop :=
  x.1 ∈ rectaDe p i ∧ ubica p' z i (abre (offset p x.1 i) x.2)

variable {p : PuntoV n} {p' : PuntoV (r*n)} {x x' : PuntoV n × Fin r}
  {z z' : PuntoV (r*n)}

theorem funcion (h : une p p' i x z) (k : une p p' i x z') : z=z' :=
  unica h.2 k.2

theorem inyecta (h : une p p' i x z) (k : une p p' i x' z) : x=x' := by
  obtain ⟨he,hu⟩ := abreIny ((dato h.2).2.symm.trans (dato k.2).2)
  have hx := enRecta h.1
  rw [he] at hx
  exact Prod.ext (unica hx (enRecta k.1)) hu

theorem colores (a : cerca p p') (h : une p p' i x z) :
    clase x.1 = clase z ∧ ∀ k, (caraP x.1 k).1 = (caraP z k).1 := by
  have he := a.1
  have hx := enRecta h.1
  have hz := h.2
  have ht := abrePar (offset p x.1 i) x.2
  have hc : clase x.1 = clase z := by
    unfold clase at he ⊢
    fin_cases i <;> simp +decide [ubica,dx,dy] at hx hz ht <;> omega
  exact ⟨hc,hojasCarasCentro (parCentroSuma (p:=x.1) (q:=z) hc)⟩

theorem escalaMedios (a : Fin n) (b : Fin (r*n)) (c : ℝ) :
    |medio b-medio a| ≤ c/n ↔ |(b.val:ℝ)+1/2-r*(a.val+1/2)| ≤ c*r := by
  have hn := Nat.zero_lt_of_lt a.isLt
  have hr : 0<r := by
    by_contra! e
    have h₀ := Nat.zero_lt_of_lt b.isLt
    rw [show r=0 by omega,zero_mul] at h₀
    omega
  have e : medio b-medio a =
      ((b.val:ℝ)+1/2-r*(a.val+1/2))/(r*(n:ℝ)) := by
    rw [medio,medio,Nat.cast_mul]
    field_simp
    ring
  have hc : c/n = c*r/(r*(n:ℝ)) := by field_simp; ring
  have hp : 0 < (r:ℝ)*n := by positivity
  rw [e,hc,abs_div,abs_of_pos hp,div_le_div_iff_of_pos_right hp]

theorem centra (a : Fin n) (b : Fin (r*n))
    (h : |medio b-medio a| ≤ 3/(n:ℝ)) : |(b.val:ℤ)-r*a.val| ≤ 4*r := by
  have hn := Nat.zero_lt_of_lt a.isLt
  have hr : 0<r := by
    by_contra! e
    have h₀ := Nat.zero_lt_of_lt b.isLt
    rw [show r=0 by omega,zero_mul] at h₀
    omega
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have h' := abs_le.mp ((escalaMedios a b 3).mp h)
  have hc : |(b.val:ℝ)-r*a.val| ≤ 4*r := by
    obtain ⟨hl,hu⟩ := h'
    rw [abs_le]
    constructor <;> linarith only [hl,hu,hr']
  rw [abs_le] at hc ⊢
  exact_mod_cast hc

theorem aproxima (a : cerca p p') (i : Fin 4) (t : ℤ) (u : Fin r) :
    |(p'.1.val:ℤ)+dx i (abre t u)-r*((p.1.val:ℤ)+dx i t)| ≤ 6*r ∧
    |(p'.2.val:ℤ)+dy i (abre t u)-r*((p.2.val:ℤ)+dy i t)| ≤ 6*r := by
  have hx := centra _ _ a.2.1
  have hy := centra _ _ a.2.2
  have ht := abreRadio t u
  simp only [abs_le] at hx hy ht ⊢
  fin_cases i <;> simp +decide [dx,dy,mul_add,mul_neg] <;> omega

theorem convierte (a : Fin n) (b : Fin (r*n)) (h : |(b.val:ℤ)-r*a.val| ≤ 6*r) :
    |medio b-medio a| ≤ 7/(n:ℝ) := by
  have hn := Nat.zero_lt_of_lt a.isLt
  have hr : 0<r := by
    by_contra! e
    have h₀ := Nat.zero_lt_of_lt b.isLt
    rw [show r=0 by omega,zero_mul] at h₀
    omega
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have hc : |(b.val:ℝ)-r*a.val| ≤ 6*r := by
    rw [abs_le] at h ⊢
    exact_mod_cast h
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  rw [escalaMedios,abs_le]
  constructor <;> linarith only [hl,hu,hr']

theorem distancia (a : cerca p p') (h : une p p' i x z) :
    |medio z.1-medio x.1.1| ≤ 7/(n:ℝ) ∧ |medio z.2-medio x.1.2| ≤ 7/(n:ℝ) := by
  have hh := aproxima a i (offset p x.1 i) x.2
  have hx := enRecta h.1
  rw [← hx.1,← hx.2,← h.2.1,← h.2.2] at hh
  exact ⟨convierte _ _ hh.1,convierte _ _ hh.2⟩

/-- Solo se descartan extremos de coordenadas que varían sobre la recta. -/
def extremos (p : PuntoV n) (i k : Fin 4) (d : ℕ) : Finset (PuntoV n) :=
  if i=k then ∅ else
    ((rectaDe p i).filter fun q => |(caraP q k).2-0| ≤ (d:ℝ)/n) ∪
    ((rectaDe p i).filter fun q => |(caraP q k).2-1| ≤ (d:ℝ)/n)

def puntas (p : PuntoV n) (i : Fin 4) (d : ℕ) := extremos p i 0 d ∪ extremos p i 1 d

theorem cuentaPuntas (p : PuntoV n) (i : Fin 4) (d : ℕ) :
    (puntas p i d).card ≤ 4*(2*d+1) := by
  have h (k : Fin 4) : (extremos p i k d).card ≤ (2*d+1)+(2*d+1) := by
    unfold extremos
    split
    · simp
    next ne =>
      exact (card_union_le _ _).trans
        (Nat.add_le_add (bandaRecta ne p d 0) (bandaRecta ne p d 1))
  exact (card_union_le _ _).trans ((Nat.add_le_add (h 0) (h 1)).trans_eq (by omega))

theorem interno {q : PuntoV n} {k : Fin 4} {d : ℕ}
    (hq : q ∈ rectaDe p i) (h : q ∉ extremos p i k d) (ne : i ≠ k)
    (b : Fin n) (hb : (caraP q k).2 = medio b) :
    d ≤ b.val ∧ b.val+d < n := by
  have hn := Nat.zero_lt_of_lt b.isLt
  have hd : (0:ℝ) ≤ d := by positivity
  have hi : (b.val:ℝ)+1 ≤ n := by exact_mod_cast (show b.val+1 ≤ n from b.isLt)
  have hp : (0:ℝ) ≤ b.val := by positivity
  rw [extremos,if_neg ne] at h
  constructor
  · by_contra! bad
    have h₁ : (b.val:ℝ)+1 ≤ d := by exact_mod_cast (show b.val+1 ≤ d by omega)
    apply h
    refine mem_union_left _ (mem_filter.mpr ⟨hq,?_⟩)
    have hn' : (0:ℝ)<n := by positivity
    rw [hb,sub_zero,medio,abs_div,abs_of_pos hn',div_le_div_iff_of_pos_right hn',abs_le]
    constructor <;> linarith only [hp,h₁,hd]
  · by_contra! bad
    have h₂ : (n:ℝ) ≤ b.val+d := by exact_mod_cast bad
    apply h
    refine mem_union_right _ (mem_filter.mpr ⟨hq,?_⟩)
    have hn' : (0:ℝ)<n := by positivity
    have he : medio b - 1 = ((b.val:ℝ)+1/2-n)/n := by
      rw [medio]
      field_simp <;> ring
    rw [hb,he,abs_div,abs_of_pos hn',div_le_div_iff_of_pos_right hn',abs_le]
    constructor <;> linarith only [hi,h₂,hd]

theorem dentroFina (hr : 0<r) {v : ℤ} {b : Fin n}
    (hb : 7 ≤ b.val ∧ b.val+7 < n) (hv : |v-(r:ℤ)*b.val| ≤ 6*r) :
    0 ≤ v ∧ v < ((r*n:ℕ):ℤ) := by
  rw [abs_le] at hv
  have hl : (r:ℤ)*7 ≤ r*(b.val:ℤ) := by exact_mod_cast Nat.mul_le_mul_left r hb.1
  have hu : (r:ℤ)*(b.val+7) ≤ r*(n:ℤ) := by
    exact_mod_cast Nat.mul_le_mul_left r (le_of_lt hb.2)
  rw [mul_add] at hu
  push_cast
  omega

theorem dentroBase (hr : 0<r) {v : ℤ} {b : Fin (r*n)}
    (hb : 7*r ≤ b.val ∧ b.val+7*r < r*n) (hv : |(b.val:ℤ)-r*v| ≤ 6*r) :
    0 ≤ v ∧ v < n := by
  have hp : (0:ℤ)<r := by positivity
  rw [abs_le] at hv
  have hu : (b.val:ℤ)+7*r < r*(n:ℤ) := by exact_mod_cast hb.2
  constructor
  · by_contra! he
    have he' := mul_neg_of_pos_of_neg hp he
    omega
  · by_contra! he
    have he' := mul_le_mul_of_nonneg_left he hp.le
    omega

theorem acotaIndice {m : ℕ} (b : Fin m) : 0 ≤ (b.val:ℤ) ∧ (b.val:ℤ) < m :=
  ⟨by positivity,by exact_mod_cast b.isLt⟩

theorem ida (a : cerca p p') {q : PuntoV n} (hq : q ∈ rectaDe p i)
    (h : q ∉ puntas p i 7) (u : Fin r) :
    ∃! z, une p p' i (q,u) z := by
  have hr := Nat.zero_lt_of_lt u.isLt
  have hx := enRecta hq
  have he := aproxima a i (offset p q i) u
  rw [← hx.1,← hx.2] at he
  suffices ∃ z, ubica p' z i (abre (offset p q i) u) by
    obtain ⟨z,hz⟩ := this
    exact ⟨z,⟨hq,hz⟩,fun _ k => funcion k ⟨hq,hz⟩⟩
  apply existePunto
  · by_cases e : i=0
    · simpa only [dx,if_pos e,add_zero] using acotaIndice p'.1
    have h₁ := interno (d:=7) (k:=0) hq (fun k => h (mem_union_left _ k)) e q.1 rfl
    exact dentroFina hr h₁ he.1
  · by_cases e : i=1
    · simpa only [dy,if_pos e,add_zero] using acotaIndice p'.2
    have h₂ := interno (d:=7) (k:=1) hq (fun k => h (mem_union_right _ k)) e q.2 rfl
    exact dentroFina hr h₂ he.2

theorem regreso (a : cerca p p') (hz : z ∈ rectaDe p' i)
    (h : z ∉ puntas p' i (7*r)) :
    ∃! x, une p p' i x z := by
  have hr : 0<r := by
    by_contra! e
    have h₀ := Nat.zero_lt_of_lt z.1.isLt
    rw [show r=0 by omega,zero_mul] at h₀
    omega
  have hx := enRecta hz
  obtain ⟨t,u,ht⟩ := abreSob hr (offset p' z i)
  have he := aproxima a i t u
  rw [ht,← hx.1,← hx.2] at he
  suffices ∃ q, ubica p q i t by
    obtain ⟨q,hq⟩ := this
    obtain ⟨hq',he'⟩ := dato hq
    have hh : une p p' i (q,u) z := by
      refine ⟨hq',?_⟩
      change ubica p' z i (abre (offset p q i) u)
      rw [he',ht]
      exact hx
    exact ⟨(q,u),hh,fun _ k => inyecta k hh⟩
  apply existePunto
  · by_cases e : i=0
    · simpa only [dx,if_pos e,add_zero] using acotaIndice p.1
    have h₁ := interno (d:=7*r) (k:=0) hz (fun k => h (mem_union_left _ k)) e z.1 rfl
    exact dentroBase hr h₁ he.1
  · by_cases e : i=1
    · simpa only [dy,if_pos e,add_zero] using acotaIndice p.2
    have h₂ := interno (d:=7*r) (k:=1) hz (fun k => h (mem_union_right _ k)) e z.2 rfl
    exact dentroBase hr h₂ he.2


theorem distanciaCara {q : PuntoV n} {w : PuntoV (r*n)} (k : Fin 4)
    (hc : clase q = clase w)
    (hd : |medio w.1-medio q.1| ≤ 7/(n:ℝ) ∧ |medio w.2-medio q.2| ≤ 7/(n:ℝ)) :
    |(caraP w k).2 - (caraP q k).2| ≤ ((14:ℕ):ℝ)/n := by
  let j := (caraP q k).1
  have ej : j = (caraP w k).1 := hojasCarasCentro (parCentroSuma (p:=q) (q:=w) hc) k
  have eq : centroHoja q j = caraP q k := centroCara q k
  have ew : centroHoja w j = caraP w k := by rw [ej]; exact centroCara w k
  rw [← ew,← eq]
  exact (distanciaPuntoHoja j _ _ _ _).trans ((add_le_add hd.1 hd.2).trans_eq (by norm_num; ring))

end
end ReinasC2Respuesta.Lineas

