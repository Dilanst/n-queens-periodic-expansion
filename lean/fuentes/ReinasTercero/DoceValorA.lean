import ReinasTercero.DoceMeta

/-! # La parte principal de las doce parejas, primera parte: de las parejas de casillas a tres etiquetas

Las cuatro casillas de una pareja (las dos de la línea común y los dos cruces) son un punto más un múltiplo del
paso s. Con una coordenada larga, donde los múltiplos van de 0 a 3, y otra corta, donde van de 0 a w (w = 2 en
las ocho axiales y w = 1 en las cuatro oblicuas), una sola tabla de números enteros da las doce. En las axiales
la paridad del cruce de las dos oblicuas obliga a un paso par, y s es su mitad. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

variable {T : ∀ n, Fin n → Fin n → ℝ} {n : ℕ} {F G : Fam}

/-! ## 1. El cruce de dos líneas por un punto entero -/

/-- Un punto entero, como etiquetas de casilla: `false` es la fila y `true` la columna. -/
def dv_pto (p : ℤ × ℤ) : Bool → ℤ := fun b => if b then p.2 else p.1

/-- Dos líneas de familias distintas se cortan en un punto como mucho. -/
theorem dv_unico (h : F ≠ G) {i j i' j' : ℤ} :
    (idx F i j = idx F i' j' ∧ idx G i j = idx G i' j') ↔ i = i' ∧ j = j' := by
  cases F <;> cases G <;> simp only [idx] <;> first | exact absurd rfl h | omega

theorem dv_deltas (h : F ≠ G) (i j : ℤ) (e : Fin n × Fin n) :
    delta (F,idx F i j) (lineaC n F e) * delta (G,idx G i j) (lineaC n G e) =
      if i = e.1 ∧ j = e.2 then 1 else 0 := by
  rw [← if_congr (dv_unico h) rfl rfl]
  unfold delta lineaC
  simp only [Prod.mk.injEq,true_and]
  by_cases a : idx F i j = idx F e.1 e.2 <;> by_cases b : idx G i j = idx G e.1 e.2 <;> simp [a,b]

/-- Fuera del tablero la tabla vale cero. -/
theorem dv_tablaDentro {x : Bool → ℤ} (h : tablaZ T n x ≠ 0) :
    (0 ≤ x false ∧ x false < n) ∧ 0 ≤ x true ∧ x true < n := by
  by_contra hx
  exact h (dif_neg hx)

theorem dv_tablaVale (e : Fin n × Fin n) : tablaZ T n (dv_pto (e.1,e.2)) = T n e.1 e.2 := by
  unfold tablaZ dv_pto
  rw [dif_pos (by simp)]
  simp

/-- El cruce de dos líneas por un punto entero es la tabla leída en él. -/
theorem dv_cruce (h : F ≠ G) (p : ℤ × ℤ) :
    cruceM T n (F,idx F p.1 p.2) (G,idx G p.1 p.2) = tablaZ T n (dv_pto p) := by
  obtain ⟨i,j⟩ := p
  unfold cruceM cruceFis
  rw [if_neg h]
  simp only [mul_assoc,dv_deltas h]
  by_cases hd : (0 ≤ i ∧ i < n) ∧ 0 ≤ j ∧ j < n
  · have hi : i.toNat < n := by omega
    have hj : j.toNat < n := by omega
    have e : dv_pto (i,j) = dv_pto (((⟨i.toNat,hi⟩ : Fin n) : ℤ),((⟨j.toNat,hj⟩ : Fin n) : ℤ)) := by
      simp only [Int.toNat_of_nonneg hd.1.1,Int.toNat_of_nonneg hd.2.1]
    rw [e,dv_tablaVale (⟨i.toNat,hi⟩,⟨j.toNat,hj⟩),
      sum_eq_single ((⟨i.toNat,hi⟩ : Fin n),(⟨j.toNat,hj⟩ : Fin n))]
    · rw [if_pos ⟨(Int.toNat_of_nonneg hd.1.1).symm,(Int.toNat_of_nonneg hd.2.1).symm⟩,mul_one]
    · intro e' _ hne
      rw [if_neg,mul_zero]
      rintro ⟨h1,h2⟩
      refine hne (Prod.ext (Fin.ext ?_) (Fin.ext ?_)) <;> dsimp only <;> omega
    · exact fun h => absurd (mem_univ _) h
  · have z : tablaZ T n (dv_pto (i,j)) = 0 := dif_neg hd
    rw [z]
    refine sum_eq_zero fun e _ => ?_
    rw [if_neg,mul_zero]
    rintro ⟨rfl,rfl⟩
    have := e.1.isLt; have := e.2.isLt
    omega

/-- Si el cruce no es nulo, hay un punto entero en las dos líneas. -/
theorem dv_cruceNada (h : F ≠ G) {v w : ℤ} (hc : cruceM T n (F,v) (G,w) ≠ 0) :
    ∃ i j : ℤ, v = idx F i j ∧ w = idx G i j := by
  by_contra hv
  push_neg at hv
  refine hc ?_
  unfold cruceM cruceFis
  rw [if_neg h]
  refine sum_eq_zero fun e _ => ?_
  by_cases a : v = idx F e.1 e.2
  · have : delta (G,w) (lineaC n G e) = 0 := by
      unfold delta lineaC
      rw [if_neg]
      intro b
      exact hv _ _ a (Prod.mk.inj b).2
    change _ * delta (G,w) (lineaC n G e) = 0
    rw [this,mul_zero]
  · have : delta (F,v) (lineaC n F e) = 0 := by
      unfold delta lineaC
      rw [if_neg]
      intro b
      exact a (Prod.mk.inj b).2
    change _ * delta (F,v) (lineaC n F e) * _ = 0
    rw [this,mul_zero,zero_mul]

/-! ## 2. Las doce figuras -/

/-- La coordenada larga de las cuatro casillas: el primer sitio, el segundo y los dos cruces. -/
def dv_a : Fin 12 → Fin 4 → ℤ := ![
  ![2,2,0,3],![1,1,3,0],![1,1,3,0],![2,2,3,0],![2,2,0,3],![1,1,3,0],![1,1,3,0],![2,2,3,0],
  ![1,2,3,0],![1,2,3,0],![2,1,0,3],![1,2,3,0]]

/-- La coordenada corta de las cuatro casillas. -/
def dv_b : Fin 12 → Fin 4 → ℤ := ![
  ![0,2,0,1],![0,2,0,1],![0,2,2,1],![0,2,1,2],![0,2,0,1],![0,2,0,1],![0,2,2,1],![0,2,1,2],
  ![0,1,0,1],![0,1,0,1],![0,1,0,1],![1,0,1,0]]

/-- Cuál es la coordenada larga: `false` la fila y `true` la columna. -/
def dv_t : Fin 12 → Bool := ![false,false,false,false,true,true,true,true,true,false,true,false]

/-- El ancho de la coordenada corta. -/
def dv_w : Fin 12 → ℤ := ![2,2,2,2,2,2,2,2,1,1,1,1]

/-- La casilla de coordenadas larga z y corta y. -/
def dv_ve (τ : Bool) (z y : ℤ) : Bool → ℤ := fun q => if q = τ then z else y

/-- Producto de las cuatro masas, con las etiquetas z, y, s. -/
def dv_peso (T : ∀ n, Fin n → Fin n → ℝ) (τ : Bool) (a b : Fin 4 → ℤ) (n : ℕ) (x : Fin 3 → ℤ) : ℝ :=
  ∏ k, tablaZ T n (dv_ve τ (x 0 + a k * x 2) (x 1 + b k * x 2))

/-- Lo que hace falta saber de una figura: recorre toda la larga y toda la corta. -/
structure dv_Llena (w : ℤ) (a b : Fin 4 → ℤ) : Prop where
  ancho : w = 1 ∨ w = 2
  a0 : ∀ k, 0 ≤ a k
  a3 : ∀ k, a k ≤ 3
  b0 : ∀ k, 0 ≤ b k
  bw : ∀ k, b k ≤ w
  ea0 : ∃ k, a k = 0
  ea3 : ∃ k, a k = 3
  eb0 : ∃ k, b k = 0
  ebw : ∃ k, b k = w

theorem dv_llena (i : Fin 12) : dv_Llena (dv_w i) (dv_a i) (dv_b i) := by
  constructor <;> revert i <;> decide

/-- La figura vuelta: es la que sale con el paso negativo. -/
theorem dv_Llena.vuelta {w : ℤ} {a b : Fin 4 → ℤ} (h : dv_Llena w a b) :
    dv_Llena w (fun k => 3 - a k) fun k => w - b k where
  ancho := h.ancho
  a0 := fun k => by have := h.a3 k; omega
  a3 := fun k => by have := h.a0 k; omega
  b0 := fun k => by have := h.bw k; omega
  bw := fun k => by have := h.b0 k; omega
  ea0 := h.ea3.imp fun k e => by omega
  ea3 := h.ea0.imp fun k e => by omega
  eb0 := h.ebw.imp fun k e => by omega
  ebw := h.eb0.imp fun k e => by omega

/-! ## 3. De las parejas de casillas a las tres etiquetas -/

/-- El término de la parte principal en dos puntos enteros. -/
def dv_par (T : ∀ n, Fin n → Fin n → ℝ) (i : Fin 12) (n : ℕ) (p : (ℤ × ℤ) × ℤ × ℤ) : ℝ :=
  let d := datosDoce i
  if idx d.1 p.1.1 p.1.2 = idx d.1 p.2.1 p.2.2 then
    tablaZ T n (dv_pto p.1) * tablaZ T n (dv_pto p.2) *
      cruceM T n (d.2.1.1,idx d.2.1.1 p.1.1 p.1.2) (d.2.1.2,idx d.2.1.2 p.2.1 p.2.2) *
      cruceM T n (d.2.2.1,idx d.2.2.1 p.1.1 p.1.2) (d.2.2.2,idx d.2.2.2 p.2.1 p.2.2) else 0

theorem dv_sumaPares (T : ∀ n, Fin n → Fin n → ℝ) (i : Fin 12) (n : ℕ) :
    (let d := datosDoce i
    ∑ e : Fin n × Fin n, ∑ e' : Fin n × Fin n, if idx d.1 e.1 e.2 = idx d.1 e'.1 e'.2 then
      T n e.1 e.2 * T n e'.1 e'.2 * cruceM T n (lineaC n d.2.1.1 e) (lineaC n d.2.1.2 e') *
        cruceM T n (lineaC n d.2.2.1 e) (lineaC n d.2.2.2 e') else 0) = ∑' p, dv_par T i n p := by
  let ι : (Fin n × Fin n) × Fin n × Fin n → (ℤ × ℤ) × ℤ × ℤ := fun e =>
    (((e.1.1:ℕ),(e.1.2:ℕ)),((e.2.1:ℕ),(e.2.2:ℕ)))
  have hι : Function.Injective ι := by
    rintro ⟨⟨a,b⟩,c,d⟩ ⟨⟨a',b'⟩,c',d'⟩ h
    simp only [ι,Prod.mk.injEq,Nat.cast_inj,Fin.val_inj] at h
    obtain ⟨⟨rfl,rfl⟩,rfl,rfl⟩ := h
    rfl
  have hs : Function.support (dv_par T i n) ⊆ Set.range ι := by
    rintro ⟨⟨r,c⟩,r',c'⟩ h
    have h' : dv_par T i n ((r,c),r',c') ≠ 0 := h
    unfold dv_par at h'
    dsimp only at h'
    split_ifs at h' with hl
    · have h1 := dv_tablaDentro (left_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h')))
      have h2 := dv_tablaDentro (right_ne_zero_of_mul (left_ne_zero_of_mul (left_ne_zero_of_mul h')))
      simp only [dv_pto,Bool.false_eq_true,if_false,if_true] at h1 h2
      refine ⟨((⟨r.toNat,by omega⟩,⟨c.toNat,by omega⟩),(⟨r'.toNat,by omega⟩,⟨c'.toNat,by omega⟩)),?_⟩
      simp only [ι,Prod.mk.injEq]
      omega
    · exact absurd rfl h'
  have k := hι.tsum_eq (f := dv_par T i n) hs
  rw [← k,tsum_fintype,Fintype.sum_prod_type fun e => dv_par T i n (ι e)]
  refine sum_congr rfl fun e _ => sum_congr rfl fun e' _ => ?_
  simp only [ι,dv_par]
  rw [dv_tablaVale e,dv_tablaVale e']
  rfl

/-- Las cuatro casillas de la figura i están donde dice la tabla: la línea común y los dos cruces. -/
theorem dv_figura (i : Fin 12) (z y s : ℤ) :
    let d := datosDoce i
    let p := fun k => (dv_ve (dv_t i) (z + dv_a i k * s) (y + dv_b i k * s) false,
      dv_ve (dv_t i) (z + dv_a i k * s) (y + dv_b i k * s) true)
    d.2.1.1 ≠ d.2.1.2 ∧ d.2.2.1 ≠ d.2.2.2 ∧
    idx d.1 (p 0).1 (p 0).2 = idx d.1 (p 1).1 (p 1).2 ∧
    idx d.2.1.1 (p 0).1 (p 0).2 = idx d.2.1.1 (p 2).1 (p 2).2 ∧
    idx d.2.1.2 (p 1).1 (p 1).2 = idx d.2.1.2 (p 2).1 (p 2).2 ∧
    idx d.2.2.1 (p 0).1 (p 0).2 = idx d.2.2.1 (p 3).1 (p 3).2 ∧
    idx d.2.2.2 (p 1).1 (p 1).2 = idx d.2.2.2 (p 3).1 (p 3).2 := by
  fin_cases i <;> refine ⟨by decide,by decide,?_⟩ <;>
    simp [datosDoce,dv_ve,dv_t,dv_a,dv_b,idx] <;> omega

/-- Dos puntos de la línea común con los dos cruces enteros son los dos primeros de una figura. -/
theorem dv_figuraDe (i : Fin 12) {r c r' c' : ℤ}
    (h0 : idx (datosDoce i).1 r c = idx (datosDoce i).1 r' c')
    (h1 : ∃ j k, idx (datosDoce i).2.1.1 r c = idx (datosDoce i).2.1.1 j k ∧
      idx (datosDoce i).2.1.2 r' c' = idx (datosDoce i).2.1.2 j k)
    (h2 : ∃ j k, idx (datosDoce i).2.2.1 r c = idx (datosDoce i).2.2.1 j k ∧
      idx (datosDoce i).2.2.2 r' c' = idx (datosDoce i).2.2.2 j k) :
    ∃ z y s : ℤ, (dv_ve (dv_t i) (z + dv_a i 0 * s) (y + dv_b i 0 * s) false = r ∧
      dv_ve (dv_t i) (z + dv_a i 0 * s) (y + dv_b i 0 * s) true = c) ∧
      dv_ve (dv_t i) (z + dv_a i 1 * s) (y + dv_b i 1 * s) false = r' ∧
      dv_ve (dv_t i) (z + dv_a i 1 * s) (y + dv_b i 1 * s) true = c' := by
  obtain ⟨j,k,h1,h1'⟩ := h1
  obtain ⟨j',k',h2,h2'⟩ := h2
  let y0 := if dv_t i then r else c
  let y1 := if dv_t i then r' else c'
  let z0 := if dv_t i then c else r
  let s := (y1-y0)/(dv_b i 1 - dv_b i 0)
  refine ⟨z0 - dv_a i 0 * s,y0 - dv_b i 0 * s,s,?_⟩
  revert h0 h1 h1' h2 h2'
  fin_cases i <;> simp [datosDoce,dv_ve,dv_t,dv_a,dv_b,idx,s,y0,y1,z0] <;> omega

end
end ReinasTercero
