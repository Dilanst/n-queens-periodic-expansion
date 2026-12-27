import ReinasTercero.DoceValorA

/-! # La parte principal de las doce parejas, segunda parte: dos sumas en una región

La suma en parejas de casillas es una suma en tres etiquetas enteras: la coordenada larga z, la corta y, y el
paso s. Los pasos s ≥ 0 dan una región con cinco caras; los pasos s < 0, la misma con la figura vuelta. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

variable {T : ∀ n, Fin n → Fin n → ℝ} {n : ℕ} {w ε : ℤ} {τ : Bool} {a b : Fin 4 → ℤ} {L : List (Cara Bool)}

/-! ## 1. La suma en parejas es una suma en z, y, s -/

theorem dv_sumaFigura (T : ∀ n, Fin n → Fin n → ℝ) (i : Fin 12) (n : ℕ) :
    ∑' p, dv_par T i n p = ∑' x : Fin 3 → ℤ, dv_peso T (dv_t i) (dv_a i) (dv_b i) n x := by
  let v (x : Fin 3 → ℤ) (k : Fin 4) : Bool → ℤ :=
    dv_ve (dv_t i) (x 0 + dv_a i k * x 2) (x 1 + dv_b i k * x 2)
  let j : (Fin 3 → ℤ) → (ℤ × ℤ) × ℤ × ℤ := fun x => ((v x 0 false,v x 0 true),(v x 1 false,v x 1 true))
  have hj : Function.Injective j := by
    intro x x' h
    simp only [j,v,Prod.mk.injEq] at h
    have e : x 0 = x' 0 ∧ x 1 = x' 1 ∧ x 2 = x' 2 := by
      revert h
      fin_cases i <;> simp [dv_ve,dv_t,dv_a,dv_b] <;> omega
    funext k
    fin_cases k
    · exact e.1
    · exact e.2.1
    · exact e.2.2
  have hs : Function.support (dv_par T i n) ⊆ Set.range j := by
    rintro ⟨⟨r,c⟩,r',c'⟩ h
    have h' : dv_par T i n ((r,c),r',c') ≠ 0 := h
    obtain ⟨n1,n2,_⟩ := dv_figura i 0 0 0
    unfold dv_par at h'
    dsimp only at h'
    split_ifs at h' with hl
    · have h1 := dv_cruceNada n1 (right_ne_zero_of_mul (left_ne_zero_of_mul h'))
      have h2 := dv_cruceNada n2 (right_ne_zero_of_mul h')
      obtain ⟨z,y,s,⟨e1,e2⟩,e3,e4⟩ := dv_figuraDe i hl h1 h2
      refine ⟨![z,y,s],?_⟩
      simp only [j,v,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons,Matrix.cons_val_two,
        Matrix.tail_cons,e1,e2,e3,e4]
    · exact absurd rfl h'
  have k := hj.tsum_eq (f := dv_par T i n) hs
  rw [← k]
  refine tsum_congr fun x => ?_
  obtain ⟨n1,n2,e0,e1,e2,e3,e4⟩ := dv_figura i (x 0) (x 1) (x 2)
  dsimp only at e0 e1 e2 e3 e4
  have p (k : Fin 4) : dv_pto (v x k false,v x k true) = v x k := by funext q; cases q <;> rfl
  have c1 := dv_cruce (T := T) (n := n) n1 (v x 2 false,v x 2 true)
  have c2 := dv_cruce (T := T) (n := n) n2 (v x 3 false,v x 3 true)
  rw [p] at c1 c2
  simp only [dv_par,j,p]
  rw [if_pos e0]
  simp only [v] at c1 c2 ⊢
  rw [e1,e2,e3,e4,c1,c2,dv_peso,Fin.prod_univ_four]

/-! ## 2. La red -/

/-- Fila y columna de la casilla (z + α s, y + β s), como formas enteras de z, y, s. -/
def dv_sig (τ : Bool) (α β : ℤ) : Bool → Fin 3 → ℤ := fun q => if q = τ then ![1,0,α] else ![0,1,β]

theorem dv_sigVale (τ : Bool) (α β : ℤ) (x : Fin 3 → ℤ) :
    lleva (dv_sig τ α β) x = dv_ve τ (x 0 + α * x 2) (x 1 + β * x 2) := by
  funext q
  unfold lleva dv_sig dv_ve
  rw [Fin.sum_univ_three]
  split_ifs <;> simp

/-- La región: las cuatro casillas dentro del tablero, con el paso desde ε. Sólo hacen falta cinco caras. Los
muros y las mallas son los de las cuatro casillas. -/
def dv_red (w ε : ℤ) (τ : Bool) (a b : Fin 4 → ℤ) (L : List (Cara Bool)) : Red (Fin 3) :=
  ⟨[⟨![1,0,0],0,0⟩,⟨![-1,0,-3],1,-1⟩,⟨![0,1,0],0,0⟩,⟨![0,-1,-w],1,-1⟩,⟨![0,0,1],0,-ε⟩],[],
    (List.finRange 4).flatMap fun k => (redCasilla []).muros.map (Cara.trae (dv_sig τ (a k) (b k))),
    (List.finRange 4).flatMap fun k => L.map (Cara.trae (dv_sig τ (a k) (b k)))⟩

theorem dv_dentro (x : Fin 3 → ℤ) : (dv_red w ε τ a b L).dentro n x ↔
    (0 ≤ x 0 ∧ x 0 + 3 * x 2 < n) ∧ (0 ≤ x 1 ∧ x 1 + w * x 2 < n) ∧ ε ≤ x 2 := by
  simp only [Red.dentro,dv_red,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Cara.en,afin,Fin.sum_univ_three]
  simp
  generalize w * x 2 = t
  omega

/-- La región cabe en la caja de radio n. -/
theorem dv_caja (h : dv_Llena w a b) (hε : 0 ≤ ε) {x : Fin 3 → ℤ} (hx : (dv_red w ε τ a b L).dentro n x) :
    EnCaja 1 n x := by
  obtain ⟨h0,h1,h2⟩ := (dv_dentro x).mp hx
  have hw := h.ancho
  intro k
  rw [abs_le]
  push_cast
  fin_cases k <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> rcases hw with rfl | rfl <;>
    constructor <;> omega

/-- Dentro de la región, las cuatro casillas están en el tablero. -/
theorem dv_enTablero (h : dv_Llena w a b) (hε : 0 ≤ ε) {x : Fin 3 → ℤ} (hx : (dv_red w ε τ a b L).dentro n x)
    (k : Fin 4) : (0 ≤ x 0 + a k * x 2 ∧ x 0 + a k * x 2 < n) ∧ 0 ≤ x 1 + b k * x 2 ∧ x 1 + b k * x 2 < n := by
  obtain ⟨h0,h1,h2⟩ := (dv_dentro x).mp hx
  have hs : 0 ≤ x 2 := hε.trans h2
  have p1 := mul_nonneg (h.a0 k) hs
  have p2 := mul_nonneg (h.b0 k) hs
  have p3 := mul_le_mul_of_nonneg_right (h.a3 k) hs
  have p4 := mul_le_mul_of_nonneg_right (h.bw k) hs
  exact ⟨⟨by linarith,by linarith⟩,by linarith,by linarith⟩

/-- Donde el peso no es nulo, las cuatro casillas están en el tablero. -/
theorem dv_pesoDentro {x : Fin 3 → ℤ} (h : dv_peso T τ a b n x ≠ 0) (k : Fin 4) :
    (0 ≤ x 0 + a k * x 2 ∧ x 0 + a k * x 2 < n) ∧ 0 ≤ x 1 + b k * x 2 ∧ x 1 + b k * x 2 < n := by
  have h1 := dv_tablaDentro (Finset.prod_ne_zero_iff.mp h k (mem_univ k))
  cases τ <;> simp only [dv_ve,if_true,Bool.false_eq_true,Bool.true_eq_false,if_false] at h1
  · exact h1
  · exact ⟨h1.2,h1.1⟩

/-- Con s ≥ 0, donde el peso no es nulo se está en la región. -/
theorem dv_pesoRegion (h : dv_Llena w a b) {x : Fin 3 → ℤ} (hp : dv_peso T τ a b n x ≠ 0) (hs : ε ≤ x 2) :
    (dv_red w ε τ a b L).dentro n x := by
  obtain ⟨k0,e0⟩ := h.ea0
  obtain ⟨k3,e3⟩ := h.ea3
  obtain ⟨j0,f0⟩ := h.eb0
  obtain ⟨jw,fw⟩ := h.ebw
  have h1 := dv_pesoDentro hp k0
  have h2 := dv_pesoDentro hp k3
  have h3 := dv_pesoDentro hp j0
  have h4 := dv_pesoDentro hp jw
  rw [e0] at h1
  rw [e3] at h2
  rw [f0] at h3
  rw [fw] at h4
  exact (dv_dentro x).mpr ⟨⟨by linarith [h1.1.1],h2.1.2⟩,⟨by linarith [h3.2.1],h4.2.2⟩,hs⟩

/-! ## 3. El paso negativo -/

/-- La vuelta: se mide desde el otro extremo de la figura y el paso cambia de signo. -/
def dv_vuelta (w : ℤ) (x : Fin 3 → ℤ) : Fin 3 → ℤ := ![x 0 + 3 * x 2,x 1 + w * x 2,-x 2]

theorem dv_vueltaDos (w : ℤ) : Function.Involutive (dv_vuelta w) := by
  intro x
  funext k
  fin_cases k <;> simp [dv_vuelta]

theorem dv_vueltaPeso (w : ℤ) (x : Fin 3 → ℤ) : dv_peso T τ a b n (dv_vuelta w x) =
    dv_peso T τ (fun k => 3 - a k) (fun k => w - b k) n x := by
  unfold dv_peso
  refine prod_congr rfl fun k _ => ?_
  have e1 : dv_vuelta w x 0 + a k * dv_vuelta w x 2 = x 0 + (3 - a k) * x 2 := by
    change x 0 + 3 * x 2 + a k * -x 2 = _; ring
  have e2 : dv_vuelta w x 1 + b k * dv_vuelta w x 2 = x 1 + (w - b k) * x 2 := by
    change x 1 + w * x 2 + b k * -x 2 = _; ring
  rw [e1,e2]

/-- La suma en todos los pasos es la de dos regiones: la de la figura y la de la figura vuelta. -/
theorem dv_partir (h : dv_Llena w a b) : ∑' x : Fin 3 → ℤ, dv_peso T τ a b n x =
    (∑ x ∈ cajaT (Fin 3) 1 n, if (dv_red w 0 τ a b L).dentro n x then dv_peso T τ a b n x else 0) +
    ∑ x ∈ cajaT (Fin 3) 1 n, if (dv_red w 1 τ (fun k => 3 - a k) (fun k => w - b k) L).dentro n x then
      dv_peso T τ (fun k => 3 - a k) (fun k => w - b k) n x else 0 := by
  let V : (Fin 3 → ℤ) → ℝ := dv_peso T τ a b n
  let V₁ : (Fin 3 → ℤ) → ℝ := fun x => if (dv_red w 0 τ a b L).dentro n x then V x else 0
  let V₂ : (Fin 3 → ℤ) → ℝ := fun x => if (dv_red w 1 τ (fun k => 3 - a k) (fun k => w - b k) L).dentro n x then
    dv_peso T τ (fun k => 3 - a k) (fun k => w - b k) n x else 0
  have c1 (x : Fin 3 → ℤ) (hx : x ∉ cajaT (Fin 3) 1 n) : V₁ x = 0 := by
    refine if_neg fun d => hx (enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp ?_))
    exact dv_caja h le_rfl d v
  have c2 (x : Fin 3 → ℤ) (hx : x ∉ cajaT (Fin 3) 1 n) : V₂ x = 0 := by
    refine if_neg fun d => hx (enCajaT.mpr fun v => mem_Icc.mpr (abs_le.mp ?_))
    exact dv_caja h.vuelta zero_le_one d v
  let ρ : (Fin 3 → ℤ) ≃ (Fin 3 → ℤ) := (dv_vueltaDos w).toPerm
  have e (x : Fin 3 → ℤ) : V x = V₁ x + V₂ (ρ x) := by
    have r2 : (ρ x) 2 = -x 2 := rfl
    have r : dv_peso T τ (fun k => 3 - a k) (fun k => w - b k) n (ρ x) = V x := by
      rw [← dv_vueltaPeso]
      exact congrArg V (dv_vueltaDos w x)
    by_cases hv : V x = 0
    · have a1 : V₁ x = 0 := by simp only [V₁,hv,ite_self]
      have a2 : V₂ (ρ x) = 0 := by simp only [V₂,r,hv,ite_self]
      rw [a1,a2,hv,add_zero]
    · by_cases hs : 0 ≤ x 2
      · have a1 : V₁ x = V x := if_pos (dv_pesoRegion h hv hs)
        have a2 : V₂ (ρ x) = 0 := if_neg fun d => by
          have := ((dv_dentro _).mp d).2.2
          rw [r2] at this
          omega
        rw [a1,a2,add_zero]
      · have a1 : V₁ x = 0 := if_neg fun d => hs ((dv_dentro _).mp d).2.2
        have a2 : V₂ (ρ x) = V x := by
          have d := dv_pesoRegion (T := T) (τ := τ) (n := n) (ε := 1) (L := L) h.vuelta (x := ρ x)
            (by rw [r]; exact hv) (by rw [r2]; omega)
          exact (if_pos d).trans r
        rw [a1,a2,zero_add]
  have s1 : Summable V₁ := summable_of_ne_finset_zero c1
  have s2 : Summable V₂ := summable_of_ne_finset_zero c2
  calc ∑' x, V x = ∑' x, (V₁ x + V₂ (ρ x)) := tsum_congr e
    _ = ∑' x, V₁ x + ∑' x, V₂ (ρ x) := s1.tsum_add (ρ.summable_iff.mpr s2)
    _ = ∑' x, V₁ x + ∑' x, V₂ x := by rw [ρ.tsum_eq V₂]
    _ = _ := by rw [tsum_eq_sum c1,tsum_eq_sum c2]

/-- La parte principal de cada pareja, como dos sumas en una región. -/
theorem dv_principal (L : List (Cara Bool)) (i : Fin 12) (n : ℕ) : principalDoce i n = (-1/2) *
    ((dv_red (dv_w i) 0 (dv_t i) (dv_a i) (dv_b i) L).suma 1 (dv_peso tablaRaiz (dv_t i) (dv_a i) (dv_b i)) n +
      (dv_red (dv_w i) 1 (dv_t i) (fun k => 3 - dv_a i k) (fun k => dv_w i - dv_b i k) L).suma 1
        (dv_peso tablaRaiz (dv_t i) (fun k => 3 - dv_a i k) fun k => dv_w i - dv_b i k) n) := by
  have h1 := dv_sumaPares tablaRaiz i n
  rw [dv_sumaFigura,dv_partir (L := L) (dv_llena i)] at h1
  unfold principalDoce Red.suma
  dsimp only at h1 ⊢
  rw [h1,Fintype.card_fin]
  ring

end
end ReinasTercero
#print axioms ReinasTercero.dv_principal
