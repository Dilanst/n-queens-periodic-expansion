import ReinasTercero.PerfilRegularB
import ReinasTercero.PerfilRegularD

/-! # De una función en una hoja a un peso regular en las etiquetas de su familia. Demostrado.

`pr_regular`: r0 y r1 salen de la cota y de la constante de Lipschitz en la hoja entera; r2, de las dos
diferencias, porque el muro central deja los cuatro nodos al mismo lado; r3, con k = 3, de que la función sea C³
en cada tramo de una malla racional 1/m. Las mallas son las rectas 2 m v + m p = 2 c n, con p el doble del
desplazamiento del nodo: lejos de ellas, los nodos de los cuatro tableros están en el mismo tramo. -/
namespace ReinasTercero
open Set ReinasCoste ReinasOperador ReinasMalla
noncomputable section
set_option linter.unusedSectionVars false

variable {F : Fam} {e : ℤ}

/-! ## 1. Los nodos -/

/-- El nodo de la etiqueta v. -/
def pr_nodo (F : Fam) (n : ℕ) (v : ℤ) : ℝ := ((v:ℝ)+paso F/2)/n

theorem pr_hojas (F : Fam) (v e : ℤ) :
    iniZ (hojaL F v) = iniZ (hojaL F e) ∧ finZ (hojaL F v) = finZ (hojaL F e) := by
  cases F <;> simp only [hojaL,and_self] <;> split_ifs <;> exact ⟨rfl,rfl⟩

theorem pr_nodoDentro {n : ℕ} (hn : 0 < n) {v : ℤ} (hv : v ∈ lineasFis n F) (e : ℤ) :
    (iniZ (hojaL F e):ℝ) ≤ pr_nodo F n v ∧ pr_nodo F n v < finZ (hojaL F e) := by
  have h := rangoNodo hn hv
  rwa [(pr_hojas F v e).1,(pr_hojas F v e).2] at h

theorem pr_extremos (i : Fin 6) : -1 ≤ iniZ i ∧ finZ i ≤ 2 := by
  unfold iniZ finZ; constructor <;> split_ifs <;> norm_num

theorem pr_nodoCota {n : ℕ} (hn : 0 < n) {v : ℤ} (hv : v ∈ lineasFis n F) : |pr_nodo F n v| ≤ 2 := by
  obtain ⟨h1,h2⟩ := pr_nodoDentro hn hv 0
  obtain ⟨k1,k2⟩ := pr_extremos (hojaL F 0)
  have k1' : (-1:ℝ) ≤ iniZ (hojaL F 0) := by exact_mod_cast k1
  have k2' : (finZ (hojaL F 0):ℝ) ≤ 2 := by exact_mod_cast k2
  rw [abs_le]; constructor <;> linarith

/-- Un paso mueve el nodo O(1/n). -/
theorem pr_salto {n : ℕ} (hn : 0 < n) (v s : ℤ) :
    pr_nodo F (n+2) (v+s) - pr_nodo F n v = (s - 2*pr_nodo F n v)/(n+2) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold pr_nodo; push_cast; field_simp; ring

/-- Las segundas diferencias de los nodos son O(1/n²). -/
theorem pr_saltoDos {n : ℕ} (hn : 0 < n) (v s t : ℤ) :
    pr_nodo F (n+2+2) (v+t+s) - (pr_nodo F (n+2) (v+s) + pr_nodo F (n+2) (v+t) - pr_nodo F n v) =
      (8*pr_nodo F n v - 2*s - 2*t)/((n+2)*(n+4)) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold pr_nodo; push_cast
  rw [show (n:ℝ)+2+2 = n+4 by ring]
  field_simp; ring

theorem pr_saltoCota {n B : ℕ} (hn : 0 < n) {v s : ℤ} (hv : v ∈ lineasFis n F) (hs : |s| ≤ B) :
    |pr_nodo F (n+2) (v+s) - pr_nodo F n v| ≤ (B+4)/n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hs' : |(s:ℝ)| ≤ B := by exact_mod_cast hs
  rw [pr_salto hn,abs_div,abs_of_pos (by positivity : (0:ℝ) < n+2)]
  refine div_le_div₀ (by positivity) ?_ hp (by linarith)
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_two]
  linarith [pr_nodoCota hn hv]

theorem pr_saltoDosCota {n B : ℕ} (hn : 0 < n) {v s t : ℤ} (hv : v ∈ lineasFis n F) (hs : |s| ≤ B)
    (ht : |t| ≤ B) :
    |pr_nodo F (n+2+2) (v+t+s) - (pr_nodo F (n+2) (v+s) + pr_nodo F (n+2) (v+t) - pr_nodo F n v)| ≤
      (16+4*B)/(n:ℝ)^2 := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hs' : |(s:ℝ)| ≤ B := by exact_mod_cast hs
  have ht' : |(t:ℝ)| ≤ B := by exact_mod_cast ht
  rw [pr_saltoDos hn,abs_div,abs_of_pos (by positivity : (0:ℝ) < (n+2)*(n+4))]
  refine div_le_div₀ (by positivity) ?_ (by positivity) (by nlinarith)
  refine (abs_sub _ _).trans ((add_le_add_right (abs_sub _ _) _).trans ?_)
  rw [abs_mul,abs_mul,abs_mul,abs_two,abs_of_pos (by norm_num : (0:ℝ) < 8)]
  linarith [pr_nodoCota hn hv]

/-! ## 2. El muro central deja los cuatro nodos al mismo lado -/

theorem pr_ladoMas {n : ℕ} (hn : 0 < n) {v : ℤ} {c : ℝ} (h : c*n ≤ (v:ℝ)+paso F/2) : c ≤ pr_nodo F n v := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold pr_nodo; rwa [le_div_iff₀ hp]

theorem pr_ladoMenos {n : ℕ} (hn : 0 < n) {v : ℤ} {c : ℝ} (h : (v:ℝ)+paso F/2 ≤ c*n) : pr_nodo F n v ≤ c := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  unfold pr_nodo; rwa [div_le_iff₀ hp]

/-- Los cuatro nodos de dos pasos están en el mismo tramo de la hoja. -/
theorem pr_mismoTrozo {n B : ℕ} {M : ℤ} (hM : 2*B+4 ≤ M) (hn : 0 < n) {x s t : Unit → ℤ}
    {mallas : List (Cara Unit)} (hs : |s ()| ≤ B) (ht : |t ()| ≤ B) (h0 : x () ∈ lineasFis n F)
    (h1 : x () + s () ∈ lineasFis (n+2) F) (h2 : x () + t () ∈ lineasFis (n+2) F)
    (h3 : x () + t () + s () ∈ lineasFis (n+2+2) F)
    (hW : ∀ W ∈ (redLinea F mallas).muros, M < |W.en n x| ∨ (W.sube s = 0 ∧ W.sube t = 0)) (e : ℤ) :
    ∃ l r, pr_Trozo (hojaL F e) l r ∧ pr_nodo F n (x ()) ∈ Icc l r ∧ pr_nodo F (n+2) (x ()+s ()) ∈ Icc l r ∧
      pr_nodo F (n+2) (x ()+t ()) ∈ Icc l r ∧ pr_nodo F (n+2+2) (x ()+t ()+s ()) ∈ Icc l r := by
  have d0 := pr_nodoDentro hn h0 e
  have d1 := pr_nodoDentro (by omega) h1 e
  have d2 := pr_nodoDentro (by omega) h2 e
  have d3 := pr_nodoDentro (by omega) h3 e
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  obtain ⟨s1,s2⟩ := abs_le.mp hs
  obtain ⟨t1,t2⟩ := abs_le.mp ht
  obtain ⟨⟨a0,a1,a2,a3,a4,a5⟩,b0,b1,b2,b3,b4,b5⟩ := tablaHojas
  cases F with
  | R =>
    rw [show hojaL .R e = 0 from rfl,a0,b0] at d0 d1 d2 d3
    push_cast at d0 d1 d2 d3
    exact ⟨0,1,⟨rfl,rfl⟩,⟨d0.1,d0.2.le⟩,⟨d1.1,d1.2.le⟩,⟨d2.1,d2.2.le⟩,d3.1,d3.2.le⟩
  | C =>
    rw [show hojaL .C e = 1 from rfl,a1,b1] at d0 d1 d2 d3
    push_cast at d0 d1 d2 d3
    exact ⟨0,1,⟨rfl,rfl⟩,⟨d0.1,d0.2.le⟩,⟨d1.1,d1.2.le⟩,⟨d2.1,d2.2.le⟩,d3.1,d3.2.le⟩
  | D =>
    have w := hW _ (show _ ∈ rangoMuros .D () from List.mem_cons_self)
    simp only [Cara.en,Cara.sube,afin,Finset.univ_unique,Finset.sum_singleton,PUnit.default_eq_unit,
      Pi.single_eq_same,one_mul,zero_mul,mul_zero,add_zero] at w
    change M < |x ()| ∨ (s () = 0 ∧ t () = 0) at w
    have hi : iniZ (hojaL .D e) = -1 ∧ finZ (hojaL .D e) = 1 := by
      simp only [hojaL]; split_ifs <;> exact ⟨rfl,rfl⟩
    have tr (l r : ℝ) (h : (l = -1 ∧ r = 0) ∨ (l = 0 ∧ r = 1)) : pr_Trozo (hojaL .D e) l r := by
      simp only [hojaL]; split_ifs <;> exact h
    rw [hi.1,hi.2] at d0 d1 d2 d3
    push_cast at d0 d1 d2 d3
    have cl : (0 ≤ x () ∧ 0 ≤ x () + s () ∧ 0 ≤ x () + t () ∧ 0 ≤ x () + t () + s ()) ∨
        (x () ≤ 0 ∧ x () + s () ≤ 0 ∧ x () + t () ≤ 0 ∧ x () + t () + s () ≤ 0) := by
      rcases le_total 0 (x ()) with h | h
      · rw [abs_of_nonneg h] at w; omega
      · rw [abs_of_nonpos h] at w; omega
    have mas {k : ℕ} (hk : 0 < k) {v : ℤ} (h : 0 ≤ v) : 0 ≤ pr_nodo .D k v :=
      pr_ladoMas hk (by simp only [paso]; push_cast; rw [zero_mul]; have : (0:ℝ) ≤ v := by exact_mod_cast h
                        linarith)
    have menos {k : ℕ} (hk : 0 < k) {v : ℤ} (h : v ≤ 0) : pr_nodo .D k v ≤ 0 :=
      pr_ladoMenos hk (by simp only [paso]; push_cast; rw [zero_mul]; have : (v:ℝ) ≤ 0 := by exact_mod_cast h
                          linarith)
    rcases cl with ⟨c0,c1,c2,c3⟩ | ⟨c0,c1,c2,c3⟩
    · exact ⟨0,1,tr _ _ (Or.inr ⟨rfl,rfl⟩),⟨mas hn c0,d0.2.le⟩,⟨mas (by omega) c1,d1.2.le⟩,
        ⟨mas (by omega) c2,d2.2.le⟩,mas (by omega) c3,d3.2.le⟩
    · exact ⟨-1,0,tr _ _ (Or.inl ⟨rfl,rfl⟩),⟨d0.1,menos hn c0⟩,⟨d1.1,menos (by omega) c1⟩,
        ⟨d2.1,menos (by omega) c2⟩,d3.1,menos (by omega) c3⟩
  | A =>
    have w := hW _ (show _ ∈ rangoMuros .A () from List.mem_cons_self)
    simp only [Cara.en,Cara.sube,afin,Finset.univ_unique,Finset.sum_singleton,PUnit.default_eq_unit,
      Pi.single_eq_same,one_mul] at w
    change M < |x () + -1*(n:ℤ) + 1| ∨ (s () + 2*-1 = 0 ∧ t () + 2*-1 = 0) at w
    have hi : iniZ (hojaL .A e) = 0 ∧ finZ (hojaL .A e) = 2 := by
      simp only [hojaL]; split_ifs <;> exact ⟨rfl,rfl⟩
    have tr (l r : ℝ) (h : (l = 0 ∧ r = 1) ∨ (l = 1 ∧ r = 2)) : pr_Trozo (hojaL .A e) l r := by
      simp only [hojaL]; split_ifs <;> exact h
    rw [hi.1,hi.2] at d0 d1 d2 d3
    push_cast at d0 d1 d2 d3
    have cl : ((n:ℤ) ≤ x () + 1 ∧ (n:ℤ)+2 ≤ x () + s () + 1 ∧ (n:ℤ)+2 ≤ x () + t () + 1 ∧
          (n:ℤ)+2+2 ≤ x () + t () + s () + 1) ∨
        (x () + 1 ≤ n ∧ x () + s () + 1 ≤ (n:ℤ)+2 ∧ x () + t () + 1 ≤ (n:ℤ)+2 ∧
          x () + t () + s () + 1 ≤ (n:ℤ)+2+2) := by
      rcases le_total 0 (x () + -1*(n:ℤ) + 1) with h | h
      · rw [abs_of_nonneg h] at w; omega
      · rw [abs_of_nonpos h] at w; omega
    have mas {k : ℕ} (hk : 0 < k) {v : ℤ} (h : (k:ℤ) ≤ v + 1) : 1 ≤ pr_nodo .A k v :=
      pr_ladoMas hk (by simp only [paso]; push_cast; have : (k:ℝ) ≤ v + 1 := by exact_mod_cast h
                        linarith)
    have menos {k : ℕ} (hk : 0 < k) {v : ℤ} (h : v + 1 ≤ (k:ℤ)) : pr_nodo .A k v ≤ 1 :=
      pr_ladoMenos hk (by simp only [paso]; push_cast; have : (v:ℝ) + 1 ≤ k := by exact_mod_cast h
                          linarith)
    rcases cl with ⟨c0,c1,c2,c3⟩ | ⟨c0,c1,c2,c3⟩
    · exact ⟨1,2,tr _ _ (Or.inr ⟨rfl,rfl⟩),⟨mas hn c0,d0.2.le⟩,
        ⟨mas (by omega) (by push_cast; exact c1),d1.2.le⟩,⟨mas (by omega) (by push_cast; exact c2),d2.2.le⟩,
        mas (by omega) (by push_cast; exact c3),d3.2.le⟩
    · exact ⟨0,1,tr _ _ (Or.inl ⟨rfl,rfl⟩),⟨d0.1,menos hn c0⟩,
        ⟨d1.1,menos (by omega) (by push_cast; exact c1)⟩,⟨d2.1,menos (by omega) (by push_cast; exact c2)⟩,
        d3.1,menos (by omega) (by push_cast; exact c3)⟩

/-! ## 3. Las mallas -/

/-- El corte c/m de la hoja, en las etiquetas: 2 m v + m p = 2 c n. -/
def pr_malla (F : Fam) (m : ℕ) (c : ℤ) : Cara Unit := ⟨fun _ => 2*m,-2*c,m*paso F⟩

def pr_mallas (F : Fam) (m : ℕ) : List (Cara Unit) :=
  (List.range (3*m+1)).map fun i : ℕ => pr_malla F m ((i:ℤ)-m)

theorem pr_enMallas {m : ℕ} {c : ℤ} (h1 : -(m:ℤ) ≤ c) (h2 : c ≤ 2*m) : pr_malla F m c ∈ pr_mallas F m := by
  have k : (c+m).toNat < 3*m+1 := by omega
  refine List.mem_map.mpr ⟨(c+m).toNat,List.mem_range.mpr k,?_⟩
  rw [show (((c+m).toNat:ℕ):ℤ) - m = c by omega]

theorem pr_mallasDir {m : ℕ} (hm : 0 < m) : ∀ W ∈ pr_mallas F m, W.c ≠ 0 := by
  intro W hW h
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hW
  have := congrFun h ()
  simp only [pr_malla,Pi.zero_apply] at this
  omega

theorem pr_mallaEn (m : ℕ) (c : ℤ) (n : ℕ) (x : Unit → ℤ) :
    (((pr_malla F m c).en n x : ℤ) : ℝ) = 2*(m*((x ():ℝ)+paso F/2) - c*n) := by
  simp only [pr_malla,Cara.en,afin,Finset.univ_unique,Finset.sum_singleton,PUnit.default_eq_unit]
  push_cast; ring

/-- Lejos de las mallas, los nodos de cuatro tableros seguidos están en el mismo tramo. -/
theorem pr_mismoTramo {m n : ℕ} {M : ℤ} (hm : 0 < m) (hM : 24*(m:ℤ) ≤ M) (hn : 0 < n) {x : Unit → ℤ}
    (h0 : x () ∈ lineasFis n F) (hW : ∀ W ∈ pr_mallas F m, M < |W.en n x|) (e : ℤ) :
    ∃ j : ℤ, iniZ (hojaL F e)*m ≤ j ∧ j+1 ≤ finZ (hojaL F e)*m ∧ ∀ i ≤ 3,
      ((x ():ℝ)+paso F/2)/((n+2*i:ℕ):ℝ) ∈ Icc ((j:ℝ)/m) (((j:ℝ)+1)/m) := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  obtain ⟨d1,d2⟩ := pr_nodoDentro hn h0 e
  obtain ⟨k1,k2⟩ := pr_extremos (hojaL F e)
  let r : ℝ := (x ():ℝ)+paso F/2
  have er : pr_nodo F n (x ()) = r/n := rfl
  rw [er] at d1 d2
  let j : ℤ := ⌊(m:ℝ)*(r/n)⌋
  have j1 : iniZ (hojaL F e)*m ≤ j := by
    refine Int.le_floor.mpr ?_
    push_cast; rw [mul_comm]; exact mul_le_mul_of_nonneg_left d1 hm'.le
  have j2 : j+1 ≤ finZ (hojaL F e)*m := by
    refine Int.add_one_le_iff.mpr (Int.floor_lt.mpr ?_)
    push_cast; rw [mul_comm]; exact mul_lt_mul_of_pos_right d2 hm'
  have f1 : (j:ℝ) ≤ m*(r/n) := Int.floor_le _
  have f2 : m*(r/n) < (j:ℝ)+1 := Int.lt_floor_add_one _
  have f1' : (j:ℝ)*n ≤ m*r := by rwa [← mul_div_assoc,le_div_iff₀ hp] at f1
  have f2' : m*r < ((j:ℝ)+1)*n := by rwa [← mul_div_assoc,div_lt_iff₀ hp] at f2
  have mz : (0:ℤ) < m := by exact_mod_cast hm
  have q1 : -(m:ℤ) ≤ j := by nlinarith
  have q2 : j+1 ≤ 2*m := by nlinarith
  have q1' : -(m:ℝ) ≤ j := by exact_mod_cast q1
  have q2' : (j:ℝ)+1 ≤ 2*m := by exact_mod_cast q2
  have hM' : 24*(m:ℝ) ≤ M := by exact_mod_cast hM
  -- A la derecha del corte j y a la izquierda del corte j + 1, con margen.
  have g1 : (M:ℝ) < 2*(m*r - j*n) := by
    have h := hW _ (pr_enMallas q1 (by omega))
    have h' : (M:ℝ) < |(((pr_malla F m j).en n x : ℤ) : ℝ)| := by exact_mod_cast h
    rw [pr_mallaEn,abs_of_nonneg (by change 0 ≤ 2*(m*r - j*n); linarith)] at h'
    exact h'
  have g2 : (M:ℝ) < 2*(((j:ℝ)+1)*n - m*r) := by
    have h := hW _ (pr_enMallas (c := j+1) (by omega) q2)
    have h' : (M:ℝ) < |(((pr_malla F m (j+1)).en n x : ℤ) : ℝ)| := by exact_mod_cast h
    rw [pr_mallaEn] at h'
    push_cast at h'
    rw [abs_of_nonpos (by change 2*(m*r - ((j:ℝ)+1)*n) ≤ 0; linarith)] at h'
    change (M:ℝ) < -(2*(m*r - ((j:ℝ)+1)*n)) at h'
    linarith
  refine ⟨j,j1,j2,fun i hi => ?_⟩
  have hi' : (i:ℝ) ≤ 3 := by exact_mod_cast hi
  have hi0 : (0:ℝ) ≤ i := Nat.cast_nonneg i
  have hN : (0:ℝ) < ((n+2*i:ℕ):ℝ) := by push_cast; positivity
  change r/((n+2*i:ℕ):ℝ) ∈ _
  constructor
  · rw [div_le_div_iff₀ hm' hN]; push_cast
    have : (j:ℝ)*i ≤ 2*m*3 := by
      rcases le_total 0 (j:ℝ) with h | h
      · exact mul_le_mul (by linarith) hi' hi0 (by positivity)
      · exact (mul_nonpos_of_nonpos_of_nonneg h hi0).trans (by positivity)
    linarith
  · rw [div_le_div_iff₀ hN hm']; push_cast
    have : -(((j:ℝ)+1)*i) ≤ 2*m*3 := by
      rcases le_total 0 ((j:ℝ)+1) with h | h
      · have := mul_nonneg h hi0
        have : (0:ℝ) ≤ 2*m*3 := by positivity
        linarith
      · rw [← neg_mul]; exact mul_le_mul (by linarith) hi' hi0 (by positivity)
    linarith

/-! ## 4. El peso regular -/

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem pr_Tres.sube {a b C D : ℝ} {f : ℝ → E} (h : pr_Tres a b C f) (hD : C ≤ D) : pr_Tres a b D f :=
  ⟨h.1.trans hD,fun x hx => by
    obtain ⟨g₁,g₂,h1,h2,h3⟩ := h.2 x hx
    exact ⟨g₁,g₂,h1.trans hD,h2.trans hD,fun y hy =>
      (h3 y hy).trans (mul_le_mul_of_nonneg_right hD (by positivity))⟩⟩

/-- Una función de la hoja, leída en los nodos, es un peso regular con el muro central de su familia. -/
theorem pr_regular {φ : ℝ → E} {C : ℝ} (hC : 0 ≤ C)
    (h0 : ∀ s ∈ Icc (iniZ (hojaL F e):ℝ) (finZ (hojaL F e)), ‖φ s‖ ≤ C)
    (h1 : ∀ s ∈ Icc (iniZ (hojaL F e):ℝ) (finZ (hojaL F e)), ∀ t ∈ Icc (iniZ (hojaL F e):ℝ) (finZ (hojaL F e)),
      ‖φ t - φ s‖ ≤ C * |t-s|)
    (h2 : ∀ a b, pr_Trozo (hojaL F e) a b → pr_Dos a b C φ) {m : ℕ} (hm : 0 < m)
    (h3 : ∀ k : ℤ, iniZ (hojaL F e)*m ≤ k → k+1 ≤ finZ (hojaL F e)*m →
      ∃ g : ℝ → E, ContDiff ℝ 3 g ∧ ∀ s ∈ Icc ((k:ℝ)/m) (((k:ℝ)+1)/m), φ s = g s) :
    Regular (redLinea F (pr_mallas F m)) fun n (x : Unit → ℤ) => φ (((x ():ℝ)+paso F/2)/n) := by
  -- Desarrollo en cada tramo, con una constante común.
  have ex (j : ℤ) : ∃ D, 0 ≤ D ∧ (iniZ (hojaL F e)*m ≤ j → j+1 ≤ finZ (hojaL F e)*m →
      pr_Tres ((j:ℝ)/m) (((j:ℝ)+1)/m) D φ) := by
    by_cases hj : iniZ (hojaL F e)*m ≤ j ∧ j+1 ≤ finZ (hojaL F e)*m
    · obtain ⟨g,hg,he⟩ := h3 j hj.1 hj.2
      obtain ⟨D,hD,hT⟩ := pr_taylor hg ((j:ℝ)/m) (((j:ℝ)+1)/m)
      refine ⟨D,hD,fun _ _ => ⟨hD,fun x hx => ?_⟩⟩
      obtain ⟨g₁,g₂,b1,b2,b3⟩ := hT x hx
      exact ⟨g₁,g₂,b1,b2,fun y hy => by rw [he x hx,he y hy]; exact b3 y hy⟩
    · exact ⟨0,le_rfl,fun a b => absurd ⟨a,b⟩ hj⟩
  choose D hD0 hD using ex
  let T : ℝ := ∑ j ∈ Finset.Icc (-(m:ℤ)) (2*m), D j
  have hT0 : 0 ≤ T := Finset.sum_nonneg fun j _ => hD0 j
  have mz : (0:ℤ) < m := by exact_mod_cast hm
  obtain ⟨k1,k2⟩ := pr_extremos (hojaL F e)
  have hT (j : ℤ) (h1 : iniZ (hojaL F e)*m ≤ j) (h2 : j+1 ≤ finZ (hojaL F e)*m) :
      pr_Tres ((j:ℝ)/m) (((j:ℝ)+1)/m) T φ :=
    (hD j h1 h2).sube (Finset.single_le_sum (f := D) (fun i _ => hD0 i)
      (Finset.mem_Icc.mpr ⟨by nlinarith,by nlinarith⟩))
  refine ⟨3,fun B => ?_⟩
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg B
  have c1 : 0 ≤ C*(B+4) := by positivity
  have c2 : 0 ≤ C*((B+4)*(B+4)) := by positivity
  have c3 : 0 ≤ C*(16+4*B) := by positivity
  let L := C + C*(B+4) + (C*((B+4)*(B+4)) + C*(16+4*B)) + 30000*T
  have hL : 0 ≤ L := by positivity
  refine ⟨L,2*B+4+24*m,0,hL,fun n _ hn x => ?_⟩
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  have en (k : ℕ) (hk : 0 < k) {y : Unit → ℤ} (h : (redLinea F (pr_mallas F m)).dentro k y) :
      y () ∈ lineasFis k F ∧ pr_nodo F k (y ()) ∈ Icc (iniZ (hojaL F e):ℝ) (finZ (hojaL F e)) := by
    have := (dentroLinea F _ k y).mp h
    exact ⟨this,(pr_nodoDentro hk this e).1,(pr_nodoDentro hk this e).2.le⟩
  refine ⟨fun hx => ?_,fun s hs _ hx hy => ?_,fun s t hs ht _ _ hx hy hz hw hW => ?_,fun hx hW => ?_⟩
  · exact (h0 _ (en n hn hx).2).trans (by simp only [L]; linarith)
  · have a := en n hn hx
    have b := en (n+2) (by omega) hy
    refine (h1 _ a.2 _ b.2).trans ?_
    calc _ ≤ C*((B+4)/n) := mul_le_mul_of_nonneg_left (pr_saltoCota hn a.1 (hs ())) hC
      _ = C*(B+4)/n := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (by simp only [L]; linarith) hp.le
  · have a := en n hn hx
    have b := en (n+2) (by omega) hy
    have c := en (n+2) (by omega) hz
    have r : (fun v => x v + s v + t v) = fun v => x v + t v + s v := by funext v; ring
    rw [r] at hw
    have d := en (n+2+2) (by omega) hw
    obtain ⟨l,u,ht',i0,i1,i2,i3⟩ := pr_mismoTrozo (B := B) (M := 2*B+4+24*m) (by omega) hn (hs ()) (ht ())
      a.1 b.1 c.1 d.1 hW e
    refine (pr_cuatro (h2 l u ht') i0 i1 i2 i3).trans ?_
    have w1 := pr_saltoCota hn a.1 (hs ())
    have w2 := pr_saltoCota hn a.1 (ht ())
    have w3 := pr_saltoDosCota hn a.1 (hs ()) (ht ())
    calc _ ≤ C*((B+4)/n*((B+4)/n)) + C*((16+4*B)/(n:ℝ)^2) := by gcongr
      _ = (C*((B+4)*(B+4)) + C*(16+4*B))/(n:ℝ)^2 := by field_simp; ring
      _ ≤ _ := div_le_div_of_nonneg_right (by simp only [L]; linarith) (by positivity)
  · have a := en n hn (hx 0 (by omega))
    obtain ⟨j,j1,j2,hj⟩ := pr_mismoTramo (M := 2*B+4+24*m) hm (by omega) hn a.1
      (fun W h => hW W (List.mem_append_right _ h)) e
    have hr : |(x ():ℝ)+paso F/2| ≤ 2*n := by
      have := pr_nodoCota hn a.1
      rwa [pr_nodo,abs_div,abs_of_pos hp,div_le_iff₀ hp] at this
    rw [quietoCero]
    refine (pr_tercera (hT j j1 j2) hn hr hj).trans ?_
    exact div_le_div_of_nonneg_right (by simp only [L]; linarith) (by positivity)

end
end ReinasTercero
