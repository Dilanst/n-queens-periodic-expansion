import ReinasOperador.EnunciadosCadenas
import ReinasOperador.Campo
import ReinasExistencia.Inversa

namespace ReinasOperador
open ReinasGanancia ReinasExistencia Finset

theorem longitudesProducto : LeyLongitudesProducto := by
  intro s t d e hs ht z hz
  obtain ⟨x,hx,hmap⟩ := List.mem_flatMap.mp hz
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hmap
  have ha := hs x hx
  have hb := ht y hy
  simp only [juntaCampo, List.length_append]
  omega

theorem unePalabras : LeyUnePalabras := by
  intro ι _ _ h E G J x y hx hy
  unfold palabraMatriz encadena
  rw [List.length_append, List.map_append, List.prod_append, smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul, mul_assoc h, ← pow_add, ← pow_succ',
    show x.length + y.length - 1 = (x.length-1) + (y.length-1) + 1 by omega]

theorem productoCampoSuma : LeyProductoCampo := by
  intro ι _ _ h E G J s t d e hs ht
  have junta (x y : TerminoCampo) (hx : 1 ≤ x.2.length) (hy : 1 ≤ y.2.length) :
      terminoMatriz h E G J (juntaCampo x y) =
        encadena h (terminoMatriz h E G J x) (terminoMatriz h E G J y) := by
    rcases x with ⟨b,x⟩
    rcases y with ⟨c,y⟩
    cases b <;> cases c <;>
      simp [terminoMatriz, juntaCampo, unePalabras h E G J x y hx hy, encadena]
  have izq (x : TerminoCampo) (hx : 1 ≤ x.2.length) :
      sumaCampo h E G J (t.map (juntaCampo x)) =
        encadena h (terminoMatriz h E G J x) (sumaCampo h E G J t) := by
    induction t with
    | nil => simp [sumaCampo, encadena]
    | cons y t ih =>
      have hy := (ht y (by simp)).1
      have ih' := ih (fun z hz => ht z (List.mem_cons_of_mem _ hz))
      simp only [sumaCampo, List.map_cons, List.sum_cons, encadena, mul_add, smul_add] at ih' ⊢
      rw [ih', junta x y hx hy, encadena]
  induction s with
  | nil => simp [productoCampo, sumaCampo, encadena]
  | cons x s ih =>
    have hx := (hs x (by simp)).1
    have ih' := ih (fun z hz => hs z (List.mem_cons_of_mem _ hz))
    have hleft := izq x hx
    simp only [productoCampo, List.flatMap_cons, sumaCampo, List.map_append,
      List.sum_append, List.map_cons, List.sum_cons, encadena, add_mul, smul_add] at ih' hleft ⊢
    rw [ih', hleft]

theorem cambiaCampoSuma : LeyCambiaCampo := by
  intro ι _ _ h E G J s
  induction s with
  | nil => simp [sumaCampo, cambiaCampo]
  | cons x s ih =>
    rcases x with ⟨b,x⟩
    simp only [sumaCampo, cambiaCampo, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    cases b <;> simp [terminoMatriz, add_comm]

theorem cadenasSerie : LeyCadenasSerie := by
  intro p
  have hb : Longitudes bloqueCampo 2 := by
    intro t ht
    simp only [bloqueCampo, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl <;> decide
  induction p with
  | zero =>
    constructor
    · intro x hx
      simp [listaSerie] at hx
    · intros
      simp [listaSerie, sumaCampo, serie]
  | succ p ih =>
    rw [listaSerie]
    constructor
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · have := hb x h
        omega
      · have := longitudesProducto hb ih.1 x h
        omega
    · intro ι _ _ h E G J
      have he : sumaCampo h E G J bloqueCampo = -(compone h G J) := by
        simp [sumaCampo, bloqueCampo, terminoMatriz, palabraMatriz, letraMatriz, compone, encadena]
        abel
      have ha : ∀ a b : ListaCampo, sumaCampo h E G J (a ++ b) =
          sumaCampo h E G J a + sumaCampo h E G J b := by
        intros
        simp only [sumaCampo, List.map_append, List.sum_append]
      rw [ha, productoCampoSuma h E G J hb ih.1, he, ih.2, serie]

/-- La lista depende sólo de p. La igualdad es matricial y por tanto
también cubre dos etiquetas externas iguales. -/
theorem cadenasCampo : LeyCadenasCampo := by
  intro p
  have hs := (cadenasSerie p).1
  have hj : Longitudes [(true,[.j])] 1 := by
    intro t ht
    rw [List.mem_singleton] at ht
    subst t
    decide
  unfold listaCampo
  constructor
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp
      · obtain ⟨y,hy,rfl⟩ := List.mem_map.mp h
        have := hs y hy
        exact ⟨this.1, this.2.trans (Nat.le_succ _)⟩
    · have := longitudesProducto hj hs x h
      omega
  · intro ι _ _ h E G J
    have ha : ∀ a b : ListaCampo, sumaCampo h E G J (a ++ b) =
        sumaCampo h E G J a + sumaCampo h E G J b := by
      intros
      simp only [sumaCampo, List.map_append, List.sum_append]
    rw [ha, ha, productoCampoSuma h E G J hj hs, cambiaCampoSuma, (cadenasSerie p).2]
    simp [sumaCampo, terminoMatriz, palabraMatriz, letraMatriz, campo,
      regular, compone, encadena]
    abel

theorem cotaPalabra : LeyCotaPalabra := by
  intro ι _ _ h B E G J hh hn hB hE hG hJ w hw
  have hu (a : LetraCampo) : Entradas (palabraMatriz h E G J [a]) B := by
    cases a <;> simp [palabraMatriz, letraMatriz] <;> assumption
  induction w with
  | nil => simp at hw
  | cons a w ih =>
    cases w with
    | nil => simpa using hu a
    | cons b v =>
      have hi := ih (by simp)
      have hf (i : ι) : (∑ j, |palabraMatriz h E G J [a] i j|) ≤
          (Fintype.card ι:ℝ) * B := by
        simpa using sum_le_sum (s := univ) (fun j _ => hu a i j)
      intro i j
      rw [show a :: b :: v = [a] ++ (b :: v) from rfl,
          unePalabras h E G J [a] (b :: v) (by simp) (by simp),
          encadena, Matrix.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hh]
      refine (mul_le_mul_of_nonneg_left (productoFila hf hi i j) hh).trans ?_
      simp only [List.cons_append, List.nil_append, List.length_cons, Nat.add_sub_cancel, pow_succ]
      calc
        _ = (Fintype.card ι:ℝ)*h * (B * (B * (6*B)^v.length)) := by ring
        _ ≤ 6 * (B * (B * (6*B)^v.length)) := mul_le_mul_of_nonneg_right hn (by positivity)
        _ = _ := by ring

end ReinasOperador
