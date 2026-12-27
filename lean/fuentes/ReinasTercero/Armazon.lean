import ReinasTercero.ArmazonInduccion

/-! # La ley de los armazones

Cada enlace es el cruce directo más un resto. Al desarrollar el producto queda un sumando por cada conjunto S de
enlaces cambiados por su cruce directo. En cada uno, las casillas de S pasan a la red y al peso, los demás
enlaces quedan pendientes y se aplica `ar_pares`. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-! ## 1. La casilla de un cruce directo -/

section Casilla
variable {V : Type} [Fintype V]

/-- Las formas de dos rayas. -/
def ar_rayas (p : Raya V × Raya V) (b : Bool) : V → ℤ := if b then p.2.c else p.1.c

/-- La red de la casilla donde se cortan dos rayas. -/
def ar_cel (L : List (Cara Bool)) (p : Raya V × Raya V) : Red V :=
  match cruza p.1.fam p.2.fam with
  | some c => co_redCruce c.1 c.2 (ar_rayas p) L
  | none => ⟨[],[],[],[]⟩

theorem ar_celEs (L : List (Cara Bool)) {p : Raya V × Raya V} (hp : p.1.fam ≠ p.2.fam) :
    ∃ (m : ℕ) (s : Cambio Bool Bool), cruza p.1.fam p.2.fam = some (m,s) ∧
      ar_cel L p = co_redCruce m s (ar_rayas p) L ∧ carasCruce p = (ar_cel L p).caras := by
  obtain ⟨⟨m,s⟩,h⟩ := Option.ne_none_iff_exists'.mp fun e => hp (cruzaNada.mp e)
  have e : ar_cel L p = co_redCruce m s (ar_rayas p) L := by unfold ar_cel; rw [h]
  refine ⟨m,s,h,e,?_⟩
  rw [e]
  unfold carasCruce
  rw [h]
  rfl

theorem ar_celRegular {L : List (Cara Bool)} (hT : Regular (redCasilla L) (tablaZ tablaRaiz))
    {p : Raya V × Raya V} (hp : p.1.fam ≠ p.2.fam) : Regular (ar_cel L p) fun n x => directoN n x p := by
  obtain ⟨m,s,h,e,_⟩ := ar_celEs L hp
  rw [e]
  exact co_cruceRegular (T := tablaRaiz) h hT (ar_rayas p)

/-- Fuera de la región de la casilla el cruce directo es cero. -/
theorem ar_celFuera (L : List (Cara Bool)) {p : Raya V × Raya V} (hp : p.1.fam ≠ p.2.fam) {n : ℕ} (hn : 0 < n)
    {x : V → ℤ} (hx : ¬ (ar_cel L p).dentro n x) : directoN n x p = 0 := by
  obtain ⟨m,s,h,e,_⟩ := ar_celEs L hp
  rw [e] at hx
  exact co_cruceFuera (T := tablaRaiz) h hn (ar_rayas p) L x hx

/-- Conserva la paridad de la casilla lo que cumple `crucePar`. -/
theorem ar_celLicito (L : List (Cara Bool)) {p : Raya V × Raya V} (hp : p.1.fam ≠ p.2.fam) {z : V → ℤ}
    (h : crucePar p z) : (ar_cel L p).licito z := by
  obtain ⟨m,s,k,e,_⟩ := ar_celEs L hp
  rw [e,ar_celdaLicito k]
  exact h hp

theorem ar_cruceDePar {p : Raya V × Raya V} {z : V → ℤ} (h : p.1.par z ∧ p.2.par z) : crucePar p z :=
  fun _ o o' => dvd_add (h.1 o) (h.2 o')

end Casilla

/-! ## 2. Los sumandos -/

namespace Armazon
variable (A : Armazon)

/-- El sumando de S: cruce directo en los enlaces de S y resto en los demás. -/
def ar_trozo (S : Finset A.I) (n : ℕ) : ℝ := A.red.suma A.radio (fun n x => A.peso n x *
  ((∏ i ∈ S, directoN n x (A.enlace i)) * ∏ i ∈ univ \ S, ar_resto n x (A.enlace i))) n

theorem ar_totalTrozos (n : ℕ) : A.total n = ∑ S ∈ (univ : Finset A.I).powerset, A.ar_trozo S n := by
  unfold total ar_trozo
  rw [← co_sumaFin]
  refine co_sumaIgual fun x _ => ?_
  rw [← mul_sum,← prod_add]
  congr 1
  exact prod_congr rfl fun i _ => by unfold ar_resto; ring

theorem ar_trozoTodo (n : ℕ) : A.ar_trozo univ n = A.directo n := by
  unfold directo ar_trozo
  refine co_sumaIgual fun x _ => ?_
  rw [sdiff_self]
  simp

/-- La red con las casillas de S. -/
def ar_redS (L : List (Cara Bool)) (S : Finset A.I) : Red A.V :=
  ar_une A.red (S.toList.map fun i => ar_cel L (A.enlace i))

variable {A} {L : List (Cara Bool)} {S : Finset A.I}

theorem ar_enS {Q : Red A.V} : Q ∈ S.toList.map (fun i => ar_cel L (A.enlace i)) ↔
    ∃ i ∈ S, ar_cel L (A.enlace i) = Q := by
  rw [List.mem_map]
  simp only [mem_toList]

theorem ar_redSDentro (n : ℕ) (x : A.V → ℤ) : (A.ar_redS L S).dentro n x ↔
    A.red.dentro n x ∧ ∀ i ∈ S, (ar_cel L (A.enlace i)).dentro n x := by
  rw [ar_redS,ar_uneDentro]
  refine and_congr Iff.rfl ⟨fun h i hi => h _ (ar_enS.mpr ⟨i,hi,rfl⟩),fun h Q hQ => ?_⟩
  obtain ⟨i,hi,rfl⟩ := ar_enS.mp hQ
  exact h i hi

theorem ar_redSLicito (z : A.V → ℤ) : (A.ar_redS L S).licito z ↔
    A.red.licito z ∧ ∀ i ∈ S, (ar_cel L (A.enlace i)).licito z := by
  rw [ar_redS,ar_uneLicito]
  refine and_congr Iff.rfl ⟨fun h i hi => h _ (ar_enS.mpr ⟨i,hi,rfl⟩),fun h Q hQ => ?_⟩
  obtain ⟨i,hi,rfl⟩ := ar_enS.mp hQ
  exact h i hi

/-- Las condiciones de `ar_pares` en el sumando de S. -/
theorem ar_inicio (hA : A.Bien) (hL : ∀ U ∈ L, U.c ≠ 0) (hT : Regular (redCasilla L) (tablaZ tablaRaiz))
    (hS : A.Mueve S) (hf : ∀ i ∈ S, (A.enlace i).1.fam ≠ (A.enlace i).2.fam) :
    ar_Inv (A.ar_redS L S) A.radio (fun n x => A.peso n x * ∏ i ∈ S, directoN n x (A.enlace i))
      ((univ \ S).toList.map A.enlace) A.bloque := by
  have pend {q : Raya A.V × Raya A.V} (hq : q ∈ (univ \ S).toList.map A.enlace) : ∃ i ∉ S, A.enlace i = q := by
    obtain ⟨i,hi,e⟩ := List.mem_map.mp hq
    exact ⟨i,(mem_sdiff.mp (mem_toList.mp hi)).2,e⟩
  -- los pasos en bloque
  have bloque {a b : ℤ} (ha : a ∈ ({0,2} : Set ℤ)) (hb : b ∈ ({0,2} : Set ℤ)) :
      (A.ar_redS L S).licito (A.bloque a b) := (ar_redSLicito _).mpr ⟨hA.licito a ha b hb,fun i hi => by
    refine ar_celLicito L (hf i hi) fun _ _ _ => ?_
    rw [(hA.rayas i a b).1,(hA.rayas i a b).2]
    exact dvd_add (ar_sigueDos _ ha hb) (ar_sigueDos _ ha hb)⟩
  have una {C : Cara A.V} (h : ∃ a ∈ ({0,2} : Set ℤ), ∃ b ∈ ({0,2} : Set ℤ), C.sube (A.bloque a b) = 0) :
      ∃ s, (A.ar_redS L S).licito s ∧ (∀ p ∈ (univ \ S).toList.map A.enlace, (2:ℤ) ∣ co_val p.1.c s ∧
        (2:ℤ) ∣ co_val p.2.c s) ∧ C.sube s = 0 := by
    obtain ⟨a,ha,b,hb,h⟩ := h
    refine ⟨A.bloque a b,bloque ha hb,fun p hp => ?_,h⟩
    obtain ⟨i,_,rfl⟩ := pend hp
    rw [(hA.rayas i a b).1,(hA.rayas i a b).2]
    exact ⟨ar_sigueDos _ ha hb,ar_sigueDos _ ha hb⟩
  have caras {C : Cara A.V} : C ∈ (A.ar_redS L S).caras ↔ C ∈ A.red.caras ∨ ∃ i ∈ S,
      C ∈ (ar_cel L (A.enlace i)).caras := by
    simp only [ar_redS,ar_une,List.mem_append,List.mem_flatMap,ar_enS,exists_exists_and_eq_and]
  have muros {C : Cara A.V} : C ∈ (A.ar_redS L S).muros ↔ C ∈ A.red.muros ∨ ∃ i ∈ S,
      C ∈ (ar_cel L (A.enlace i)).muros := by
    simp only [ar_redS,ar_une,List.mem_append,List.mem_flatMap,ar_enS,exists_exists_and_eq_and]
  have mallas {C : Cara A.V} : C ∈ (A.ar_redS L S).mallas ↔ C ∈ A.red.mallas ∨ ∃ i ∈ S,
      C ∈ (ar_cel L (A.enlace i)).mallas := by
    simp only [ar_redS,ar_une,List.mem_append,List.mem_flatMap,ar_enS,exists_exists_and_eq_and]
  refine ⟨fun n x hn hx => hA.caja n x hn ((ar_redSDentro n x).mp hx).1,?_,fun U hU => ?_,
    fun n x hn hx p hp => ?_,fun p hp a b => ?_,fun a ha b hb => bloque ha hb,fun C hC => ?_,
    fun C hC C' hC' l => ?_,fun p hp => ?_⟩
  · refine (hA.regular.co_sube (List.subset_append_left _ _) (List.subset_append_left _ _)
      (List.subset_append_left _ _) (List.subset_append_left _ _)).co_mul (co_regularProd S fun i hi => ?_)
    obtain ⟨h1,h2,h3,h4⟩ := ar_uneTiene A.red (ar_enS (L := L) (S := S) |>.mpr ⟨i,hi,rfl⟩)
    exact (ar_celRegular hT (hf i hi)).co_sube h1 h2 h3 h4
  · have celda (h : ∃ i ∈ S, U ∈ (ar_cel L (A.enlace i)).muros ++ (ar_cel L (A.enlace i)).mallas) :
        U.c ≠ 0 := by
      obtain ⟨i,hi,h⟩ := h
      obtain ⟨m,s,k,e,_⟩ := ar_celEs L (hf i hi)
      rw [e] at h
      obtain ⟨a,b,k⟩ := ar_celdaMueve k hL h
      have := k (A.bloque a b) (hA.rayas i a b).1 (hA.rayas i a b).2
      intro z
      rw [z] at this
      exact this (by simp [co_val])
    rcases List.mem_append.mp hU with hU | hU
    · rcases muros.mp hU with h | ⟨i,hi,h⟩
      · exact hA.noNulos U (List.mem_append_left _ h)
      · exact celda ⟨i,hi,List.mem_append_left _ h⟩
    · rcases mallas.mp hU with h | ⟨i,hi,h⟩
      · exact hA.noNulos U (List.mem_append_right _ h)
      · exact celda ⟨i,hi,List.mem_append_right _ h⟩
  · obtain ⟨i,_,rfl⟩ := pend hp
    exact hA.rango n x hn ((ar_redSDentro n x).mp hx).1 i
  · obtain ⟨i,_,rfl⟩ := pend hp
    exact hA.rayas i a b
  · rcases List.mem_append.mp hC with hC | hC
    · rcases caras.mp hC with h | ⟨i,hi,h⟩
      · exact una (hA.caras C h)
      · obtain ⟨m,s,k,e,_⟩ := ar_celEs L (hf i hi)
        rw [e] at h
        obtain ⟨a,ha,b,hb,k⟩ := ar_caraQuieta k h
        exact una ⟨a,ha,b,hb,k _ (hA.rayas i a b).1 (hA.rayas i a b).2⟩
    · rcases muros.mp hC with h | ⟨i,hi,h⟩
      · exact una (hA.muros C h)
      · obtain ⟨m,s,k,e,_⟩ := ar_celEs L (hf i hi)
        rw [e] at h
        obtain ⟨a,ha,b,hb,k⟩ := ar_muroQuieto k h
        exact una ⟨a,ha,b,hb,k _ (hA.rayas i a b).1 (hA.rayas i a b).2⟩
  · have vista {C : Cara A.V} (h : C ∈ (A.ar_redS L S).caras) : A.aLaVista S C :=
      (caras.mp h).imp id fun ⟨i,hi,h⟩ => ⟨i,hi,by
        obtain ⟨_,_,_,_,e⟩ := ar_celEs L (hf i hi)
        rw [e]; exact h⟩
    obtain ⟨s,h1,h2,h3,h4,h5⟩ := hS C C' (vista hC) (vista hC') l
    refine ⟨s,(ar_redSLicito s).mpr ⟨h1,fun i hi => ar_celLicito L (hf i hi) (h2 i hi)⟩,fun p hp => ?_,h4,h5⟩
    obtain ⟨i,hi,rfl⟩ := pend hp
    exact h3 i hi
  · obtain ⟨i,_,rfl⟩ := pend hp
    refine (hA.extremos i).imp id fun h u v => ?_
    obtain ⟨s,h1,h2,h3,h4⟩ := h u v
    refine ⟨s,(ar_redSLicito s).mpr ⟨h1,fun j hj => ar_celLicito L (hf j hj) (ar_cruceDePar (h2 j))⟩,
      fun q hq => ?_,h3,h4⟩
    obtain ⟨j,_,rfl⟩ := pend hq
    exact h2 j

/-- Cada sumando móvil sólo ve la paridad. -/
theorem ar_trozoPares (hP : LeyParalelos) (hM : LeyMasasRegular) (hH : LeyHilosFuerte) (hA : A.Bien)
    (hS : A.Mueve S) : Pares 3 (A.ar_trozo S) := by
  by_cases hf : ∀ i ∈ S, (A.enlace i).1.fam ≠ (A.enlace i).2.fam
  · have hM' := hM
    obtain ⟨L,hL,hT⟩ := hM
    refine (ar_pares hP hM' hH _ rfl (ar_inicio hA hL hT hS hf)).desde (N := 1) fun n hn => ?_
    unfold ar_trozo Red.suma
    congr 1
    refine sum_congr rfl fun x _ => ?_
    have e : ar_prod n x ((univ \ S).toList.map A.enlace) = ∏ i ∈ univ \ S, ar_resto n x (A.enlace i) := by
      rw [ar_prod,List.map_map]
      exact prod_map_toList _ _
    beta_reduce
    rw [e,mul_assoc]
    by_cases h : (A.ar_redS L S).dentro n x
    · rw [if_pos h,if_pos ((ar_redSDentro n x).mp h).1]
    · rw [if_neg h]
      split_ifs with h'
      · have : ∃ i ∈ S, ¬ (ar_cel L (A.enlace i)).dentro n x := by
          by_contra a
          push_neg at a
          exact h ((ar_redSDentro n x).mpr ⟨h',a⟩)
        obtain ⟨i,hi,k⟩ := this
        rw [prod_eq_zero hi (ar_celFuera L (hf i hi) hn k),zero_mul,mul_zero]
      · rfl
  · push_neg at hf
    obtain ⟨i,hi,e⟩ := hf
    refine (paresCte 3 0).desde (N := 0) fun n _ => ?_
    have z (x : A.V → ℤ) : ∏ i ∈ S, directoN n x (A.enlace i) = 0 := by
      refine prod_eq_zero hi ?_
      unfold directoN Raya.en
      rw [e]
      exact co_cruceMisma _ _ _
    unfold ar_trozo Red.suma
    simp only [z,zero_mul,mul_zero,ite_self,sum_const_zero]

end Armazon

/-! ## 3. La ley -/

/-- Los armazones móviles sólo ven la paridad, y los casi móviles, quitando los cruces directos. -/
theorem reduccionArmazon : ReduccionArmazon := by
  intro hP hM hH
  refine ⟨fun A hA hS => ?_,fun A hA hS => ?_⟩
  · refine (paresSuma (univ : Finset A.I).powerset (f := fun S n => A.ar_trozo S n) fun S _ =>
      Armazon.ar_trozoPares hP hM hH hA (hS S)).desde (N := 0) fun n _ => A.ar_totalTrozos n
  · refine (paresSuma ((univ : Finset A.I).powerset.erase univ) (f := fun S n => A.ar_trozo S n) fun S h =>
      Armazon.ar_trozoPares hP hM hH hA (hS S (ne_of_mem_erase h))).desde (N := 0) fun n _ => ?_
    rw [A.ar_totalTrozos n,← A.ar_trozoTodo n]
    have := sum_erase_add (univ : Finset A.I).powerset (fun S => A.ar_trozo S n) (mem_powerset_self _)
    linarith

end
end ReinasTercero
#print axioms ReinasTercero.reduccionArmazon
