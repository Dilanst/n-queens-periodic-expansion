import ReinasTercero.EnsamblaTercero
import ReinasTercero.Regular

/-! # Casos extremos y testigos de las definiciones de `TerceroMeta` -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla ReinasExistencia ReinasAnaliticas
noncomputable section
open scoped Classical

/-! ## 1. `Pares`: la paridad entra y χ₃ no -/

theorem parImpar : Pares 3 fun n => (-1:ℝ)^n/(n:ℝ)^2 := by
  have h : ErrorO 3 (dif2 fun n : ℕ => (1:ℝ)/(n:ℝ)^2) := by
    refine ⟨4,1,by norm_num,fun n _ hn => ?_⟩
    have hx : (0:ℝ) < n := by exact_mod_cast hn
    have e : dif2 (fun n : ℕ => (1:ℝ)/(n:ℝ)^2) n = -(4*(n:ℝ)+4)/((n:ℝ)^2*((n:ℝ)+2)^2) := by
      simp only [dif2]; push_cast; field_simp; ring
    rw [e,abs_div,abs_neg,abs_of_pos (by positivity : 0 < 4*(n:ℝ)+4),
      abs_of_pos (by positivity : 0 < (n:ℝ)^2*((n:ℝ)+2)^2),div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_pos hx 2,pow_pos hx 3,pow_pos hx 4]
  refine ⟨1,?_⟩
  have e := iterPor (a := fun n => (-1:ℝ)^n) (fun n => by show (-1:ℝ)^(n+2) = _; rw [pow_add]; norm_num) 1
    fun n : ℕ => 1/(n:ℝ)^2
  simp only [mul_one_div] at e
  rw [e]
  exact errorPor (B := 1) (fun n => by rw [abs_pow,abs_neg,abs_one,one_pow]) h

/-- χ₃/n² no es `Pares 3`: la ley de las doce parejas no es vacía, y tampoco lo es la clase. -/
theorem chiNo : ¬ Pares 3 fun n => chi n/(n:ℝ)^2 := by
  intro h
  have c0 : ReinasExistencia.Corte (fun _ => (0:ℝ)) (fun _ _ => 0) 2 :=
    ⟨fun _ _ => ⟨1,one_pos,fun _ => rfl⟩,0,0,le_rfl,fun n _ _ => by simp [sumaMalla]⟩
  have c := corteResta c0 (-1)
  have h' : Pares 3 fun n => (0:ℝ) - -1 * chi n/(n:ℝ)^2 := by
    convert h using 2; ring
  have := paresDos h' c le_rfl 0
  norm_num [chi] at this

/-! ## 2. Las regiones son las que dicen -/

theorem dentroCasilla (mallas : List (Cara Bool)) (n : ℕ) (x : Bool → ℤ) :
    (redCasilla mallas).dentro n x ↔ (0 ≤ x false ∧ x false < n) ∧ 0 ≤ x true ∧ x true < n := by
  simp only [Red.dentro,redCasilla,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true,
    Cara.en,afin,Fintype.sum_bool,Pi.neg_apply]
  norm_num
  omega

theorem dentroLinea (F : Fam) (mallas : List (Cara Unit)) (n : ℕ) (x : Unit → ℤ) :
    (redLinea F mallas).dentro n x ↔ x () ∈ lineasFis n F := by
  cases F <;>
  · simp only [Red.dentro,redLinea,rangoCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
      and_true,Cara.en,afin,univ_unique,sum_singleton,lineasFis,mem_Ico,mem_Ioo]
    have u : (default : Unit) = () := rfl
    simp only [u,Pi.single_eq_same]
    generalize x () = y
    omega

/-- Los muros de una casilla son las seis líneas oblicuas especiales. -/
theorem muroCentral (mallas : List (Cara Bool)) : ∃ W ∈ (redCasilla mallas).muros, ∀ n x,
    W.en n x = x false + x true - (n-1) := by
  refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
    fun n x => ?_⟩
  simp [Cara.en,afin]; ring

/-! ## 3. Pesos regulares: una constante, la posición y uno que no lo es -/

/-- La posición x/n en 0 ≤ x < n es regular, sin muros ni mallas. -/
theorem posicionRegular : Regular (redLinea .R []) fun n (x : Unit → ℤ) => (x () : ℝ)/n := by
  refine ⟨3,fun B => ⟨48+16*B+16*B,0,1,by positivity,fun n _ hn x => ?_⟩⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hn
  have hu : (1:ℝ) ≤ n := by exact_mod_cast hn
  have d {m : ℕ} {y : Unit → ℤ} (h : (redLinea .R []).dentro m y) :
      0 ≤ (y () : ℝ) ∧ (y () : ℝ) ≤ m := by
    have := (dentroLinea .R [] _ y).mp h
    simp only [lineasFis,mem_Ico] at this
    exact ⟨by exact_mod_cast this.1,by exact_mod_cast this.2.le⟩
  have hB : (0:ℝ) ≤ B := Nat.cast_nonneg _
  refine ⟨fun h => ?_,fun s hs _ h _ => ?_,fun s t hs ht _ _ h _ _ _ _ => ?_,fun h _ => ?_⟩
  · obtain ⟨h1,h2⟩ := d h
    rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),div_le_iff₀ hx]
    nlinarith
  · obtain ⟨h1,h2⟩ := d h
    have hs' : |(s () : ℝ)| ≤ B := by exact_mod_cast hs ()
    obtain ⟨s1,s2⟩ := abs_le.mp hs'
    simp only [avance]
    push_cast
    rw [Real.norm_eq_abs,show ((x () : ℝ)+s ())/(n+2) - x ()/n = (s () * n - 2 * x ())/(n*(n+2)) by
      field_simp; ring,abs_div,abs_of_pos (by positivity : (0:ℝ) < n*(n+2)),div_le_div_iff₀ (by positivity) hx]
    have : |(s () : ℝ) * n - 2 * x ()| ≤ (B+2)*n := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    calc _ ≤ ((B:ℝ)+2)*n*n := mul_le_mul_of_nonneg_right this hx.le
      _ ≤ _ := by nlinarith [mul_pos hx hx,mul_nonneg hB hx.le,mul_nonneg hB (mul_pos hx hx).le]
  · obtain ⟨h1,h2⟩ := d h
    have hs' : |(s () : ℝ)| ≤ B := by exact_mod_cast hs ()
    have ht' : |(t () : ℝ)| ≤ B := by exact_mod_cast ht ()
    obtain ⟨s1,s2⟩ := abs_le.mp hs'
    obtain ⟨t1,t2⟩ := abs_le.mp ht'
    simp only [avance]
    push_cast
    rw [Real.norm_eq_abs,show ((x () : ℝ)+t ()+s ())/(n+2+2) - (x ()+t ())/(n+2) -
        ((x () + s ())/(n+2) - x ()/n) = (8*x () - 2*n*(s ()+t ()))/(n*(n+2)*(n+4)) by field_simp; ring,abs_div,
      abs_of_pos (by positivity : (0:ℝ) < n*(n+2)*(n+4)),div_le_div_iff₀ (by positivity) (by positivity)]
    have : |8*(x () : ℝ) - 2*n*(s ()+t ())| ≤ (8+4*B)*n := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
    have p3 : (n:ℝ)*(n:ℝ)^2 ≤ n*(n+2)*(n+4) := by nlinarith [mul_pos hx hx]
    calc _ ≤ (8+4*B)*n*(n:ℝ)^2 := mul_le_mul_of_nonneg_right this (by positivity)
      _ = (8+4*B)*(n*(n:ℝ)^2) := by ring
      _ ≤ (48+16*B+16*B)*(n*(n+2)*(n+4)) := mul_le_mul (by linarith) p3 (by positivity) (by positivity)
  · obtain ⟨h1,h2⟩ := d (h 0 (by omega))
    rw [Nat.mul_zero,Nat.add_zero] at h2
    have e : (avance fun _ => 0)^[3] (fun n (x : Unit → ℤ) => (x () : ℝ)/n) n x =
        -(48*x ())/((n:ℝ)*(n+2)*(n+4)*(n+6)) := by
      simp only [Function.iterate_succ_apply,Function.iterate_zero_apply,avance,Int.cast_add,Int.cast_zero,
        add_zero]
      push_cast; field_simp; ring
    rw [e,Real.norm_eq_abs,abs_div,abs_neg,abs_of_nonneg (by positivity : (0:ℝ) ≤ 48*x ()),
      abs_of_pos (by positivity : (0:ℝ) < (n:ℝ)*(n+2)*(n+4)*(n+6)),div_le_div_iff₀ (by positivity) (
        by positivity)]
    have p3 : (n:ℝ)*(n:ℝ)^3 ≤ (n:ℝ)*(n+2)*(n+4)*(n+6) := by
      nlinarith [mul_pos hx hx,mul_pos (mul_pos hx hx) hx]
    calc 48*(x () : ℝ)*(n:ℝ)^3 ≤ 48*(n*(n:ℝ)^3) := by nlinarith [pow_pos hx 3]
      _ ≤ (48+16*B+16*B)*((n:ℝ)*(n+2)*(n+4)*(n+6)) := mul_le_mul (by linarith) p3 (by positivity) (
        by positivity)

/-- La paridad de la etiqueta no es un peso regular si no se fija: un paso impar cuesta 2. -/
theorem paridadNoRegular : ¬ Regular (redLinea .R []) fun _ (x : Unit → ℤ) =>
  if (2:ℤ) ∣ x () then (1:ℝ) else -1 := by
  rintro ⟨k,h⟩
  obtain ⟨C,M,N,hC,h⟩ := h 1
  obtain ⟨m,hm⟩ := exists_nat_gt (max C N)
  have m1 : N ≤ m := by exact_mod_cast ((le_max_right _ _).trans hm.le)
  have m2 : C < m := (le_max_left _ _).trans_lt hm
  have m3 : 0 < m := by
    have : (0:ℝ) < m := hC.trans_lt m2
    exact_mod_cast this
  have := (h m m1 m3 fun _ => 0).2.1 (fun _ => 1) (fun _ => by simp) (by intro π hπ; cases hπ)
    ((dentroLinea .R [] _ _).mpr (by simp [lineasFis,m3])) ((dentroLinea .R [] _ _).mpr (by
      norm_num [lineasFis]; omega))
  norm_num [avance] at this
  have h0 : (0:ℝ) < m := by exact_mod_cast m3
  rw [le_div_iff₀ h0] at this
  linarith

/-! ## 4. La ley central: un caso con hipótesis ciertas y la esquina de contenido tres -/

/-- Con una etiqueta, 0 ≤ x < n y peso x/n se cumplen todas las hipótesis de `LeyParalelos`. -/
theorem paralelosUna (h : LeyParalelos) :
    Pares 3 ((redLinea .R []).suma 1 fun n (x : Unit → ℤ) => (x () : ℝ)/n) := by
  refine h _ 1 _ (fun n x hn hx v => ?_) (by intro W hW; cases hW) posicionRegular (fun F hF => ?_)
    (by intro W hW; cases hW) (fun F _ G _ hl => ?_)
  · have := (dentroLinea .R [] _ x).mp hx
    simp only [lineasFis,mem_Ico] at this
    cases v
    rw [abs_of_nonneg this.1]; push_cast; linarith [this.2]
  · simp only [redLinea,rangoCaras,List.mem_cons,List.not_mem_nil,or_false] at hF
    rcases hF with rfl | rfl
    · exact ⟨fun _ => 0,(by intro π hπ; cases hπ),by simp [Cara.sube]⟩
    · exact ⟨fun _ => 2,(by intro π hπ; cases hπ),by simp [Cara.sube]⟩
  · obtain ⟨v,w,hl⟩ := hl
    exact absurd (by cases v; cases w; ring) hl

/-- Las dos caras de una esquina de contenido g: la fila a ≥ 0 y la fila a + g s ≤ n − 1. -/
def esquina (g : ℤ) : Cara Bool × Cara Bool :=
  (⟨fun b => if b then 0 else 1,0,0⟩,⟨fun b => if b then -g else -1,1,-1⟩)

/-- Hay desplazamiento paralelo a las dos si y sólo si el contenido divide a dos. -/
theorem esquinaIff (g : ℤ) : (∃ s, (esquina g).1.sube s = 0 ∧ (esquina g).2.sube s = 0) ↔ g ∣ 2 := by
  simp only [esquina,Cara.sube,Fintype.sum_bool]
  norm_num
  constructor
  · rintro ⟨s,h1,h2⟩
    exact ⟨s true,by linarith [h1 ▸ h2]⟩
  · rintro ⟨t,ht⟩
    exact ⟨fun b => if b then t else 0,by simp,by simp; linarith⟩

theorem esquinaTres : ¬ ∃ s, (esquina 3).1.sube s = 0 ∧ (esquina 3).2.sube s = 0 := by
  rw [esquinaIff]; norm_num

/-! ## 5. Hilos -/

/-- El hilo sin interior con peso constante: es bien formado y suelto. Sirve para el proyector axial. -/
def hiloCte (F G : Fam) (e : ℝ) : Hilo F G where
  Y := Empty
  red := ⟨[],[],[],[]⟩
  radio := 2
  peso := fun _ _ => e
  fila := fun y => y.elim
  columna := fun y => y.elim

theorem rangoCaja {V : Type} [Fintype V] (F : Fam) (v : V) {n : ℕ} (hn : 0 < n) {x : V → ℤ}
    (h : ∀ C ∈ rangoCaras F v, 0 ≤ C.en n x) : |x v| ≤ ((2:ℕ):ℤ)*n := by
  have e (a b : ℤ) (k : ℤ) : (⟨Pi.single v k,a,b⟩ : Cara V).en n x = k * x v + a*n + b := by
    simp [Cara.en,afin,Pi.single_apply]
  rw [abs_le]
  cases F <;> simp only [rangoCaras,List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,
    and_true,e] at h
    <;> push_cast <;> constructor <;> omega

theorem hiloCteBien (F G : Fam) (e : ℝ) : (hiloCte F G e).Bien ∧ (hiloCte F G e).Suelto := by
  refine ⟨⟨fun n x hn h v => ?_,(by intro W hW; cases hW),regularCte _ _⟩,(by intro s _ _ _ π hπ; cases hπ),
    (by intro C hC; cases hC),(by intro C hC; cases hC),(by intro W hW; cases hW)⟩
  obtain ⟨h,_⟩ := h
  simp only [Hilo.redT,hiloCte,List.nil_append,List.forall_mem_append] at h
  rcases v with (_ | _) | y
  · exact rangoCaja F _ hn h.1
  · exact rangoCaja G _ hn h.2
  · exact y.elim

theorem hiloCteValor (F G : Fam) (e : ℝ) (n : ℕ) (l m : ℤ) : (hiloCte F G e).valor n l m = e := by
  have h : (hiloCte F G e).red.dentro n = fun _ => True := by
    funext x
    exact propext ⟨fun _ => trivial,fun _ => ⟨(by intro C hC; cases hC),(by intro π hπ; cases hπ)⟩⟩
  unfold Hilo.valor
  simp only [h,if_true]
  change (1/(n:ℝ))^Fintype.card Empty * ∑ y ∈ cajaT Empty 2 n, e = e
  simp [cajaT]

/-- El cruce directo de una fila con una diagonal, como hilo sin interior, no es suelto: por eso va aparte. -/
def hiloDirecto : Hilo .R .D where
  Y := Empty
  red := ⟨[⟨Sum.elim (fun b => if b then -1 else 1) Empty.elim,0,0⟩],[],[],[]⟩
  radio := 2
  peso := fun _ _ => 1
  fila := fun y => y.elim
  columna := fun y => y.elim

theorem directoNoSuelto : ¬ hiloDirecto.Suelto := by
  rintro ⟨_,h,_⟩
  obtain ⟨s,⟨_,h1,h2⟩,h3⟩ := h _ List.mem_cons_self 0 1
  have h4 : ∑ x : Empty, Empty.elim x * s (Sum.inr x) = (0:ℤ) := rfl
  simp only [Cara.sube,Fintype.sum_sum_type,Fintype.sum_bool,Sum.elim_inl,Sum.elim_inr,h1,h2] at h3
  change _ + ∑ x : Empty, Empty.elim x * s (Sum.inr x) + _ = _ at h3
  rw [h4] at h3
  norm_num at h3

/-! ## 6. Formas -/

/-- Las doce parejas cumplen la ley de la forma, con dos raíces en su línea común. -/
theorem formaDoce (i : Fin 12) : ∃ (φ : Forma) (ρ : Fin (doce i).q → ℕ), (∃ F, φ = .linea F) ∧
    (∀ i, ρ i < φ.raices) ∧ (∀ k < φ.raices, ∃ i, ρ i = k) ∧
    ∀ pos, Cumple (doce i) pos ↔ ∃ x, ∀ j, pos j = φ.casilla (ρ j) x := by
  obtain ⟨F,X,Y,X',Y',hb,e⟩ : ∃ F X Y X' Y', Bueno F X Y X' Y' ∧ doce i = cruzado F X Y X' Y' :=
    ⟨_,_,_,_,_,buenosDoce i,rfl⟩
  rw [e]
  refine ⟨.linea F,fun j => j.val,⟨F,rfl⟩,fun j => j.isLt,fun k hk => ⟨⟨k,hk⟩,rfl⟩,fun pos => ?_⟩
  let a : Fin (cruzado F X Y X' Y').q := (0 : Fin 2)
  let b : Fin (cruzado F X Y X' Y').q := (1 : Fin 2)
  constructor
  · intro h
    have h1 := h F a b ((unidoCruzado hb).mpr ⟨rfl,Or.inl ⟨rfl,rfl⟩⟩)
    refine ⟨![(pos a).1,(pos a).2,if F = .R then (pos b).2-(pos a).2 else (pos b).1-(pos a).1,0],fun j => ?_⟩
    have hj : j = a ∨ j = b := by
      have : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
      exact this j
    rcases hj with rfl | rfl
    · rfl
    · change pos b = (Forma.linea F).casilla 1 _
      cases F <;> simp only [idx] at h1 <;> refine Prod.ext ?_ ?_ <;>
        simp [Forma.casilla,rumbo] <;> omega
  · rintro ⟨x,hx⟩ G i j hu
    obtain ⟨rfl,⟨hi,hj⟩ | ⟨hi,hj⟩⟩ := (unidoCruzado hb).mp hu
    · have ei : i = a := Fin.ext hi
      have ej : j = b := Fin.ext hj
      rw [hx i,hx j,ei,ej]
      cases G <;> simp [Forma.casilla,rumbo,idx,a,b] <;> ring_nf
    · have ei : i = b := Fin.ext hi
      have ej : j = a := Fin.ext hj
      rw [hx i,hx j,ei,ej]
      cases G <;> simp [Forma.casilla,rumbo,idx,a,b] <;> ring_nf

/-- El rombo: los seis pares comparten línea, cada uno en su familia, y el paso puede ser cualquiera. El rombo
y el cuadrado, con la conclusión entera de `LeyForma`, están en `Cuatro.lean`. -/
theorem formaCuatro (x : Fin 4 → ℤ) :
    let p := fun k => (Forma.cuatro false).casilla k x
    idx .A (p 0).1 (p 0).2 = idx .A (p 1).1 (p 1).2 ∧ idx .C (p 0).1 (p 0).2 = idx .C (p 2).1 (p 2).2 ∧
    idx .D (p 0).1 (p 0).2 = idx .D (p 3).1 (p 3).2 ∧ idx .D (p 1).1 (p 1).2 = idx .D (p 2).1 (p 2).2 ∧
    idx .R (p 1).1 (p 1).2 = idx .R (p 3).1 (p 3).2 ∧ idx .A (p 2).1 (p 2).2 = idx .A (p 3).1 (p 3).2 := by
  simp only [Forma.casilla,idx]
  refine ⟨?_,?_,?_,?_,?_,?_⟩ <;> ring

/-! ## 7. El objetivo no es vacío y b₃ se lee en dos clases -/

/-- Del enunciado objetivo: la diferencia entre dos clases de la misma paridad es b₃. -/
theorem lectura (h : TercerCoeficiente) {c : ℕ → ℤ → ℝ} (hc : RevisionMallas.EsSerie c) :
    ∃ b > 0, c 3 0 - c 3 2 = b ∧ c 3 3 - c 3 1 = b := by
  obtain ⟨⟨P,h1,h2⟩,_,h3⟩ := h
  obtain ⟨hb,K,B,hK⟩ := h3 P h1 h2
  refine ⟨b3 P,hb,?_,?_⟩
  · rw [hK c hc,hK c hc]; norm_num [chi]; ring
  · rw [hK c hc,hK c hc]; norm_num [chi,zpow_ofNat]; ring

end
end ReinasTercero
#print axioms ReinasTercero.chiNo
#print axioms ReinasTercero.posicionRegular
#print axioms ReinasTercero.hiloCteBien
#print axioms ReinasTercero.formaDoce
#print axioms ReinasTercero.lectura
