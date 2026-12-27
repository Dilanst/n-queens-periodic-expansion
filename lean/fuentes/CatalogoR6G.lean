import CatalogoR6F

/-! Catálogo, séptima parte: la suma conexa de palabras ordenadas, repartida en sitios y nudos. -/
namespace FilasR6.Cat
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasMarca
open ReinasRecorte hiding forma
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 400000
set_option maxRecDepth 2600

variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

variable (M) in
def sitiosI : Finset (Sitio M) := (univ.filter fun F : Finset Fam => F.card = 3 ∨ F.card = 4) ×ˢ univ
variable (M) in
def nudosI (B : ℕ) : Finset Clase := lineasDe M.T ×ˢ Icc 3 B
variable (M) in
/-- Sin marca, o con una marca en cada línea axial. -/
def marcas (mk : Bool) : Finset (Option ReinasExtraccion.Linea) :=
  if mk then (lineasMarca M).image some else {none}

/-- Palabras de q sitios y después n nudos, con el divisor de cada clase. -/
def pieza (mk : Bool) (B q n : ℕ) : DosL :=
  fac q * fac n * ∑ z ∈ Fintype.piFinset (fun _ : Fin q => sitiosI M),
    ∑ k ∈ Fintype.piFinset (fun _ : Fin n => (univ : Finset Bool) ×ˢ nudosI M B), ∑ o ∈ marcas M mk,
      rama (QC A) (pinta M o (Sum.elim (fun i => Sum.inl (z i)) (fun i => Sum.inr (k i))))

theorem repartePalabras (mk : Bool) (B N : ℕ) :
    fac N * ∑ o ∈ marcas M mk, ∑ x ∈ Fintype.piFinset (fun _ : Fin N => indices M B),
      rama (QC A) (pinta M o x) = ∑ q ∈ range (N+1), pieza A mk B q (N-q) := by
  have h (o) := intercala (sitiosI M) ((univ : Finset Bool) ×ˢ nudosI M B) N
    (fun V _ (x : V → Indice M) => rama (QC A) (pinta M o x)) (fun V W _ _ e x => by
      refine Eq.trans ?_ (ramaEquiv (aristaSim A) (Equiv.sumCongr e (Equiv.refl _)) (pinta M o x))
      dsimp only
      congr 1
      funext v
      rcases v with v|v <;> rfl)
  have h' (o) : ∑ x ∈ Fintype.piFinset (fun _ : Fin N => indices M B), rama (QC A) (pinta M o x) = _ := h o
  simp_rw [h',mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun q hq => ?_
  have hq' : q ≤ N := by have := mem_range.mp hq; omega
  unfold pieza
  rw [← facPaso N q hq',mul_sum,sum_comm]
  refine sum_congr rfl fun z _ => ?_
  rw [mul_sum,sum_comm]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun o _ => (mul_assoc _ _ _).symm

theorem conexaUPalabras (B n : ℕ) :
    conexaU A B n = ∑ q ∈ range (n+1+1), pieza A false B q (n+1-q) := by
  rw [← repartePalabras,conexaU]
  refine congrArg (_ * ·) ?_
  simp_rw [conexaRama (aristaSim A)]
  simp only [marcas,Bool.false_eq_true,if_false,sum_singleton]
  rw [← sum_product']
  refine sum_nbij' (fun p => (Fin.cons p.1 p.2 : Fin (n+1) → Indice M)) (fun x => (x 0,Fin.tail x))
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨i,w⟩ h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    exact Fintype.mem_piFinset.mpr (Fin.cases h1 (Fintype.mem_piFinset.mp h2))
  · intro x h
    have h' := Fintype.mem_piFinset.mp h
    exact mem_product.mpr ⟨h' 0,Fintype.mem_piFinset.mpr fun i => h' i.succ⟩
  · rintro ⟨i,w⟩ _
    simp
  · intro x _
    exact Fin.cons_self_tail x
  · rintro ⟨i,w⟩ _
    have hv : IsEmpty ↥(none : Option ReinasExtraccion.Linea).toFinset := 
      ⟨fun x => by cases Option.mem_toFinset.mp x.2⟩
    unfold pinta
    rw [← ramaVacia (aristaSim A)]
    congr 1
    funext j
    refine Fin.cases ?_ (fun j => ?_) j <;> simp

theorem conexaVPalabras (B n : ℕ) :
    conexaV A B n = ∑ q ∈ range (n+1), pieza A true B q (n-q) := by
  rw [← repartePalabras,conexaV]
  refine congrArg (_ * ·) ?_
  simp_rw [conexaRama (aristaSim A)]
  simp only [marcas,if_true]
  rw [sum_image (fun _ _ _ _ h => Option.some.inj h)]
  refine sum_congr rfl fun x _ => sum_congr rfl fun w _ => ?_
  let _ : Unique ↥(some x : Option ReinasExtraccion.Linea).toFinset :=
    ⟨⟨⟨x,by simp⟩⟩,fun y => Subtype.ext (Option.some.inj (uneMarca _ y)).symm⟩
  rw [ramaRaiz (U:=↥(some x : Option ReinasExtraccion.Linea).toFinset) (aristaSim A)]
  unfold pinta
  congr 1
  funext v
  rcases v with v|v
  · rfl
  · exact congrArg (marcaEn M) (Option.some.inj (uneMarca _ v))

/-- Los pares (sitios, nudos) de las dos ventanas de la derecha. -/
def pares (mk : Bool) (B : ℕ) : Finset (ℕ × ℕ) :=
  (range (B+1) ×ˢ range (B+1)).filter fun p => ∃ n < B, p.1+p.2 = n + if mk then 0 else 1

theorem sumaPares {R : Type} [AddCommMonoid R] (mk : Bool) (B : ℕ) (F : ℕ → ℕ → R) :
    ∑ n ∈ range B, ∑ q ∈ range (n + (if mk then 0 else 1) + 1), F q (n + (if mk then 0 else 1) - q) =
      ∑ p ∈ pares mk B, F p.1 p.2 := by
  rw [sum_sigma']
  have hc : (if mk then 0 else 1 : ℕ) ≤ 1 := by split <;> omega
  unfold pares
  generalize (if mk then 0 else 1 : ℕ) = c at *
  refine sum_nbij' (fun x => (x.2,x.1+c-x.2)) (fun p => ⟨p.1+p.2-c,p.1⟩) ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n,q⟩ h
    simp only [mem_sigma,mem_range] at h
    simp only [mem_filter,mem_product,mem_range]
    exact ⟨by omega,n,h.1,by omega⟩
  · rintro ⟨q,m⟩ h
    simp only [mem_filter,mem_product,mem_range] at h
    obtain ⟨_,n,hn,he⟩ := h
    simp only [mem_sigma,mem_range]
    omega
  · rintro ⟨n,q⟩ h
    simp only [mem_sigma,mem_range] at h
    simp only [Sigma.mk.injEq,heq_eq_eq,and_true]
    omega
  · rintro ⟨q,m⟩ h
    simp only [mem_filter,mem_product,mem_range] at h
    obtain ⟨_,n,hn,he⟩ := h
    simp only [Prod.mk.injEq,true_and]
    omega
  · intro _ _
    rfl

theorem derecha (B : ℕ) :
    ∑ n ∈ range B, conexaU A B n = ∑ p ∈ pares false B, pieza A false B p.1 p.2 ∧
    ∑ n ∈ range B, conexaV A B n = ∑ p ∈ pares true B, pieza A true B p.1 p.2 := by
  rw [← sumaPares,← sumaPares]
  exact ⟨sum_congr rfl fun n _ => conexaUPalabras A B n,sum_congr rfl fun n _ => conexaVPalabras A B n⟩

/-! ## Cambios de índice entre formas y palabras -/

theorem desdobla {α β R : Type} [AddCommMonoid R] {n : ℕ} (I : Finset α) (J : Finset β)
    (H : (Fin n → α) → (Fin n → β) → R) :
    ∑ x ∈ Fintype.piFinset (fun _ : Fin n => I), ∑ y ∈ Fintype.piFinset (fun _ : Fin n => J), H x y =
      ∑ w ∈ Fintype.piFinset (fun _ : Fin n => I ×ˢ J), H (fun i => (w i).1) (fun i => (w i).2) := by
  rw [← sum_product']
  refine sum_nbij' (fun p i => (p.1 i,p.2 i)) (fun w => (fun i => (w i).1,fun i => (w i).2)) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨x,y⟩ h
    obtain ⟨h1,h2⟩ := mem_product.mp h
    exact Fintype.mem_piFinset.mpr fun i =>
      mem_product.mpr ⟨Fintype.mem_piFinset.mp h1 i,Fintype.mem_piFinset.mp h2 i⟩
  · intro w h
    have h' := fun i => mem_product.mp (Fintype.mem_piFinset.mp h i)
    exact mem_product.mpr ⟨Fintype.mem_piFinset.mpr fun i => (h' i).1,
      Fintype.mem_piFinset.mpr fun i => (h' i).2⟩

theorem mem_lineasDe (T : Tablero) (x : ReinasExtraccion.Linea) :
    x ∈ lineasDe T ↔ x.2 ∈ T.lineas x.1 := by
  obtain ⟨f,i⟩ := x
  simp [lineasDe]

theorem desdoblaNudos {R : Type} [AddCommMonoid R] {n : ℕ} (B : ℕ)
    (H : (Fin n → Fam × ℕ) → (Fin n → ℤ) → R) :
    ∑ f ∈ Fintype.piFinset (fun _ : Fin n => (univ : Finset Fam) ×ˢ Icc 3 B),
      ∑ l ∈ Fintype.piFinset (fun i : Fin n => M.T.lineas (f i).1), H f l =
      ∑ k ∈ Fintype.piFinset (fun _ : Fin n => nudosI M B),
        H (fun i => ((k i).1.1,(k i).2)) (renglon k) := by
  rw [sum_sigma']
  refine sum_nbij' (fun p i => (((p.1 i).1,p.2 i),(p.1 i).2))
    (fun k => ⟨fun i => ((k i).1.1,(k i).2),fun i => (k i).1.2⟩) ?_ ?_
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
  · rintro ⟨f,l⟩ h
    obtain ⟨h1,h2⟩ := mem_sigma.mp h
    refine Fintype.mem_piFinset.mpr fun i => mem_product.mpr ⟨?_,?_⟩
    · exact (mem_lineasDe _ _).mpr (Fintype.mem_piFinset.mp h2 i)
    · exact (mem_product.mp (Fintype.mem_piFinset.mp h1 i)).2
  · intro k h
    have h' := fun i => mem_product.mp (Fintype.mem_piFinset.mp h i)
    exact mem_sigma.mpr ⟨Fintype.mem_piFinset.mpr fun i => mem_product.mpr ⟨mem_univ _,(h' i).2⟩,
      Fintype.mem_piFinset.mpr fun i => (mem_lineasDe _ _).mp (h' i).1⟩

def familiasM (mk : Bool) : Finset (Option Fam) := if mk then {some .R,some .C} else {none}

def lineasO (T : Tablero) : Option Fam → Finset ℤ
  | some F => T.lineas F
  | none => {0}

theorem desdoblaMarca {R : Type} [AddCommMonoid R] (mk : Bool) (H : Option Fam → ℤ → R) :
    ∑ o ∈ familiasM mk, ∑ m ∈ lineasO M.T o, H o m =
      ∑ o ∈ marcas M mk, H (o.map Prod.fst) (altura o) := by
  cases mk with
  | false => simp [familiasM,marcas,lineasO,altura]
  | true =>
    simp only [familiasM,marcas,if_true]
    rw [sum_image (fun _ _ _ _ h => Option.some.inj h),sum_pair (by decide)]
    unfold lineasMarca
    rw [sum_biUnion]
    · rw [sum_pair (by decide),sum_image (fun _ _ _ _ h => congrArg Prod.snd h),
        sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
      rfl
    · intro i _ j _ hij
      refine disjoint_left.mpr fun x hx hy => ?_
      obtain ⟨_,_,rfl⟩ := mem_image.mp hx
      obtain ⟨_,_,h⟩ := mem_image.mp hy
      exact hij (congrArg Prod.fst h).symm

end
end FilasR6.Cat
