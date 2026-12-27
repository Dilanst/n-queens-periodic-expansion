import RaizR6C

/-! Raíz, paso y orden, cuarta parte: `LeyOrden`. Se lleva una cota doble: 2g y 5a+2g. Cada puerto trae
un peso, cada entrada vale al menos la suma de sus dos extremos y a cada vértice le queda uno. -/
namespace FilasR6.Raiz
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasMarca
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1000000
set_option maxRecDepth 2600

/-! ## Cotas de grado -/

/-- Todo coeficiente no nulo cumple h ≤ 2g y m ≤ 5a+2g. -/
def Orden (m h : ℤ) (X : DosL) : Prop := ∀ (a : ℕ) (g : ℤ), leeL X a g ≠ 0 → h ≤ 2*g ∧ m ≤ 5*a+2*g

theorem ordenBaja {m h m' h' : ℤ} {X : DosL} (hm : m' ≤ m) (hh : h' ≤ h) (H : Orden m h X) :
    Orden m' h' X := fun a g t => ⟨hh.trans (H a g t).1,hm.trans (H a g t).2⟩

theorem ordenDos {m h m' h' : ℤ} {X : DosL} (H : Orden m h X) (H' : Orden m' h' X) : Orden m h' X :=
  fun a g t => ⟨(H' a g t).1,(H a g t).2⟩

theorem ordenCero (m h : ℤ) : Orden m h 0 := fun a g t => (t (by simp [leeL])).elim

theorem ordenSuma {ι : Type} {m h : ℤ} (S : Finset ι) (F : ι → DosL) (H : ∀ i ∈ S, Orden m h (F i)) :
    Orden m h (∑ i ∈ S, F i) := by
  intro a g t
  rw [leeLSuma] at t
  obtain ⟨i,hi,hn⟩ := exists_ne_zero_of_sum_ne_zero t
  exact H i hi a g hn

theorem ordenMas {m h : ℤ} {X Y : DosL} (H : Orden m h X) (H' : Orden m h Y) : Orden m h (X+Y) := by
  intro a g t
  by_cases hx : leeL X a g = 0
  · refine H' a g fun hy => t ?_
    have : leeL (X+Y) a g = leeL X a g + leeL Y a g := by simp [leeL]
    rw [this,hx,hy,add_zero]
  · exact H a g hx

theorem ordenNeg {m h : ℤ} {X : DosL} (H : Orden m h X) : Orden m h (-X) := by
  intro a g t
  refine H a g fun hx => t ?_
  have : leeL (-X) a g = -leeL X a g := by simp [leeL]
  rw [this,hx,neg_zero]

theorem ordenPor {m h m' h' : ℤ} {X Y : DosL} (H : Orden m h X) (H' : Orden m' h' Y) :
    Orden (m+m') (h+h') (X*Y) := by
  intro a g t
  have e : leeL (X*Y) a g = ∑ p ∈ antidiagonal a,
      (PowerSeries.coeff Lau p.1 X * PowerSeries.coeff Lau p.2 Y).coeff g := by
    rw [leeL,PowerSeries.coeff_mul,HahnSeries.coeff_sum]
  rw [e] at t
  obtain ⟨p,hp,hn⟩ := exists_ne_zero_of_sum_ne_zero t
  rw [HahnSeries.coeff_mul] at hn
  obtain ⟨q,hq,hn'⟩ := exists_ne_zero_of_sum_ne_zero hn
  have h₁ := H p.1 q.1 (left_ne_zero_of_mul hn')
  have h₂ := H' p.2 q.2 (right_ne_zero_of_mul hn')
  have h₃ := mem_antidiagonal.mp hp
  have h₄ := (mem_addAntidiagonal.mp hq).2.2
  omega

theorem ordenSube {m h : ℤ} {X : Dos}
    (H : ∀ a g : ℕ, lee X a g ≠ 0 → h ≤ 2*(g:ℤ) ∧ m ≤ 5*(a:ℤ)+2*g) : Orden m h (sube X) := by
  intro a g t
  by_cases hg : g < 0
  · exact (t (subeNegativo X a g hg)).elim
  · obtain ⟨n,rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hg)
    rw [leeSube] at t
    exact H a n t

theorem ordenLibre (X : Dos) : Orden 0 0 (sube X) := ordenSube fun a g _ => by omega
theorem ordenNum (c : ℂ) : Orden 0 0 (num c) := ordenLibre _
theorem ordenUno : Orden 0 0 (1 : DosL) := by
  have := ordenLibre 1
  rwa [map_one] at this

theorem ordenU : Orden 2 2 (sube u) := by
  refine ordenSube fun a g t => ?_
  have h : u = letra 0 1 := by rw [letra,pow_zero,pow_one,one_mul]
  rw [h,leeLetra] at t
  have e : (0,1) = (a,g) := by
    by_contra hn
    exact t (if_neg hn)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  norm_num

theorem ordenZ : Orden 5 0 (sube PowerSeries.X) := by
  refine ordenSube fun a g t => ?_
  have h : (PowerSeries.X : Dos) = letra 1 0 := by rw [letra,pow_zero,pow_one,mul_one]
  rw [h,leeLetra] at t
  have e : (1,0) = (a,g) := by
    by_contra hn
    exact t (if_neg hn)
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  norm_num

theorem ordenDivide {m h : ℤ} {X Y : Dos} (H : Orden m h (sube X)) (hd : X ∣ Y) : Orden m h (sube Y) := by
  obtain ⟨Z,rfl⟩ := hd
  rw [map_mul]
  simpa using ordenPor H (ordenLibre Z)

theorem ordenUi : Orden (-2) (-2) ui := by
  intro a g t
  have h : a = 0 ∧ g = -1 := by
    by_contra hn
    refine t ?_
    rw [leeL,ui,PowerSeries.coeff_C]
    by_cases ha : a = 0
    · rw [if_pos ha]
      exact HahnSeries.coeff_single_of_ne fun hg => hn ⟨ha,hg⟩
    · rw [if_neg ha,HahnSeries.coeff_zero]
  obtain ⟨rfl,rfl⟩ := h
  norm_num

theorem ordenProd {ι : Type} (S : Finset ι) (F : ι → DosL) (m h : ι → ℤ)
    (H : ∀ i ∈ S, Orden (m i) (h i) (F i)) : Orden (∑ i ∈ S, m i) (∑ i ∈ S, h i) (∏ i ∈ S, F i) := by
  induction S using Finset.induction_on with
  | empty => simpa using ordenUno
  | @insert i S hi ih =>
    rw [sum_insert hi,sum_insert hi,prod_insert hi]
    exact ordenPor (H i (mem_insert_self _ _)) (ih fun j hj => H j (mem_insert_of_mem hj))

/-! ## Pesos de los puertos y entradas -/

/-- Peso de un puerto en 5a+2g. -/
def pesoM : Modo → ℤ
  | .sitio => -1 | _ => 1
/-- Peso de un puerto en 2g: sólo paga el nudo libre. -/
def pesoG : Modo → ℤ
  | .libre => 1 | _ => 0

theorem ordenIdentidad (a b : Modo) : Orden (pesoM a + pesoM b) (pesoG a + pesoG b) (identidad a b) := by
  have h₁ : ∀ {m h : ℤ}, m ≤ 0 → h ≤ 0 → Orden m h (1:DosL) := fun a b => ordenBaja a b ordenUno
  have h₂ : ∀ {m h : ℤ}, m ≤ 2 → h ≤ 2 → Orden m h (sube u) := fun a b => ordenBaja a b ordenU
  cases a <;> cases b <;>
    first
    | exact ordenCero _ _
    | exact h₁ (by decide) (by decide)
    | exact ordenNeg (h₁ (by decide) (by decide))
    | exact h₂ (by decide) (by decide)
    | exact ordenNeg (h₂ (by decide) (by decide))

theorem ordenSigno (a : Modo) : Orden 0 0 (signoM a) := by
  cases a
  exacts [ordenNeg ordenUno,ordenUno,ordenUno,ordenNeg ordenUno]

theorem ordenExtremo (a : Modo) (b : Bool) : Orden 0 0 (extremo a b) := by
  cases a <;> cases b <;>
    first
    | exact ordenUno
    | exact ordenCero _ _
    | exact ordenBaja (by norm_num) (by norm_num) ordenU

theorem divideIzq {ι : Type} [Fintype ι] {d : Dos} {X : Matrix ι ι Dos} (h : ∀ i j, d ∣ X i j)
    (Y : Matrix ι ι Dos) (i j : ι) : d ∣ (X * Y) i j := by
  rw [Matrix.mul_apply]
  exact dvd_sum fun k _ => (h i k).mul_right _

theorem divideDer {ι : Type} [Fintype ι] {d : Dos} (X : Matrix ι ι Dos) {Y : Matrix ι ι Dos}
    (h : ∀ i j, d ∣ Y i j) (i j : ι) : d ∣ (X * Y) i j := by
  rw [Matrix.mul_apply]
  exact dvd_sum fun k _ => (h k j).mul_left _

theorem divideTramo {B : MatPaq} (β : TramosB B) (i j : ReinasExtraccion.Linea) :
    u ∣ tramo β (punta true) i j := by
  refine dvd_sum fun x _ => ?_
  cases h : β i j x
  · simp [punta]
  · exact ((dvd_refl u).trans (by simp)).mul_left _ |>.mul_right _

section Motor
variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M)

/-- Todo camino cuesta dos y, si acaba en campo por algún lado, gana al menos un grado auxiliar. -/
theorem ordenCamino (t : Perfil) (i j : ReinasExtraccion.Linea) :
    Orden 2 (if t.1 ∨ t.2 then 2 else 0) (sube (caminos A t i j)) := by
  unfold caminos
  by_cases h : i ∈ A.S ∧ j ∈ A.S
  · rw [dif_pos h,matrizFinita,map_add]
    refine ordenMas ?_ ?_
    · refine ordenBaja le_rfl (by split <;> norm_num) (ordenDivide ordenU ?_)
      rw [directa,mon]
      refine Dvd.dvd.mul_left (Dvd.dvd.mul_right (Dvd.dvd.mul_right ?_ _) _) _
      simp [cuenta,letra,ReinasCorrespondencia.elemental,gCamino,longitud]
    · have hu (a b : A.S) : u ∣ matriz A.S (tramo A.β (punta true)) a b := divideTramo A.β a b
      have hz : Orden 2 0 (sube ((matriz A.S (tramo A.β (punta t.1)) * matriz A.S (sitio A.δ) *
          (∑ l ∈ range A.N, giro A.S A.β A.δ ^ l) * matriz A.S (tramo A.β (punta t.2))) ⟨i,h.1⟩ ⟨j,h.2⟩)) :=
        ordenBaja (by norm_num) le_rfl (ordenDivide ordenZ (divideIzq
          (divideIzq (paga A.S A.β A.δ (punta t.1)) _) _ _ _))
      split
      next ht =>
        refine ordenDos hz (ordenDivide ordenU ?_)
        rcases ht with ht | ht
        · rw [ht]
          exact divideIzq (divideIzq (divideIzq hu _) _) _ _ _
        · rw [ht]
          exact divideDer _ hu _ _
      next => exact hz
  · rw [dif_neg h,map_zero]
    exact ordenCero _ _

/-- Cada entrada vale al menos la suma de los pesos de sus dos puertos. -/
theorem ordenEntrada (p q : Pto) :
    Orden (pesoM p.1 + pesoM q.1) (pesoG p.1 + pesoG q.1) (QC A p q) := by
  unfold QC arista
  refine ordenMas ?_ ?_
  · split
    · exact ordenIdentidad _ _
    · exact ordenCero _ _
  · have hm (a : Modo) : pesoM a ≤ 1 := by cases a <;> decide
    have hg (a : Modo) : pesoG a ≤ 1 := by cases a <;> decide
    have hs : Orden (pesoM p.1 + pesoM q.1) (pesoG p.1 + pesoG q.1)
        (∑ t : Perfil, extremo p.1 t.1 * extremo q.1 t.2 * sube (caminos A t p.2 q.2)) := by
      refine ordenSuma _ _ fun t _ => ?_
      have h := ordenPor (ordenPor (ordenExtremo p.1 t.1) (ordenExtremo q.1 t.2))
        (ordenCamino A t p.2 q.2)
      have a₁ := hm p.1
      have a₂ := hm q.1
      by_cases ht : t.1 ∨ t.2
      · rw [if_pos ht] at h
        have b₁ := hg p.1
        have b₂ := hg q.1
        exact ordenBaja (by linarith) (by linarith) h
      · rw [if_neg ht] at h
        obtain ⟨c₁,c₂⟩ := not_or.mp ht
        have d₁ : t.1 = false := by simpa using c₁
        have d₂ : t.2 = false := by simpa using c₂
        have cero (a : Modo) : extremo a false = 0 ∨ pesoG a = 0 := by
          cases a
          exacts [.inr rfl,.inr rfl,.inl rfl,.inr rfl]
        rcases cero p.1 with e | e
        · rw [d₁,e,zero_mul,zero_mul]; exact ordenCero _ _
        rcases cero q.1 with f | f
        · rw [d₂,f,mul_zero,zero_mul]; exact ordenCero _ _
        exact ordenBaja (by linarith) (by rw [e,f]; norm_num) h
    simpa using ordenPor (ordenPor (ordenSigno p.1) (ordenSigno q.1)) hs

/-! ## Vértices y palabras -/

def cargaM (v : Vertice Pto DosL) : ℤ := (v.puertos.map fun p => pesoM p.1).sum
def cargaG (v : Vertice Pto DosL) : ℤ := (v.puertos.map fun p => pesoG p.1).sum

/-- Pagados sus puertos, al vértice le queda al menos uno y ningún grado auxiliar negativo. -/
def Paga (v : Vertice Pto DosL) : Prop := Orden (1 - cargaM v) (-cargaG v) v.peso

theorem pagaVertice (B : ℕ) (i : Indice M) (hi : i ∈ indices M B) : Paga (vertice M i) := by
  rcases i with ⟨F,p⟩ | ⟨b,x,l⟩
  · have hd : (PowerSeries.X : Dos) ∣ polSitio M F p :=
      dvd_sum fun b _ => ((dvd_refl _).mul_left _).trans (by rw [pow_succ,← mul_assoc])
    have hl : ((familias.filter (· ∈ F)).length : ℤ) ≤ 4 := by
      exact_mod_cast (List.length_filter_le _ _).trans (le_refl 4)
    refine ordenBaja ?_ ?_ (ordenDivide ordenZ hd)
    · have : cargaM (vertice M (.inl (F,p))) = -((familias.filter (· ∈ F)).length : ℤ) := by
        simp [cargaM,vertice,pesoM,Function.comp_def]
      rw [this]
      linarith
    · have : cargaG (vertice M (.inl (F,p))) = 0 := by
        simp [cargaG,vertice,pesoG,Function.comp_def]
      rw [this,neg_zero]
  · have hl : 3 ≤ l := by
      have := (mem_disjSum.mp hi)
      simp only [reduceCtorEq,and_false,exists_false,false_or,Sum.inr.injEq,exists_eq_right] at this
      exact (mem_Icc.mp (mem_product.mp (mem_product.mp this).2).2).1
    have hl' : (3:ℤ) ≤ l := by exact_mod_cast hl
    cases b
    · have h₁ : cargaM (vertice M (.inr (false,x,l))) = l := by simp [cargaM,vertice,pesoM]
      have h₂ : cargaG (vertice M (.inr (false,x,l))) = 0 := by simp [cargaG,vertice,pesoG]
      have h : Orden 0 0 (vertice M (.inr (false,x,l))).peso := by
        simpa [vertice] using ordenNum (pesoNudo l : ℂ)
      exact ordenBaja (by rw [h₁]; linarith) (by rw [h₂,neg_zero]) h
    · have h₁ : cargaM (vertice M (.inr (true,x,l))) = l := by simp [cargaM,vertice,pesoM]
      have h₂ : cargaG (vertice M (.inr (true,x,l))) = l := by simp [cargaG,vertice,pesoG]
      have h : Orden (-2) (-2) (vertice M (.inr (true,x,l))).peso := by
        have hu : Orden (-2) (-2) (ui-1) := by
          rw [sub_eq_add_neg]
          exact ordenMas ordenUi (ordenBaja (by norm_num) (by norm_num) (ordenNeg ordenUno))
        simpa [vertice] using ordenPor (ordenNum (pesoNudo l : ℂ)) hu
      exact ordenBaja (by rw [h₁]; linarith) (by rw [h₂]; linarith) h

theorem pagaMarca (x : ReinasExtraccion.Linea) : Paga (marcaEn M x) := by
  have h₁ : cargaM (marcaEn M x) = 1 := by simp [cargaM,marcaEn,pesoM]
  have h₂ : cargaG (marcaEn M x) = 0 := by simp [cargaG,marcaEn,pesoG]
  exact ordenBaja (by rw [h₁]; norm_num) (by rw [h₂,neg_zero]) (ordenNum _)

/-- Cada par reúne los pesos de sus dos puertos. -/
theorem juntaPares {k : ℕ} {x : Fin k → Vertice Pto DosL} (σ : Pie x → Pie x) (hσ : esPareo σ)
    (f : Pie x → ℤ) :
    ∑ p ∈ univ.filter (fun p => antes p (σ p)), (f p + f (σ p)) = ∑ p, f p := by
  rw [sum_add_distrib,← sum_filter_add_sum_filter_not univ (fun p => antes p (σ p)) f]
  congr 1
  refine sum_nbij' σ σ ?_ ?_ (fun p _ => (hσ p).1) (fun p _ => (hσ p).1) (fun _ _ => rfl)
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,fun h => ?_⟩
    rw [(hσ p).1] at h
    exact antesAsim h (mem_filter.mp hp).2
  · intro p hp
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    rw [(hσ p).1]
    exact (antesTotal p (σ p) (Ne.symm (hσ p).2)).resolve_left (mem_filter.mp hp).2

/-- Una palabra de k vértices cuesta al menos k con cualquier emparejamiento. -/
theorem ordenPalabra {k : ℕ} (x : Fin k → Vertice Pto DosL) (hx : ∀ i, Paga (x i))
    (σ : Pie x → Pie x) (hσ : esPareo σ) :
    Orden k 0 ((∏ i, (x i).peso) * pesoPareo (QC A) x σ) := by
  have carga (f : Modo → ℤ) : ∑ p : Pie x, f (etiqueta x p).1 =
      ∑ i, ((x i).puertos.map fun p => f p.1).sum := by
    rw [Fintype.sum_sigma]
    refine sum_congr rfl fun i _ => ?_
    rw [← Fin.sum_univ_fun_getElem]
    rfl
  have h₁ := ordenProd univ (fun i => (x i).peso) _ _ (fun i _ => hx i)
  have h₂ := ordenProd (univ.filter fun p : Pie x => antes p (σ p))
    (fun p => QC A (etiqueta x p) (etiqueta x (σ p))) _ _ (fun p _ => ordenEntrada A _ _)
  rw [juntaPares σ hσ (fun p => pesoM (etiqueta x p).1),
    juntaPares σ hσ (fun p => pesoG (etiqueta x p).1),carga,carga] at h₂
  refine ordenBaja ?_ ?_ (ordenPor h₁ h₂)
  · simp [cargaM,sum_sub_distrib]
  · simp [cargaG]

theorem ordenConexa (B n : ℕ) (r : Vertice Pto DosL) (hr : Paga r) :
    Orden (n+1:ℕ) 0 (conexa (QC A) (indices M B) (vertice M) r n) := by
  refine ordenSuma _ _ fun w hw => ?_
  have hx : ∀ i, Paga (conRaiz (vertice M) r w i) := by
    intro i
    refine Fin.cases hr (fun i => ?_) i
    exact pagaVertice B _ (Fintype.mem_piFinset.mp hw i)
  rw [mul_sum]
  refine ordenSuma _ _ fun σ hσ => ?_
  have h := ordenPalabra A (conRaiz (vertice M) r w) hx σ (mem_filter.mp hσ).2.1
  rw [Fin.prod_univ_succ] at h
  exact h

theorem ordenTotal (B n : ℕ) : Orden n 0 (total A B n) := by
  rw [total,← zero_add (n:ℤ),← zero_add (0:ℤ)]
  refine ordenPor (ordenNum _) ?_
  rw [vertices,potencia (QC A) (aristaSim A)]
  refine ordenSuma _ _ fun w hw => ?_
  rw [suma,mul_sum]
  refine ordenSuma _ _ fun σ hσ => ?_
  have he := (todosPareos _ σ).mp hσ
  rw [← pesoIgual (QC A) (aristaSim A) _ σ he]
  exact ordenPalabra A _ (fun i => pagaVertice B _ (Fintype.mem_piFinset.mp hw i)) σ he

theorem ordenFac (n : ℕ) {m : ℤ} {X : DosL} (H : Orden m 0 X) : Orden m 0 (fac n * X) := by
  simpa using ordenPor (ordenNum _) H

end Motor

/-- Cada vértice cuesta al menos uno y ningún grado auxiliar es negativo. -/
theorem leyOrden : LeyOrden := by
  intro s K M A B n a g
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := ordenTotal A B n a g h
    omega
  · have := ordenFac (n+1) (ordenSuma _ _ fun i hi =>
      ordenConexa A B n (vertice M i) (pagaVertice B i hi)) a g h
    push_cast at this
    omega
  · have := ordenFac n (ordenSuma _ _ fun x (_ : x ∈ lineasMarca M) =>
      ordenConexa A B n (marcaEn M x) (pagaMarca x)) a g h
    push_cast at this
    omega

end
end FilasR6.Raiz

#print axioms FilasR6.Raiz.leyOrden
