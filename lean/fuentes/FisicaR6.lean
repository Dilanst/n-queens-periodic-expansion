import FisicaR6B

/-! Física, entrega: la tabla de soportes es el funcional elemental con los sitios cuadráticos como vértices.
La identidad local de los nudos, `LeyNudos`, entra como hipótesis. -/
namespace FilasR6.Fis
open Finset ReinasCoste ReinasUnica ReinasCorrespondencia ReinasRecorte ReinasMarca
open ReinasExtraccion hiding lee leeSuma prolonga letra
open ReinasInserta ReinasCierreDos.Productos ReinasC2Paso.Ensamble ReinasC2Absorcion
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

section Enlace
variable {s : ℕ} {K : ℝ} {M : Motor s K} (A : Red.Datos M) {U : Atomos}
    {L R C : Finset ℕ} {x : Finset ℕ → ℂ → ℂ} {r : ℝ} {ν : ℕ → ReinasExtraccion.Linea}

/-! ## Los sitios en puertos, átomo por átomo -/

/-- Puerto de sitio de una línea. -/
def yS (i : ReinasExtraccion.Linea) : MvPolynomial Pto DosL := MvPolynomial.X (Modo.sitio,i)

variable (M) in
/-- Los sitios ordinarios, de tres y de cuatro puertos. -/
def ordinarios : MvPolynomial Pto DosL :=
  ∑ i ∈ (univ.filter fun F : Finset Fam => F.card = 3 ∨ F.card = 4) ×ˢ univ, (vertice M (.inl i)).mono

theorem parteVertices (B : ℕ) : vertices M B = ordinarios M + nudosM M B := by
  unfold vertices familia indices
  rw [sum_disj_sum]
  rfl

theorem monoSitio (F : Finset Fam) (p : Fin M.T.n × Fin M.T.n) : (vertice M (.inl (F,p))).mono =
    MvPolynomial.C (sube (polSitio M F p)) * ∏ f ∈ F, yS (M.T.linea f p) := by
  have hn : (familias.filter (· ∈ F)).Nodup := List.Nodup.filter _ (by simp [familias])
  have hF : (familias.filter (· ∈ F)).toFinset = F := by
    ext f
    simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]
    exact and_iff_right (by cases f <;> simp [familias])
  have e : ∏ f ∈ F, yS (M.T.linea f p) =
      ((familias.filter (· ∈ F)).map fun f => yS (M.T.linea f p)).prod := by
    conv_lhs => rw [← hF]
    exact List.prod_toFinset _ hn
  rw [e]
  unfold Vertice.mono vertice
  dsimp only
  rw [List.map_map]
  rfl

theorem lineaInyecta (p : Fin M.T.n × Fin M.T.n) : Function.Injective fun f => M.T.linea f p :=
  fun _ _ h => congrArg Prod.fst h

/-- La suma de los sitios de dos, tres y cuatro puertos es la de los átomos con factores 1+τ. -/
theorem abreAtomos (hr : Realiza A U L R C x r ν) : cuadro A + ordinarios M =
    ∑ e ∈ fibrasFila U L, MvPolynomial.C (zeta (mu r A.N x e)) * (∏ i ∈ e, (1 + yS (ν i)) - 1) := by
  have h2 : (2 : MvPolynomial Pto DosL) * MvPolynomial.C (num (1/2)) = 1 := by
    have e : num 2 * num (1/2) = 1 := by rw [← numMul]; norm_num [num]
    have e' := congrArg (MvPolynomial.C (σ:=Pto)) e
    rwa [map_mul,map_one,num,map_ofNat,map_ofNat,map_ofNat] at e'
  rw [← junta h2 (fibrasFila U L) L (fun e he => (mem_filter.mp he).2)
    (fun e => MvPolynomial.C (zeta (mu r A.N x e))) (fun i => yS (ν i))]
  · refine congrArg₂ (·+·) ?_ ?_
    · unfold cuadro
      rw [hr.soporte,sum_image hr.nombres]
      refine sum_congr rfl fun i hi => ?_
      rw [sum_image hr.nombres]
      refine sum_congr rfl fun j hj => ?_
      rw [hr.pares i hi j hj,map_mul]
      refine congrArg₂ (·*·) (congrArg _ ?_) rfl
      split
      · simp
      · rw [subeSerie (range A.N) _ (fun k => k+1),← map_sum,← map_sum]
        congr 2
        unfold mu
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [map_sum,sum_mul]
    · obtain ⟨c,h1,h2,h3,h4⟩ := hr.sitios
      rw [← sitiosPorAtomo (fibrasFila U L) c h3 h4]
      unfold ordinarios
      rw [sum_product_right]
      refine sum_congr rfl fun p _ => ?_
      have e1 : ∀ F ∈ univ.filter (fun F : Finset Fam => F.card = 3 ∨ F.card = 4),
          (vertice M (.inl (F,p))).mono = (if c p ∈ fibrasFila U L then
            MvPolynomial.C (zeta (mu r A.N x (c p))) else 0) * ∏ f ∈ F, yS (M.T.linea f p) := by
        intro F hF
        rw [monoSitio,h1 p F (by have := (mem_filter.mp hF).2; omega)]
        split
        · rw [subeSerie (range A.N) _ (fun k => k+1)]; rfl
        · simp
      rw [sum_congr rfl e1,← mul_sum]
      split
      next hp =>
        congr 1
        have hsub : c p ⊆ L := (mem_filter.mp hp).2
        rw [← altosImagen yS (c p) ν (hr.nombres.mono hsub),h2 p hp,
          altosImagen yS univ _ (lineaInyecta p).injOn]
        unfold altos
        refine sum_congr ?_ fun _ _ => rfl
        ext F
        have : F.card ≤ 4 := (card_le_univ F).trans (by decide)
        simp only [mem_filter,mem_univ,true_and,powerset_univ]
        omega
      next => rw [zero_mul]
  · intro i hi
    rw [← map_sum,← map_sum,muMargen hr.regular hr.margen hi,map_zero,map_zero]

/-! ## El funcional de los nudos, con marca o sin ella -/

variable (M) in
def kap (m : Bool) : MvPolynomial Pto DosL :=
  if m then ∑ y ∈ lineasMarca M, (marcaEn M y).mono else 1

/-- Producto de factores de línea con los nudos ya exponenciados. -/
def psi (ν : ℕ → ReinasExtraccion.Linea) (m : Bool) (B : ℕ) (l : List ℕ) : DosL :=
  gauss (Q0 A) (kap M m * ex fac B (nudosM M B) * (l.map fun i => 1 + yS (ν i)).prod)

theorem gradoKap (V : ℤ → AddSubgroup DosL) (hV : Filtro V)
    (hn : ∀ (g : ℤ) (c : ℂ), PowerSeries.C Lau (HahnSeries.single g c) ∈ V (2*g)) (m : Bool) :
    Grado V pw 0 (kap M m) := by
  cases m
  · exact Grado.uno hV
  · exact gradoMarca V hV hn

theorem gradoLineas (l : List ℕ) : Grado fijas pw 0 (l.map fun i => 1 + yS (ν i)).prod := by
  induction l with
  | nil => exact Grado.uno filtroFijas
  | cons i l ih =>
    rw [List.map_cons,List.prod_cons]
    have h1 : Grado fijas pw 0 (1 + yS (ν i)) :=
      (Grado.uno filtroFijas).mas fun m => Grado.pto (w:=pw) filtroFijas (Modo.sitio,ν i) m
    exact h1.por filtroFijas ih

/-- Los nudos no contienen z. -/
theorem psiFija (m : Bool) (B : ℕ) (l : List ℕ) : psi A ν m B l ∈ fijas 0 :=
  gaussEn filtroFijas (entradaFija A) (((gradoKap fijas filtroFijas (fun _ _ => mem_fijas _) m).por
    filtroFijas (exGrado filtroFijas facFija B (gradoNudos fijas filtroFijas (fun _ _ => mem_fijas _) B))).por
      filtroFijas (gradoLineas l))

/-- La ley de los nudos, en una sola fórmula para los dos sectores. -/
theorem leePsi (hN : LeyNudos) (hr : Realiza A U L R C x r ν) (m : Bool) (l : List ℕ)
    (hl : ∀ i ∈ l, i ∈ L) (hh : (l.filter (· ∈ R)).length = (l.filter (· ∈ C)).length) (g B : ℕ)
    (hB : 2*g+l.length+2 ≤ B) : (s:ℂ)^g * leeL (psi A ν m B l) 0 g =
      if l.Nodup then ReinasC2Pesos.Formula.escalar m (l.filter (· ∈ R)).length g else 0 := by
  have h := hN A hr l hl hh g B hB
  dsimp only at h
  rw [ReinasC2Pesos.Formula.leeEscalar]
  cases m
  · have e : psi A ν false B l = ∑ n ∈ range (B+1), fac n * gauss (Q0 A) (nudosM M B ^ n *
        (l.map fun i => 1 + MvPolynomial.X (Modo.sitio,ν i)).prod) := by
      unfold psi kap ex
      rw [if_neg Bool.false_ne_true,one_mul,sum_mul,gaussSuma]
      refine sum_congr rfl fun n _ => ?_
      rw [mul_assoc,gaussEscala]
      rfl
    rw [e,h.1]
    rfl
  · have e : psi A ν true B l = ∑ n ∈ range (B+1), fac n * gauss (Q0 A)
        ((∑ y ∈ lineasMarca M, (marcaEn M y).mono) * (nudosM M B ^ n *
          (l.map fun i => 1 + MvPolynomial.X (Modo.sitio,ν i)).prod)) := by
      unfold psi kap ex
      rw [if_pos rfl,mul_sum,sum_mul,gaussSuma]
      refine sum_congr rfl fun n _ => ?_
      rw [← gaussEscala]
      congr 1
      unfold yS
      ring
    rw [e,h.2]
    rfl

/-! ## Palabras de átomos -/

/-- Lista de las líneas de una palabra de átomos. -/
def pal {j : ℕ} (f : Fin j → Finset ℕ) : List ℕ := (List.ofFn fun i => (f i).toList).flatten

theorem cuentaPal {j : ℕ} (f : Fin j → Finset ℕ) (i : ℕ) : (pal f).count i = usos univ f i := by
  unfold pal usos
  rw [List.count_flatten,List.map_ofFn,List.sum_ofFn,card_filter]
  refine sum_congr rfl fun k _ => ?_
  rw [Function.comp_apply]
  split
  next h => exact List.count_eq_one_of_mem (nodup_toList _) (mem_toList.mpr h)
  next h => exact List.count_eq_zero_of_not_mem fun q => h (mem_toList.mp q)

theorem largoPal {j : ℕ} (f : Fin j → Finset ℕ) (h : ∀ i, (f i).card ≤ 4) : (pal f).length ≤ 4*j := by
  unfold pal
  rw [List.length_flatten,List.map_ofFn,List.sum_ofFn]
  refine (sum_le_sum (g:=fun _ => 4) fun i _ => ?_).trans (by simp [mul_comm])
  rw [Function.comp_apply,length_toList]
  exact h i

theorem filtraPal (l : List ℕ) (S : Finset ℕ) :
    (l.filter (· ∈ S)).length = ∑ i ∈ S, l.count i := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.count_cons,sum_add_distrib,← ih,List.filter_cons,beq_iff_eq,sum_ite_eq]
    by_cases h : a ∈ S <;> simp [h]

theorem productoPal {j : ℕ} (f : Fin j → Finset ℕ) (Z : ℕ → MvPolynomial Pto DosL) :
    ((pal f).map Z).prod = ∏ k, ∏ i ∈ f k, Z i := by
  unfold pal
  rw [List.map_flatten,List.prod_flatten,List.map_ofFn,List.map_ofFn,List.prod_ofFn]
  exact prod_congr rfl fun k _ => prod_map_toList _ _

/-- Lectura física de las multiplicidades. -/
def phi (L R : Finset ℕ) (m : Bool) (g : ℕ) (v : ℕ → ℕ) : ℂ :=
  if ∀ i ∈ L, v i ≤ 1 then ReinasC2Pesos.Formula.escalar m (∑ i ∈ R, v i) g else 0

theorem cardAtomo (hr : Realiza A U L R C x r ν) {e : Finset ℕ} (he : e ∈ fibrasFila U L) : e.card ≤ 4 := by
  by_cases h : 2 < e.card
  · obtain ⟨c,_,h2,_,h4⟩ := hr.sitios
    obtain ⟨p,rfl⟩ := h4 e he h
    rw [← card_image_of_injOn (hr.nombres.mono (mem_filter.mp he).2),h2 p he]
    exact card_image_le.trans (by decide)
  · omega

/-- Una palabra de átomos vale lo que dicta su número de líneas y de ejes. -/
theorem leePalabra (hN : LeyNudos) (hr : Realiza A U L R C x r ν) (m : Bool) {j : ℕ}
    (f : Fin j → ↥(fibrasFila U L)) (g B : ℕ) (hB : 2*g+4*j+2 ≤ B) :
    (s:ℂ)^g * leeL (psi A ν m B (pal fun k => (f k).1)) 0 g = phi L R m g (usos univ fun k => (f k).1) := by
  have hL (i : ℕ) (hi : i ∈ pal fun k => (f k).1) : i ∈ L := by
    unfold pal at hi
    obtain ⟨l,hl,hi⟩ := List.mem_flatten.mp hi
    obtain ⟨k,rfl⟩ := (List.mem_ofFn' _ _).mp hl
    exact (mem_filter.mp (f k).2).2 (mem_toList.mp hi)
  have hS (S : Finset ℕ) : ((pal fun k => (f k).1).filter (· ∈ S)).length =
      ∑ i ∈ S, usos univ (fun k => (f k).1) i := by
    rw [filtraPal]; exact sum_congr rfl fun i _ => cuentaPal _ i
  have hn : (pal fun k => (f k).1).Nodup ↔ ∀ i ∈ L, usos univ (fun k => (f k).1) i ≤ 1 := by
    rw [List.nodup_iff_count_le_one]
    constructor
    · intro h i _; rw [← cuentaPal]; exact h i
    · intro h i
      by_cases hi : i ∈ pal fun k => (f k).1
      · rw [cuentaPal]; exact h i (hL i hi)
      · rw [List.count_eq_zero_of_not_mem hi]; exact Nat.zero_le _
  have hl := largoPal (fun k => (f k).1) fun k => cardAtomo A hr (f k).2
  rw [leePsi A hN hr m _ hL (by
    rw [hS,hS,totalUsos,totalUsos]
    exact sum_congr rfl fun k _ => (hr.fondo.ejes _ (f k).2).1) g B (by omega),hS]
  unfold phi
  simp only [hn]

/-! ## Truncamientos -/

/-- Dos polinomios que difieren en grado alto se leen igual. -/
theorem igualAlto {F G : MvPolynomial Pto DosL} {c : ℤ} (h : Grado coste pw c (F-G)) {a : ℕ} {g : ℤ}
    (hc : 5*a+2*g < c) : leeL (gauss (Q0 A) F) a g = leeL (gauss (Q0 A) G) a g := by
  have e : gauss (Q0 A) F = gauss (Q0 A) (F-G) + gauss (Q0 A) G := by rw [← gaussMas,sub_add_cancel]
  have e' : gauss (Q0 A) (F-G) = gauss (Q0 A) F - gauss (Q0 A) G := by rw [e,add_sub_cancel_right]
  by_contra hn
  have := gaussEn filtroCoste (entradaCoste A) h a g (by rw [e',leeLResta]; exact sub_ne_zero.mpr hn)
  omega

theorem restaUno {R ι : Type} [CommRing R] (I : Finset ι) (m P : ι → R) :
    ∑ e ∈ I, m e * (P e - 1) = -∑ e ∈ I, m e + ∑ e ∈ I, m e * P e := by
  simp only [mul_sub,mul_one,sum_sub_distrib]; ring

theorem reuneTres {R : Type} [CommRing R] (k a on t ao n c S : R) :
    k*(a*on - t - (ao*n - t)) - k*n*(c*S - ao) = a*(k*on) - k*n*(c*S) := by ring

/-- Se quitan todos los excesos y se junta la exponencial de los sitios. -/
theorem abreSerie (hr : Realiza A U L R C x r ν) (m : Bool) {a : ℕ} (ha : a ≤ A.N) (g B : ℕ)
    (hB : 5*a+2*g+2 ≤ B) :
    leeL (∑ k ∈ range (A.N+1), fac k * gauss (Q0 A) (cuadro A ^ k * (kap M m *
      ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n))) a g =
    leeL (gauss (Q0 A) (kap M m * ex fac B (nudosM M B) *
      (ex fac B (MvPolynomial.C (zeta (-∑ e ∈ fibrasFila U L, mu r A.N x e))) *
        ex fac B (∑ e ∈ fibrasFila U L, MvPolynomial.C (zeta (mu r A.N x e)) *
          ∏ i ∈ e, (1 + yS (ν i)))))) a g := by
  have hsing : ∀ (g : ℤ) (c : ℂ), PowerSeries.C Lau (HahnSeries.single g c) ∈ coste (2*g) := costeSingle
  have gK := gradoKap (M:=M) coste filtroCoste hsing m
  have gN := gradoNudos (M:=M) coste filtroCoste hsing B
  have gC := gradoCuadro A
  have gO : Grado coste pw 1 (ordinarios M) := Grado.suma _ _ fun i _ => gradoSitio i.1 i.2
  have hz : ∀ k, a < k → leeL (fac k * gauss (Q0 A) (cuadro A ^ k * (kap M m *
      ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n))) a g = 0 := by
    intro k hk
    have hV : Grado altura (fun _ => 0) 0 (vertices M B) := by
      rw [parteVertices]
      exact (Grado.suma _ _ fun i _ => alturaSitio i.1 i.2).mas
        (alturaFija (gradoNudos fijas filtroFijas (fun _ _ => mem_fijas _) B))
    have h1 : Grado altura (fun _ => 0) (k*1) (MvPolynomial.C (fac k) * (cuadro A ^ k * (kap M m *
        ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n))) := by
      refine ((Grado.cte (w:=fun _ : Pto => 0) (fijaAltura (facFija k))).por filtroAltura
        (((alturaCuadro A).pot filtroAltura k).por filtroAltura
          ((alturaFija (gradoKap (M:=M) fijas filtroFijas (fun _ _ => mem_fijas _) m)).por filtroAltura
            (c:=0) (d:=0) (Grado.suma _ _ fun n _ => ?_)))).menor filtroAltura (by simp)
      have t := (Grado.cte (w:=fun _ : Pto => 0) (fijaAltura (facFija n))).por filtroAltura
        (hV.pot filtroAltura n)
      exact t.menor filtroAltura (by simp)
    by_contra hn
    rw [← gaussEscala] at hn
    have := gaussEn filtroAltura (alturaEntrada A) h1 a g hn
    omega
  have e1 : leeL (∑ k ∈ range (A.N+1), fac k * gauss (Q0 A) (cuadro A ^ k * (kap M m *
      ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n))) a g =
      leeL (gauss (Q0 A) (ex fac B (cuadro A) * (kap M m * ex fac B (vertices M B)))) a g := by
    have e : gauss (Q0 A) (ex fac B (cuadro A) * (kap M m * ex fac B (vertices M B))) =
        ∑ k ∈ range (B+1), fac k * gauss (Q0 A) (cuadro A ^ k * (kap M m * ex fac B (vertices M B))) := by
      conv_lhs => rw [ex,sum_mul,gaussSuma]
      exact sum_congr rfl fun k _ => by rw [mul_assoc,gaussEscala]
    rw [e,leeLSuma,leeLSuma]
    have q (T : ℕ) (hT : a ≤ T) := sum_subset (range_subset.mpr (Nat.succ_le_succ hT))
      (f:=fun k => leeL (fac k * gauss (Q0 A) (cuadro A ^ k * (kap M m *
        ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n))) a g)
      fun k _ hk => hz k (by have := mt mem_range.mpr hk; omega)
    exact (q _ ha).symm.trans (q B (by omega))
  rw [e1]
  let I := fibrasFila U L
  let S := ∑ e ∈ I, MvPolynomial.C (zeta (mu r A.N x e)) * ∏ i ∈ e, (1 + yS (ν i))
  let c : MvPolynomial Pto DosL := MvPolynomial.C (zeta (-∑ e ∈ I, mu r A.N x e))
  have eT : cuadro A + ordinarios M = c + S := by
    rw [abreAtomos A hr,restaUno]
    simp only [c,S,map_neg,map_sum,I]
  have gc : Grado coste pw 1 c := by
    have h : zeta (-∑ e ∈ I, mu r A.N x e) ∈ coste 5 := by
      rw [map_neg,map_sum]
      refine (coste 5).neg_mem (AddSubgroup.sum_mem _ fun e _ => ?_)
      unfold mu
      rw [← subeSerie (range A.N) _ (fun k => k+1)]
      exact serieOrden (by norm_num) _ _ _ _
    exact (Grado.cte h).menor filtroCoste (by norm_num)
  have gS : Grado coste pw 1 S := by
    have h := (gC.mas gO).resta gc
    rwa [eT,add_sub_cancel_left] at h
  have law := fun {F G : MvPolynomial Pto DosL} => exSuma (w:=pw) (F:=F) (G:=G) filtroCoste facCoste
    facPaso B
  have h1 := law gC (gO.mas gN)
  have h2 := law (gC.mas gO) gN
  have h3 := law gc gS
  rw [← eT] at h3
  have h4 := ((gK.por filtroCoste (h1.resta h2)).resta (((gK.por filtroCoste
    (exGrado filtroCoste facCoste B gN)).por filtroCoste h3).menor filtroCoste (by simp)))
  refine igualAlto A (c:=0+((B:ℤ)+1)) ?_ (by omega)
  rw [parteVertices]
  refine (congrArg (Grado coste pw _) ?_).mp h4
  rw [← add_assoc]
  exact reuneTres _ _ _ _ _ _ _ _

/-! ## Suma por palabras y entrega -/

theorem facZeta (n : ℕ) : fac n = zeta (PowerSeries.C ℂ ((n.factorial:ℂ)⁻¹)) := by
  rw [fac,numC]
  exact (PowerSeries.map_C (HahnSeries.C : ℂ →+* Lau) _).symm

theorem exZeta (B : ℕ) (X : Sz) :
    ex fac B (MvPolynomial.C (zeta X) : MvPolynomial Pto DosL) = MvPolynomial.C (zeta (expo B X)) := by
  unfold ex expo
  rw [map_sum,map_sum]
  exact sum_congr rfl fun n _ => by rw [map_mul,map_mul,map_pow,map_pow,facZeta]

theorem potPalabras {Q S : Type} [CommRing Q] [CommRing S] (q : Q →+* S) (I : Finset (Finset ℕ))
    (m : Finset ℕ → Q) (Z : Finset ℕ → S) (j : ℕ) : (∑ e ∈ I, q (m e) * Z e)^j =
      ∑ f : Fin j → ↥I, q (∏ k, m (f k).1) * ∏ k, Z (f k).1 := by
  rw [← sum_coe_sort I (fun e => q (m e) * Z e),Fintype.sum_pow]
  exact sum_congr rfl fun f _ => by rw [prod_mul_distrib,map_prod]

/-- El funcional, desarrollado en palabras de átomos. -/
theorem porPalabras (m : Bool) (B : ℕ) (I : Finset (Finset ℕ)) (D : Sz) (y : Finset ℕ → Sz) (a : ℕ) (g : ℤ) :
    leeL (gauss (Q0 A) (kap M m * ex fac B (nudosM M B) * (MvPolynomial.C (zeta D) *
      ex fac B (∑ e ∈ I, MvPolynomial.C (zeta (y e)) * ∏ i ∈ e, (1 + yS (ν i)))))) a g =
    ∑ j ∈ range (B+1), (j.factorial:ℂ)⁻¹ * ∑ f : Fin j → ↥I,
      PowerSeries.coeff ℂ a ((∏ k, y (f k).1) * D) * leeL (psi A ν m B (pal fun k => (f k).1)) 0 g := by
  have e : kap M m * ex fac B (nudosM M B) * (MvPolynomial.C (zeta D) *
      ex fac B (∑ e ∈ I, MvPolynomial.C (zeta (y e)) * ∏ i ∈ e, (1 + yS (ν i)))) =
      ∑ j ∈ range (B+1), ∑ f : Fin j → ↥I, MvPolynomial.C
        (zeta (PowerSeries.C ℂ ((j.factorial:ℂ)⁻¹) * ((∏ k, y (f k).1) * D))) *
          (kap M m * ex fac B (nudosM M B) *
            ((pal fun k => (f k).1).map fun i => 1 + yS (ν i)).prod) := by
    conv_lhs => rw [ex.eq_def fac B (∑ e ∈ I, _),mul_sum,mul_sum]
    refine sum_congr rfl fun j _ => ?_
    have h := potPalabras ((MvPolynomial.C (σ:=Pto)).comp zeta) I y (fun e => ∏ i ∈ e, (1 + yS (ν i))) j
    simp only [RingHom.comp_apply] at h
    rw [h,mul_sum,mul_sum,mul_sum]
    refine sum_congr rfl fun f _ => ?_
    rw [productoPal,facZeta]
    simp only [map_mul]
    ring
  rw [e,gaussSuma,leeLSuma]
  refine sum_congr rfl fun j _ => ?_
  rw [gaussSuma,leeLSuma,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [gaussEscala]
  refine (leeZeta _ (psiFija A m B _) a g).trans ?_
  rw [PowerSeries.coeff_C_mul,mul_assoc]

theorem fisicaM (hN : LeyNudos) (hr : Realiza A U L R C x r ν) (m : Bool) {a : ℕ} (ha : a ≤ A.N)
    (g B : ℕ) (hB : 5*a+2*g+2 ≤ B) :
    ReinasC2Pesos.Formula.masa (ReinasC2Pesos.Comun.tabla U L R x r) m a g = (s:ℂ)^g *
      leeL (∑ k ∈ range (A.N+1), fac k * gauss (Q0 A) (cuadro A ^ k * (kap M m *
        ∑ n ∈ range (B+1), MvPolynomial.C (fac n) * vertices M B ^ n))) a g := by
  let I := fibrasFila U L
  let y := mu r A.N x
  let D := expo B (-∑ e ∈ I, y e)
  let G : Atomos → ℂ := fun Y => phi L R m g (usos Y id) * PowerSeries.coeff ℂ a ((∏ e ∈ Y, y e) * D)
  have hX {P : Sz} {j : ℕ} (h : (PowerSeries.X:Sz)^j ∣ P) (hj : a < j) :
      PowerSeries.coeff ℂ a (P * D) = 0 :=
    PowerSeries.X_pow_dvd_iff.mp (h.mul_right D) a hj
  have hG {Y : Atomos} (hY : a < Y.card) : G Y = 0 := by
    have h : (PowerSeries.X:Sz)^Y.card ∣ ∏ e ∈ Y, y e := by
      rw [← prod_const]; exact prod_dvd_prod_of_dvd _ _ fun e _ => muDivide e
    simp only [G,hX h hY,mul_zero]
  have izq : ReinasC2Pesos.Formula.masa (ReinasC2Pesos.Comun.tabla U L R x r) m a g =
      ∑ Y ∈ I.powerset, G Y := by
    rw [masaSuma hr.fondo hr.regular]
    refine sum_congr rfl fun Y hY => ?_
    have hY := mem_powerset.mp hY
    rw [piezaMu hr.regular hr.fuera hY ha (show a ≤ B by omega)]
    simp only [G,phi,usosFisicos hr.fondo hY,totalUsos]
    rfl
  have cortes (T : ℕ) (hT : a ≤ T ∨ I.card ≤ T) : ∑ j ∈ range (T+1), ∑ Y ∈ I.powersetCard j, G Y =
      ∑ j ∈ range (a+1), ∑ Y ∈ I.powersetCard j, G Y := by
    have q (V W : ℕ) (hW : V ≤ W) (h : a ≤ V ∨ I.card ≤ V) :
        ∑ j ∈ range (V+1), ∑ Y ∈ I.powersetCard j, G Y =
          ∑ j ∈ range (W+1), ∑ Y ∈ I.powersetCard j, G Y := by
      refine sum_subset (range_subset.mpr (Nat.succ_le_succ hW)) fun j _ hj => ?_
      have hj : V < j := by have := mt mem_range.mpr hj; omega
      rcases h with h|h
      · exact sum_eq_zero fun Y hY => hG (by rw [(mem_powersetCard.mp hY).2]; omega)
      · rw [powersetCard_eq_empty.mpr (by omega),sum_empty]
    exact (q T (T+a) (by omega) hT).trans (q a (T+a) (by omega) (Or.inl le_rfl)).symm
  rw [izq,sum_powerset,cortes _ (Or.inr le_rfl),← cortes B (Or.inl (by omega)),abreSerie A hr m ha g B hB,
    exZeta,porPalabras,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  have hd := desordenaEtiquetas I L id y (fun P => PowerSeries.coeff ℂ a (P * D)) (phi L R m g)
    (fun e he => (mem_filter.mp he).2) (fun e he => hr.noVacio e (mem_filter.mp he).1)
    (fun v h => if_neg h) j
  have hne : (j.factorial:ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  rw [mul_left_comm]
  apply mul_left_cancel₀ hne
  rw [← mul_assoc,mul_inv_cancel₀ hne,one_mul,← hd,mul_sum]
  refine sum_congr rfl fun f _ => ?_
  rw [mul_left_comm]
  by_cases hj : j ≤ a
  · rw [leePalabra A hN hr m f g B (by omega),mul_comm]
    rfl
  · have h : (PowerSeries.X:Sz)^j ∣ ∏ k, y (f k).1 := by
      have h' : (PowerSeries.X:Sz)^j = ∏ _k : Fin j, PowerSeries.X := by simp
      rw [h']; exact prod_dvd_prod_of_dvd _ _ fun k _ => muDivide _
    rw [hX h (by omega),zero_mul,mul_zero]

end Enlace

/-- Entrega: la ley física, a partir de la identidad local de los nudos. -/
theorem entrega : LeyNudos → LeyFisica := by
  intro hN s K M A U L R C x r ν hr a ha g B hB
  refine ⟨?_,?_⟩
  · have h := fisicaM A hN hr false ha g B hB
    simp only [kap,Bool.false_eq_true,if_false,one_mul] at h
    exact h
  · exact fisicaM A hN hr true ha g B hB

end
end FilasR6.Fis

#print axioms FilasR6.Fis.entrega
