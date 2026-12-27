import ReinasLlegadaSeis.MasasComunes

/-!
# Extremos de la cara, parte A: invariancia de los lazos y bloque de una matriz

* `ecAmplia`: añadir a un tablero líneas inertes (sin campo y sin casillas con masa) no cambia ningún diagrama.
  Un nudo tiene al menos tres puertos, luego alguno no va a la marca y su par se anula.
* `ecRenombra`: sin casillas, los diagramas sólo ven las líneas de los ejes y se pueden cambiar sus nombres.
* `ecSumas`: la igualdad de los diagramas válidos pasa a las sumas de contracción.
* `ecBloque`: una matriz con filas y columnas de la identidad fuera de un bloque hereda de él su determinante
  y su inversa.
-/

namespace ReinasLlegadaSeis
open Finset ReinasRamas.Extremos
open ReinasUnica ReinasComponentes
open ReinasExtraccion (Linea)
open ReinasCoste (Tablero Diagrama Puerto Fam idx v_ident v_par v_puertos sitio_mem nudo_mem marca_mem
  orden_inj)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

/-! ## Líneas inertes -/

/-- El mismo tablero con otras líneas libres. -/
def ecConLineas (T : Tablero) (P : Fam → Finset ℤ) : Tablero := {T with lineas := P}

variable {T T' : Tablero} {G : Diagrama} {P : Fam → Finset ℤ}

/-- Un nudo tiene un puerto que no va a la marca. -/
theorem ecPuertoLibre (hv : G.Valido) (i : Fin G.m) :
    ∃ t, Puerto.nudo i t ∈ G.Puertos ∧ G.par (.nudo i t) ≠ .marca := by
  have h3 := v_puertos hv i.isLt
  have h0 : Puerto.nudo i 0 ∈ G.Puertos := (nudo_mem G i 0).mpr ⟨i.isLt,by omega⟩
  have h1 : Puerto.nudo i 1 ∈ G.Puertos := (nudo_mem G i 1).mpr ⟨i.isLt,by omega⟩
  by_cases h : G.par (.nudo i 0) = .marca
  · refine ⟨1,h1,fun h' => ?_⟩
    have e := (v_par hv h0).2.1.symm.trans ((congrArg G.par (h.trans h'.symm)).trans (v_par hv h1).2.1)
    simp at e
  · exact ⟨0,h0,h⟩

/-- Un puerto de nudo en una línea inerte anula el diagrama, término a término. -/
theorem ecNudoInerte (hv : G.Valido)
    (hd : ∀ l k : Linea, l.2 ∈ P l.1 → l.2 ∉ T.lineas l.1 → T.d l k = 0 ∧ T.d k l = 0)
    (hx : ∀ F i j, idx F (i:Fin T.n).val (j:Fin T.n).val ∈ P F → idx F i.val j.val ∉ T.lineas F → T.x i j = 0)
    (pos : Fin G.q → Fin T.n × Fin T.n) (lam : Fin G.m → ℤ) (mu : ℤ) (i : Fin G.m)
    (h1 : lam i ∈ P (G.fam i)) (h2 : lam i ∉ T.lineas (G.fam i)) :
    (∏ k, T.x (pos k).1 (pos k).2) = 0 ∨ ∏ v ∈ G.primeros, G.entrada T pos lam mu v = 0 := by
  obtain ⟨t,hp,hm⟩ := ecPuertoLibre hv i
  obtain ⟨hp',hpp,hne,htt⟩ := v_par hv hp
  let v := Puerto.nudo i t
  have hl : G.lineaP T pos lam mu v = (G.fam i,lam i) := by
    simp only [v,ReinasCoste.Diagrama.lineaP,dif_pos i.isLt,Fin.eta]
  have cierra (h : (∏ k, T.x (pos k).1 (pos k).2) = 0 ∨
      G.entrada T pos lam mu v = 0 ∧ G.entrada T pos lam mu (G.par v) = 0) :
      (∏ k, T.x (pos k).1 (pos k).2) = 0 ∨ ∏ v ∈ G.primeros, G.entrada T pos lam mu v = 0 := by
    rcases h with h|⟨ha,hb⟩
    · exact .inl h
    right
    by_cases ho : v.orden < (G.par v).orden
    · exact prod_eq_zero (mem_filter.mpr ⟨hp,ho⟩) ha
    · have h' : (G.par v).orden < (G.par (G.par v)).orden := by
        rw [show G.par (G.par v) = v from hpp]
        have : v.orden ≠ (G.par v).orden := fun he => hne (orden_inj he).symm
        omega
      exact prod_eq_zero (mem_filter.mpr ⟨hp',h'⟩) hb
  apply cierra
  have hdd (k : Linea) := hd (G.fam i,lam i) k h1 h2
  cases ht : G.tipo v with
  | campo =>
    right
    constructor
    · unfold ReinasCoste.Diagrama.entrada
      rw [ht,hl]
      cases v.esNudo <;> cases (G.par v).esNudo <;> simp only [(hdd _).1,(hdd _).2,neg_zero]
    · unfold ReinasCoste.Diagrama.entrada
      rw [htt.trans ht,hpp,hl]
      cases v.esNudo <;> cases (G.par v).esNudo <;> simp only [(hdd _).1,(hdd _).2,neg_zero]
  | identidad =>
    obtain ⟨hf,hh⟩ := v_ident hv hp ht
    cases h' : G.par v with
    | nudo a b => exact (hh ⟨rfl,by rw [show G.par (.nudo i t) = _ from h']; rfl⟩).elim
    | marca => exact (hm h').elim
    | sitio a F =>
      have ha : a < G.q := by
        have := hp'
        rw [show G.par (.nudo i t) = _ from h',sitio_mem] at this
        exact this.1
      have hF : F = G.fam i := by
        rw [show G.par (.nudo i t) = _ from h'] at hf
        exact hf
      have hl' : G.lineaP T pos lam mu (.sitio a F) =
          (F,idx F (pos ⟨a,ha⟩).1.val (pos ⟨a,ha⟩).2.val) := by
        simp only [ReinasCoste.Diagrama.lineaP,dif_pos ha,ReinasCoste.Tablero.linea]
      by_cases he : idx F (pos ⟨a,ha⟩).1.val (pos ⟨a,ha⟩).2.val = lam i
      · left
        refine prod_eq_zero (mem_univ (⟨a,ha⟩ : Fin G.q)) (hx F _ _ ?_ ?_)
        · rw [he,hF]; exact h1
        · rw [he,hF]; exact h2
      · right
        have hn : (G.fam i,lam i) ≠ (F,idx F (pos ⟨a,ha⟩).1.val (pos ⟨a,ha⟩).2.val) :=
          fun h => he (congrArg Prod.snd h).symm
        constructor
        · unfold ReinasCoste.Diagrama.entrada
          rw [ht,hl,h',hl']
          simp [v,Puerto.esNudo,ReinasCoste.delta,hn]
        · unfold ReinasCoste.Diagrama.entrada
          rw [show G.tipo (.sitio a F) = .identidad by rw [← h']; exact htt.trans ht,
            show G.par (.sitio a F) = v by rw [← h']; exact hpp,hl,hl']
          simp [v,Puerto.esNudo,ReinasCoste.delta,hn.symm]

/-- Añadir líneas inertes fuera de los ejes no cambia el valor de un diagrama válido. -/
theorem ecAmplia (hs : ∀ F, T.lineas F ⊆ P F) (he : ∀ F, eje F → P F = T.lineas F)
    (hd : ∀ l k : Linea, l.2 ∈ P l.1 → l.2 ∉ T.lineas l.1 → T.d l k = 0 ∧ T.d k l = 0)
    (hx : ∀ F i j, idx F (i:Fin T.n).val (j:Fin T.n).val ∈ P F → idx F i.val j.val ∉ T.lineas F → T.x i j = 0)
    (hv : G.Valido) : ReinasCoste.valor (ecConLineas T P) G = ReinasCoste.valor T G := by
  have hm : G.lineasMarca (ecConLineas T P) = G.lineasMarca T := by
    unfold ReinasCoste.Diagrama.lineasMarca
    cases h : G.marca with
    | none => rfl
    | some F => exact he F (hv.2.2.2.2.1 F h)
  unfold ReinasCoste.valor
  rw [hm]
  congr 1
  refine sum_congr rfl fun pos _ => ?_
  symm
  refine sum_subset (Fintype.piFinset_subset _ _ fun i => hs (G.fam i)) ?_
  intro lam hl hn
  have hl' := Fintype.mem_piFinset.mp hl
  obtain ⟨i,hi⟩ := not_forall.mp (mt Fintype.mem_piFinset.mpr hn)
  refine sum_eq_zero fun mu _ => ?_
  rcases ecNudoInerte hv hd hx pos lam mu i (hl' i) hi with h|h
  · exact mul_eq_zero_of_left (mul_eq_zero_of_left (mul_eq_zero_of_left h _) _) _
  · exact mul_eq_zero_of_right _ h

/-! ## Cambio de nombre de las líneas, sin casillas -/

/-- Tablero sin casillas y con el campo nulo fuera de los ejes. -/
structure EcLlano (T : Tablero) : Prop where
  sitioCero : ∀ i k, T.x i k = 0
  campo : ∀ l k : Linea, l.2 ∈ T.lineas l.1 → k.2 ∈ T.lineas k.1 → ¬ (eje l.1 ∧ eje k.1) → T.d l k = 0

theorem ecEntradaNula (H : EcLlano T) (hv : G.Valido) (hq : G.q = 0) (pos : Fin G.q → Fin T.n × Fin T.n)
    {lam : Fin G.m → ℤ} {mu : ℤ} (hl : ∀ i : Fin G.m, lam i ∈ T.lineas (G.fam i))
    (hm : mu ∈ G.lineasMarca T) {v : Puerto} (hp : v ∈ G.Puertos) (ht : G.tipo v = .campo)
    (hn : ¬ eje (G.famP v) ∨ ¬ eje (G.famP (G.par v))) : G.entrada T pos lam mu v = 0 := by
  obtain ⟨hf,ha⟩ := lineaViva hq pos hl hm hp
  obtain ⟨hg,hb⟩ := lineaViva hq pos hl hm (v_par hv hp).1
  have he : ¬ (eje (G.lineaP T pos lam mu v).1 ∧ eje (G.lineaP T pos lam mu (G.par v)).1) := by
    rw [hf,hg]
    exact fun h => hn.elim (fun hn => hn h.1) (fun hn => hn h.2)
  unfold ReinasCoste.Diagrama.entrada
  rw [ht]
  cases v.esNudo <;> cases (G.par v).esNudo <;>
    simp only [H.campo _ _ ha hb he,H.campo _ _ hb ha (fun h => he h.symm),neg_zero]

theorem ecValorNulo (H : EcLlano T) (hv : G.Valido) (hq : G.q = 0) (i : Fin G.m) (hn : ¬ eje (G.fam i)) :
    ReinasCoste.valor T G = 0 := by
  obtain ⟨t,hp,hm⟩ := ecPuertoLibre hv i
  let v := Puerto.nudo i t
  obtain ⟨hp',hpp,hne,htt⟩ := v_par hv hp
  have ht : G.tipo v = .campo := by
    cases h : G.tipo v with
    | campo => rfl
    | identidad =>
      obtain ⟨_,hh⟩ := v_ident hv hp h
      cases h' : G.par v with
      | nudo a b => exact (hh ⟨rfl,by rw [show G.par (.nudo i t) = _ from h']; rfl⟩).elim
      | sitio a F =>
        rw [show G.par (.nudo i t) = _ from h',sitio_mem,hq] at hp'
        exact (Nat.not_lt_zero _ hp'.1).elim
      | marca => exact (hm h').elim
  unfold ReinasCoste.valor
  refine mul_eq_zero_of_right _ (sum_eq_zero fun pos _ => sum_eq_zero fun lam hl =>
    sum_eq_zero fun mu hm => mul_eq_zero_of_right _ ?_)
  have hl' := Fintype.mem_piFinset.mp hl
  by_cases h : v.orden < (G.par v).orden
  · exact prod_eq_zero (mem_filter.mpr ⟨hp,h⟩) (ecEntradaNula H hv hq pos hl' hm hp ht (.inl hn))
  · have h' : (G.par v).orden < (G.par (G.par v)).orden := by
      rw [show G.par (G.par v) = v from hpp]
      have : v.orden ≠ (G.par v).orden := fun he => hne (orden_inj he).symm
      omega
    exact prod_eq_zero (mem_filter.mpr ⟨hp',h'⟩)
      (ecEntradaNula H hv hq pos hl' hm hp' (htt.trans ht) (.inr (by rw [hpp]; exact hn)))

theorem ecMoverEntrada (e : Cambio T T')
    (hc : ∀ l k : Linea, eje l.1 → eje k.1 → l.2 ∈ T.lineas l.1 → k.2 ∈ T.lineas k.1 →
      T.d l k = T'.d (mover e l) (mover e k))
    (hv : G.Valido) (hq : G.q = 0) (hn : ∀ i : Fin G.m, eje (G.fam i))
    (pos : Fin G.q → Fin T.n × Fin T.n) (pos' : Fin G.q → Fin T'.n × Fin T'.n)
    {lam : Fin G.m → ℤ} {mu : ℤ} (hl : ∀ i : Fin G.m, lam i ∈ T.lineas (G.fam i))
    (hm : mu ∈ G.lineasMarca T) {v : Puerto} (hp : v ∈ G.Puertos) :
    G.entrada T pos lam mu v = G.entrada T' pos' (moverL e.f G lam) (moverM e.f G mu) v := by
  have he {u : Puerto} (hu : u ∈ G.Puertos) : eje (G.famP u) := by
    cases u with
    | sitio i F => exact (Nat.not_lt_zero i (hq ▸ ((sitio_mem G i F).mp hu).1)).elim
    | nudo i k => exact hn ⟨i,((nudo_mem G i k).mp hu).1⟩
    | marca => exact marcaEje hv hu
  have hp' := (v_par hv hp).1
  obtain ⟨hf,ha⟩ := lineaViva hq pos hl hm hp
  obtain ⟨hg,hb⟩ := lineaViva hq pos hl hm hp'
  have hu : eje (G.lineaP T pos lam mu v).1 := hf.symm ▸ he hp
  have hu' : eje (G.lineaP T pos lam mu (G.par v)).1 := hg.symm ▸ he hp'
  unfold ReinasCoste.Diagrama.entrada
  rw [moverLinea e hq pos pos' lam mu hp,moverLinea e hq pos pos' lam mu hp']
  cases G.tipo v <;> cases v.esNudo <;> cases (G.par v).esNudo <;>
    simp only [moverDelta e hu hu' ha hb,hc _ _ hu hu' ha hb,hc _ _ hu' hu hb ha]

/-- Sin casillas, los diagramas dependen sólo de las líneas de los ejes, salvo sus nombres. -/
theorem ecRenombra (H : EcLlano T) (H' : EcLlano T') (hs : T.s = T'.s) (e : Cambio T T')
    (hc : ∀ l k : Linea, eje l.1 → eje k.1 → l.2 ∈ T.lineas l.1 → k.2 ∈ T.lineas k.1 →
      T.d l k = T'.d (mover e l) (mover e k)) (hv : G.Valido) :
    ReinasCoste.valor T G = ReinasCoste.valor T' G := by
  have nulo {T : Tablero} (H : EcLlano T) (hp : 0 < G.q) : ReinasCoste.valor T G = 0 := by
    have hx (pos : Fin G.q → Fin T.n × Fin T.n) : (∏ i, T.x (pos i).1 (pos i).2) = 0 :=
      prod_eq_zero (mem_univ (⟨0,hp⟩ : Fin G.q)) (H.sitioCero _ _)
    simp only [ReinasCoste.valor,hx,zero_mul,sum_const_zero,mul_zero]
  rcases Nat.eq_zero_or_pos G.q with hq|hp
  · by_cases hn : ∀ i : Fin G.m, eje (G.fam i)
    · haveI : IsEmpty (Fin G.q) := ⟨fun i => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt hq)⟩
      unfold ReinasCoste.valor
      rw [Fintype.sum_unique,Fintype.sum_unique]
      congr 1
      refine sum_bij' (fun lam _ => moverL e.f G lam) (fun lam _ => moverL e.g G lam)
        (fun l h => (mueveNudos hn _ _ e.va l h).1) (fun l h => (mueveNudos hn _ _ e.vuelve l h).1)
        (fun l h => (mueveNudos hn _ _ e.va l h).2) (fun l h => (mueveNudos hn _ _ e.vuelve l h).2) ?_
      intro lam hl
      refine sum_bij' (fun mu _ => moverM e.f G mu) (fun mu _ => moverM e.g G mu)
        (fun m h => (mueveMarca hv _ _ e.va m h).1) (fun m h => (mueveMarca hv _ _ e.vuelve m h).1)
        (fun m h => (mueveMarca hv _ _ e.va m h).2) (fun m h => (mueveMarca hv _ _ e.vuelve m h).2) ?_
      intro mu hm
      simp only [Fintype.prod_empty,ReinasCoste.Diagrama.pesoMarca,hs]
      congr 1
      exact prod_congr rfl fun v hp =>
        ecMoverEntrada e hc hv hq hn _ _ (Fintype.mem_piFinset.mp hl) hm (mem_filter.mp hp).1
    · obtain ⟨i,hi⟩ := not_forall.mp hn
      rw [ecValorNulo H hv hq i hi,ecValorNulo H' hv hq i hi]
  · rw [nulo H hp,nulo H' hp]

/-- Las sumas de contracción sólo dependen del valor de los diagramas válidos. -/
theorem ecSumas (h : ∀ G : Diagrama, G.Valido → ReinasCoste.valor T G = ReinasCoste.valor T' G) (j : ℕ) :
    ReinasCoste.B j T = ReinasCoste.B j T' := by
  have hu (j : ℕ) : ReinasCoste.U j T = ReinasCoste.U j T' := tsum_congr fun D => h _ D.2.1
  have hw (j : ℕ) : ReinasCoste.V j T = ReinasCoste.V j T' := tsum_congr fun D => h _ D.2.1
  unfold ReinasCoste.B
  simp only [hu,hw]

/-! ## Bloque de una matriz -/

theorem ecBloque {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : ι → κ)
    (he : Function.Injective e) (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (h1 : ∀ i j, B (e i) (e j) = A i j)
    (h2 : ∀ k, (∀ i, e i ≠ k) → ∀ l, B k l = (if k = l then 1 else 0) ∧ B l k = if l = k then 1 else 0) :
    B.det = A.det ∧ (A.det ≠ 0 → (∀ i j, B⁻¹ (e i) (e j) = A⁻¹ i j) ∧
      ∀ k, (∀ i, e i ≠ k) → ∀ l, B⁻¹ k l = (if k = l then 1 else 0) ∧ B⁻¹ l k = if l = k then 1 else 0) := by
  let N := {k // ¬ ∃ i, e i = k}
  let g : ι ⊕ N → κ := Sum.elim e Subtype.val
  have hg : Function.Bijective g := by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg _ (he h)
      · exact (j.2 ⟨i,h⟩).elim
      · exact (i.2 ⟨j,h.symm⟩).elim
      · exact congrArg _ (Subtype.ext h)
    · intro k
      by_cases h : ∃ i, e i = k
      · exact ⟨.inl h.choose,h.choose_spec⟩
      · exact ⟨.inr ⟨k,h⟩,rfl⟩
  let σ := Equiv.ofBijective g hg
  have hN (k : N) (i) : e i ≠ k.1 := fun h => k.2 ⟨i,h⟩
  have hB : B.submatrix σ σ = Matrix.fromBlocks A 0 0 1 := by
    apply Matrix.ext
    rintro (i|i) (j|j)
    · exact h1 i j
    · exact ((h2 j.1 (hN j) (e i)).2).trans (if_neg (hN j i))
    · exact ((h2 i.1 (hN i) (e j)).1).trans (if_neg (hN i j).symm)
    · refine ((h2 i.1 (hN i) j.1).1).trans ?_
      rw [Matrix.fromBlocks_apply₂₂,Matrix.one_apply]
      exact if_congr Subtype.ext_iff.symm rfl rfl
  have hd : B.det = A.det := by
    rw [← Matrix.det_submatrix_equiv_self σ,hB,Matrix.det_fromBlocks_zero₂₁,Matrix.det_one,mul_one]
  refine ⟨hd,fun hA => ?_⟩
  have hi : B⁻¹.submatrix σ σ = Matrix.fromBlocks A⁻¹ 0 0 1 := by
    rw [← Matrix.inv_submatrix_equiv,hB]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.fromBlocks_multiply]
    simp [Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hA)]
  refine ⟨fun i j => congrFun (congrFun hi (.inl i)) (.inl j),?_⟩
  intro k hk l
  have hk' : ¬ ∃ i, e i = k := fun ⟨i,h⟩ => hk i h
  obtain ⟨m,rfl⟩ := σ.surjective l
  have ha := congrFun (congrFun hi (.inr ⟨k,hk'⟩)) m
  have hb := congrFun (congrFun hi m) (.inr ⟨k,hk'⟩)
  change B⁻¹ k (σ m) = _ at ha
  change B⁻¹ (σ m) k = _ at hb
  rw [ha,hb]
  rcases m with i|m
  · exact ⟨(if_neg (hk i).symm).symm,(if_neg (hk i)).symm⟩
  · rw [Matrix.fromBlocks_apply₂₂,Matrix.fromBlocks_apply₂₂,Matrix.one_apply,Matrix.one_apply]
    exact ⟨if_congr Subtype.ext_iff rfl rfl,if_congr Subtype.ext_iff rfl rfl⟩

end
end ReinasLlegadaSeis
