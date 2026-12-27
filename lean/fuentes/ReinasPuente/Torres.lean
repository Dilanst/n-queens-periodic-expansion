import ReinasConjunto.CierreC2Meta
import ReinasCoste.Red
import ReinasCoste.Cota
import ReinasCoste.FilasA

namespace ReinasPuente
open ReinasConjunto ReinasCoste ReinasCoste.Diagrama Finset
open scoped Classical
noncomputable section
set_option maxHeartbeats 3600000
set_option maxRecDepth 3000

namespace Fondo
variable {D : Diagrama} {n : ℕ}

def Ax (F : Fam) : Prop := F = .R ∨ F = .C

def peso (D : Diagrama) (p : Puerto) : ℝ :=
  if D.tipo p = .campo then
    (if p.esNudo = (D.par p).esNudo then (1:ℝ) else -1) *
      campoTorres 1 (D.famP p, 0) (D.famP (D.par p), 0)
  else 1

def coef (D : Diagrama) : ℝ := ∏ p ∈ D.primeros, peso D p

theorem marcaAx (hv : D.Valido) (hf : D.marca.isSome) : Ax (D.famP .marca) := by
  cases h : D.marca with
  | none => simp [h] at hf
  | some F => simpa [famP, h, Ax] using hv.2.2.2.2.1 F h

theorem sinSitio (hq : D.q = 0) {p : Puerto} (hp : p ∈ D.Puertos)
    (he : p.esNudo = false) : p = .marca := by
  cases p with
  | sitio i F => have := ((sitio_mem D i F).mp hp).1; omega
  | nudo i u => contradiction
  | marca => rfl

theorem hayMarca (hv : D.Valido) (hq : D.q = 0) {p : Puerto}
    (hp : p ∈ D.Puertos) (ht : D.tipo p = .identidad) :
    p = .marca ∨ D.par p = .marca := by
  have h := (v_ident hv hp ht).2
  by_cases he : p.esNudo = false
  · exact .inl (sinSitio hq hp he)
  · right
    apply sinSitio hq (v_par hv hp).1
    cases h1 : p.esNudo <;> cases h2 : (D.par p).esNudo <;> simp_all

theorem esAxial (hv : D.Valido) (hq : D.q = 0) (hc : coef D ≠ 0) (i : Fin D.m) :
    Ax (D.fam i) := by
  let p := Puerto.nudo i 0
  have hp : p ∈ D.Puertos := (nudo_mem D _ _).mpr ⟨i.isLt, lt_of_lt_of_le
    (by decide : 0 < (3:ℕ)) (v_puertos hv i.isLt)⟩
  change Ax (D.famP p)
  obtain ⟨hq',hqq,hne,ht⟩ := v_par hv hp
  cases e : D.tipo p with
  | identidad =>
    have hm := (hayMarca hv hq hp e).resolve_left (by simp [p])
    rw [← (v_ident hv hp e).1, hm]
    exact marcaAx hv ((marca_mem D).mp (hm ▸ hq'))
  | campo =>
    by_contra no
    unfold Ax at no
    apply hc
    have hn : p.orden ≠ (D.par p).orden := fun h => hne (orden_inj h).symm
    rcases Nat.lt_or_gt_of_ne hn with h | h
    · apply prod_eq_zero (s := D.primeros) (f := peso D)
        (show p ∈ D.primeros from mem_filter.mpr ⟨hp,h⟩)
      simp only [peso, campoTorres, e, if_true, no, false_and, if_false, mul_zero]
    · apply prod_eq_zero (s := D.primeros) (f := peso D)
        (show D.par p ∈ D.primeros from mem_filter.mpr ⟨hq', by rw [hqq]; exact h⟩)
      simp only [peso, campoTorres, ht, e, hqq, if_true, no, and_false, if_false, mul_zero]

theorem lineaPrimera (T : Tablero) (pos : Fin D.q → Fin T.n × Fin T.n)
    (lam : Fin D.m → ℤ) (mu : ℤ) (p : Puerto) :
    (D.lineaP T pos lam mu p).1 = D.famP p := by
  cases p <;> simp only [lineaP, famP, Tablero.linea] <;> split <;> rfl

theorem marcaId (hv : D.Valido) (hq : D.q = 0) (T : Tablero)
    (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (hm : ct_M D T pos lam mu) {p : Puerto} (hp : p ∈ D.Puertos)
    (ht : D.tipo p = .identidad) : D.entrada T pos lam mu p = 1 := by
  obtain ⟨hp',hpar,hne,hdt⟩ := v_par hv hp
  have both := hayMarca hv hq hp ht
  have hs : D.lineaP T pos lam mu p = D.lineaP T pos lam mu (D.par p) := by
    apply Prod.ext
    · rw [lineaPrimera, lineaPrimera, (v_ident hv hp ht).1]
    · rcases both with e | e
      · subst p
        exact (hm ((marca_mem D).mp hp) ht).symm
      · have ht' : D.tipo .marca = .identidad := by rw [← e, hdt, ht]
        have h1 : D.par .marca = p := by rw [← e,hpar]
        have he := hm ((marca_mem D).mp (e ▸ hp')) ht'
        rw [h1] at he
        rw [e]
        exact he
  have ne : ¬ (p.esNudo = false ∧ (D.par p).esNudo = false) := by
    rintro ⟨a,b⟩
    exact hne ((sinSitio hq hp' b).trans (sinSitio hq hp a).symm)
  have n2 := (v_ident hv hp ht).2
  unfold entrada
  rw [ht]
  cases a : p.esNudo <;> cases b : (D.par p).esNudo <;>
    simp [delta, hs, a, b] at ne n2 ⊢

theorem escalaCampo (_hn : 0 < n) (l l' : Fam × ℤ) :
    campoTorres n l l' = campoTorres 1 (l.1,0) (l'.1,0) / (n:ℝ) ∧
    campoTorres n l' l = campoTorres 1 (l.1,0) (l'.1,0) / (n:ℝ) := by
  unfold campoTorres
  dsimp only
  have hs : ((l'.1 = Fam.R ∨ l'.1 = Fam.C) ∧ (l.1 = Fam.R ∨ l.1 = Fam.C)) ↔
      ((l.1 = Fam.R ∨ l.1 = Fam.C) ∧ (l'.1 = Fam.R ∨ l'.1 = Fam.C)) := and_comm
  have he : l'.1 = l.1 ↔ l.1 = l'.1 := eq_comm
  simp only [hs, he, Nat.cast_one, mul_one, div_mul_eq_div_div]
  split_ifs <;> simp

theorem producto (hv : D.Valido) (hq : D.q = 0) (hn : 0 < n)
    (pos : Fin D.q → Fin (torresLazos n).n × Fin (torresLazos n).n) (lam : Fin D.m → ℤ) (mu : ℤ)
    (hm : ct_M D (torresLazos n) pos lam mu) :
    (∏ p ∈ D.primeros, D.entrada (torresLazos n) pos lam mu p) = coef D / (n:ℝ)^D.k := by
  calc
    _ = ∏ p ∈ D.primeros, peso D p / (if D.tipo p = .campo then (n:ℝ) else 1) := by
      apply prod_congr rfl
      intro p hp
      cases ht : D.tipo p with
      | identidad =>
        rw [marcaId hv hq _ pos lam mu hm (mem_filter.mp hp).1 ht]
        simp [peso,ht]
      | campo =>
        have hh := escalaCampo hn (D.lineaP (torresLazos n) pos lam mu p)
          (D.lineaP (torresLazos n) pos lam mu (D.par p))
        rw [lineaPrimera, lineaPrimera] at hh
        unfold entrada
        cases h1 : p.esNudo <;> cases h2 : (D.par p).esNudo <;>
          simp only [peso, ht, h1, h2, torresLazos, if_true, reduceCtorEq, if_false,
            one_mul, neg_one_mul, neg_div] <;>
            first | exact hh.1 | exact congrArg Neg.neg hh.1 | exact congrArg Neg.neg hh.2
    _ = _ := by
      rw [prod_div_distrib, prod_ite, prod_const, prod_const_one, mul_one, fa_card_campo]
      rfl

def marcaPeso (D : Diagrama) : ℝ := if D.marca.isSome then 1/2 else 1

theorem cardAx {F : Fam} (h : Ax F) (n : ℕ) :
    (lineasFis n F).card = n := by
  rcases h with rfl | rfl <;> simp [lineasFis, Int.card_Ico]

theorem sumaMarca (hv : D.Valido) (hq : D.q = 0) (hn : 0 < n)
    (pos : Fin D.q → Fin (torresLazos n).n × Fin (torresLazos n).n)
    (lam : Fin D.m → ℤ) (hl : ∀ i : Fin D.m, lam i ∈ lineasFis n (D.fam i)) :
    (∑ mu ∈ D.lineasMarca (torresLazos n), D.pesoMarca (torresLazos n) *
      ∏ p ∈ D.primeros, D.entrada (torresLazos n) pos lam mu p) =
        marcaPeso D * coef D / (n:ℝ)^(D.k + D.xb) := by
  have hn' : (n:ℝ) ≠ 0 := by positivity
  cases h : D.marca with
  | none =>
    have hm : ct_M D (torresLazos n) pos lam 0 := by simp [ct_M,h]
    simp only [lineasMarca,h,sum_singleton,producto hv hq hn pos lam 0 hm]
    simp [pesoMarca,h,marcaPeso,xb]
  | some F =>
    have hp : Puerto.marca ∈ D.Puertos := (marca_mem D).mpr (by simp [h])
    have ha : Ax F := hv.2.2.2.2.1 F h
    have shape : D.lineasMarca (torresLazos n) = lineasFis n F := by
      rw [lineasMarca,h]
      rfl
    rw [shape]
    by_cases ht : D.tipo .marca = .identidad
    · obtain ⟨hp',_,hne,_⟩ := v_par hv hp
      have fam := (v_ident hv hp ht).1
      obtain ⟨i,u,par⟩ : ∃ i : Fin D.m, ∃ u, D.par .marca = .nudo i u := by
        cases he : D.par .marca with
        | marca => contradiction
        | sitio i F =>
          rw [he] at hp'
          have := ((sitio_mem D _ _).mp hp').1
          omega
        | nudo κ t =>
          rw [he] at hp'
          exact ⟨⟨κ,((nudo_mem D _ _).mp hp').1⟩,t,rfl⟩
      have eqF : D.fam i = F := by simpa [par, famP, h] using fam
      have mem : lam i ∈ lineasFis n F := eqF ▸ hl i
      have cond (mu : ℤ) : ct_M D (torresLazos n) pos lam mu ↔ lam i = mu := by
        simp [ct_M,h,ht,par,lineaP]
      rw [sum_eq_single_of_mem (lam i) mem]
      · rw [producto hv hq hn pos lam _ ((cond _).mpr rfl)]
        simp only [pesoMarca,h,Option.isSome_some,if_true,marcaPeso,xb,ht,
          and_self,torresLazos,pow_add,pow_one]
        field_simp <;> ring_nf <;> simp
      · intro b _ hb
        rw [ct_cero_M hv _ pos lam b ((cond b).not.mpr (Ne.symm hb)),mul_zero]
    · have cond (mu : ℤ) : ct_M D (torresLazos n) pos lam mu :=
        fun _ h' => (ht h').elim
      simp_rw [fun mu => producto hv hq hn pos lam mu (cond mu)]
      rw [sum_const, cardAx ha, nsmul_eq_mul]
      simp [marcaPeso,pesoMarca,xb,h,ht,torresLazos]
      field_simp <;> ring_nf <;> simp

def escalar (D : Diagrama) : ℝ :=
  1 / ((D.q.factorial:ℝ) * D.m.factorial) *
    ((∏ i : Fin D.m, pesoNudo (D.puertos i)) * (marcaPeso D * coef D))

theorem sumaAxial (hv : D.Valido) (hq : D.q = 0) (hn : 0 < n) :
    valor (torresLazos n) D = (n:ℝ)^D.m * escalar D / (n:ℝ)^(D.k + D.xb) := by
  let T := torresLazos n
  let G := Fintype.piFinset (fun i : Fin D.m => T.lineas (D.fam i))
  let P := ∏ i : Fin D.m, pesoNudo (D.puertos i)
  have h0 : ∀ pos : Fin D.q → Fin T.n × Fin T.n,
      (∏ i, T.x (pos i).1 (pos i).2) = 1 := by
    intro pos
    apply prod_eq_one
    intro i _
    have := i.isLt
    omega
  have inner (pos : Fin D.q → Fin T.n × Fin T.n) (lam : Fin D.m → ℤ) (hl : lam ∈ G) :
      (∑ mu ∈ D.lineasMarca T, (∏ i, T.x (pos i).1 (pos i).2) * P *
         D.pesoMarca T * ∏ p ∈ D.primeros, D.entrada T pos lam mu p) =
        P * (marcaPeso D * coef D / (n:ℝ)^(D.k + D.xb)) := by
    simp only [h0 pos, one_mul, mul_assoc P]
    rw [← mul_sum]
    exact congrArg (P * ·) (sumaMarca hv hq hn pos lam (Fintype.mem_piFinset.mp hl))
  unfold valor
  change _ * ∑ pos : Fin D.q → Fin T.n × Fin T.n, ∑ lam ∈ G,
    ∑ mu ∈ D.lineasMarca T, (∏ i, T.x (pos i).1 (pos i).2) * P *
      D.pesoMarca T * ∏ p ∈ D.primeros, D.entrada T pos lam mu p = _
  have sub (pos : Fin D.q → Fin T.n × Fin T.n) := sum_congr rfl (inner pos)
  simp_rw [sub]
  have pc : Fintype.card (Fin D.q → Fin T.n × Fin T.n) = 1 := by
    rw [Fintype.card_fun, Fintype.card_fin, hq, pow_zero]
  simp only [sum_const, card_univ, pc, one_smul, nsmul_eq_mul, Nat.cast_one, one_mul]
  by_cases hc : coef D = 0
  · simp [hc,escalar]
  · have card : G.card = n^D.m := by
      unfold G
      rw [Fintype.card_piFinset]
      calc
        _ = ∏ _i : Fin D.m, n := prod_congr rfl (fun i _ => cardAx (esAxial hv hq hc i) n)
        _ = _ := by simp
    rw [card,Nat.cast_pow]
    unfold escalar
    dsimp only [P]
    ring

theorem nulo (hq : D.q ≠ 0) (n : ℕ) : valor (torresLazos n) D = 0 := by
  have zero (pos : Fin D.q → Fin (torresLazos n).n × Fin (torresLazos n).n) :
      (∏ i, (torresLazos n).x (pos i).1 (pos i).2) = 0 :=
    prod_eq_zero (mem_univ (⟨0,Nat.pos_of_ne_zero hq⟩ : Fin D.q)) rfl
  simp only [valor, zero, zero_mul, sum_const_zero, mul_zero]

theorem escalaDiagrama {j : ℕ} (hv : D.Valido) (hj : D.coste = j) (hn : 0 < n) :
    (n:ℝ)^j * valor (torresLazos n) D = valor (torresLazos 1) D := by
  by_cases hq : D.q = 0
  · have hr := rd_rango_le D
    have hf : D.f = D.m := by
      unfold f
      simp [hq]
    have hk : D.k + D.xb = j + D.m := by
      unfold coste at hj
      omega
    have hn' : (n:ℝ) ≠ 0 := by positivity
    rw [sumaAxial hv hq hn, sumaAxial hv hq (by decide : 0 < (1:ℕ)), hk, pow_add]
    simp only [Nat.cast_one, one_pow, one_mul, div_one]
    rw [← mul_div_assoc, ← mul_assoc, mul_div_cancel_left₀ _ (by positivity)]
  · rw [nulo hq, nulo hq, mul_zero]

end Fondo

theorem torresEscala (j n : ℕ) (hn : 0 < n) :
    (n:ℝ)^j * torresB j n = torresB j 1 := by
  have hu : (n:ℝ)^j * U j (torresLazos n) = U j (torresLazos 1) := by
    obtain ⟨s,hs,hu⟩ := rd_U j
    rw [hu,hu,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    obtain ⟨hv,_,_,hc⟩ := (hs D).mp hD
    exact Fondo.escalaDiagrama hv hc hn
  have hv (i : ℕ) : (n:ℝ)^i * V i (torresLazos n) = V i (torresLazos 1) := by
    obtain ⟨s,hs,hu⟩ := rd_V i
    rw [hu,hu,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro D hD
    obtain ⟨hv,_,_,hc⟩ := (hs D).mp hD
    exact Fondo.escalaDiagrama hv hc hn
  unfold torresB B
  rw [mul_add,hu,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro v _
  rw [mul_left_comm, ← List.sum_map_mul_left]
  congr 2
  apply List.map_congr_left
  intro c hc
  rw [← rd_comp_sum v j c hc, rd_pow_prod]
  simp only [hv]

theorem torresHomogeneasLazos : LeyTorresHomogeneasLazos := by
  refine ⟨fun j => torresB j 1, ?_⟩
  intro j _
  refine ⟨1, ?_⟩
  intro n _ hn
  exact (eq_div_iff (by positivity : (n:ℝ)^j ≠ 0)).mpr
    ((mul_comm _ _).trans (torresEscala j n hn))

end
end ReinasPuente

