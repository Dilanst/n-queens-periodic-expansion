import ReinasLlegadaSeis.LlegadaR6Meta

/-!
# De la cara al catálogo extendido

Añadir átomos de peso cero no cambia la masa, los estados alcanzables, el final de la revelación ni la hoja. Con
ello, el enunciado corregido da `ReinasC2Cierre.Llegada`.
-/

namespace ReinasLlegadaSeis
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasMascara (cuatro cardCuatro)
open ReinasTrayecto (numerados Corto vivas parada memAtomo)
open ReinasC2Fisica ReinasC2Fisica.Cara
open ReinasFibras.Hoja (Escala base comun tope)
open ReinasRamas.Llegada (Corta Ramas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2600

variable {n s J p d : ℕ} {lam : ℝ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {Y : Finset (Fin s)}
  {D : Finset ℕ} {T : Finset (Fin n)}

/-- Los átomos de la cara están en el catálogo extendido. -/
theorem incluye : atomos R G A Y ⊆ catalogoCara R G := by
  intro e he
  apply enCatalogo.mpr
  rcases (enAtomo _).mp he with ⟨i,j,_,rfl⟩|⟨k,hk,rfl⟩
  · by_cases hi : i ∈ Y
    · left
      refine memAtomo.mpr ⟨situada i j,.inl ⟨R i,G j,if_pos hi⟩⟩
    · right
      refine ⟨(R i).val,enFilas.mpr ⟨(ejes _).mpr (.inl ⟨i,rfl⟩),(R i).isLt⟩,n+(G j).val,
        enColumnas.mpr ⟨(ejes _).mpr (.inr (.inl ⟨j,rfl⟩)),by omega,by omega⟩,if_neg hi⟩
  · left
    have h := mem_Ico.mp hk
    exact memAtomo.mpr ⟨singleton_subset_iff.mpr ((ejes k).mpr (.inr (.inr hk))),.inr ⟨k,h.1,h.2,rfl⟩⟩

theorem pesoUno {e : Finset ℕ} (h : e ∈ atomos R G A Y) : pesoCara R G A Y e = 1 := if_pos h

theorem pesoNoNeg (e : Finset ℕ) : 0 ≤ pesoCara R G A Y e := by
  unfold pesoCara
  split <;> norm_num

theorem positivo {e : Finset ℕ} : 0 < pesoCara R G A Y e ↔ e ∈ atomos R G A Y := by
  unfold pesoCara
  split <;> simp_all

theorem noCero {e : Finset ℕ} : pesoCara R G A Y e ≠ 0 ↔ e ∈ atomos R G A Y := by
  unfold pesoCara
  split <;> simp_all

theorem tiposExt : Tipos (Y.image R) (catalogoCara R G) (pesoCara R G A Y) (lineas R G) := by
  obtain ⟨h1,h2⟩ := tipos R G A Y
  refine ⟨h1,fun e he => ⟨pesoNoNeg e,fun hw => ?_⟩⟩
  exact (h2 e (mem_filter.mpr ⟨positivo.mp hw,(mem_filter.mp he).2⟩)).2 one_pos

theorem alcanceCara (h : Alcance (catalogoCara R G) (pesoCara R G A Y) (lineas R G) (Y.image R) D T) :
    Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) D T := by
  induction h with
  | inicio => exact .inicio
  | hijo _ hj he hw ih =>
    obtain ⟨he,hr⟩ := mem_filter.mp he
    exact .hijo ih hj (mem_filter.mpr ⟨mem_filter.mpr ⟨positivo.mp hw,(mem_filter.mp he).2⟩,hr⟩) one_pos

theorem soloTorresExt :
    SoloTorres (catalogoCara R G) (pesoCara R G A Y) D ↔ SoloTorres (atomos R G A Y) (fun _ => 1) D := by
  constructor
  · intro h e he _
    have ha := (mem_filter.mp he).1
    exact h e (mem_filter.mpr ⟨incluye ha,(mem_filter.mp he).2⟩) (positivo.mpr ha)
  · intro h e he hw
    exact h e (mem_filter.mpr ⟨positivo.mp hw,(mem_filter.mp he).2⟩) one_pos

theorem masaExt : masaActiva (catalogoCara R G) (pesoCara R G A Y) D =
    masaActiva (atomos R G A Y) (fun _ => 1) D := by
  unfold masaActiva Zfila
  apply congrArg Complex.re
  have hsub : familiaFila (atomos R G A Y) D ⊆ familiaFila (catalogoCara R G) D := by
    intro X hX
    obtain ⟨h1,h2⟩ := enFamilia.mp hX
    exact enFamilia.mpr ⟨fun e he => mem_filter.mpr ⟨incluye (mem_filter.mp (h1 he)).1,
      (mem_filter.mp (h1 he)).2⟩,h2⟩
  rw [← sum_subset hsub]
  · refine sum_congr rfl fun X hX => prod_congr rfl fun e he => ?_
    exact congrArg Complex.ofReal (pesoUno (mem_filter.mp ((enFamilia.mp hX).1 he)).1)
  · intro X hX hno
    obtain ⟨h1,h2⟩ := enFamilia.mp hX
    by_contra hne
    refine hno ?_
    refine enFamilia.mpr ⟨fun e he => mem_filter.mpr ⟨?_,(mem_filter.mp (h1 he)).2⟩,h2⟩
    have h := prod_ne_zero_iff.mp hne e he
    exact noCero.mp (fun h0 => h (congrArg Complex.ofReal h0))

/-- El mismo plano de torres, leído en el catálogo extendido. -/
def planoExt {m : ℕ} (H : PlanoTorres m (atomos R G A Y) D (fun _ => 1)) :
    PlanoTorres m (catalogoCara R G) D (pesoCara R G A Y) where
  fila := H.fila
  col := H.col
  V := H.V
  hf := H.hf
  hc := H.hc
  hfc := H.hfc
  hfv := H.hfv
  hcv := H.hcv
  particion := H.particion
  vacantes v hv := mem_filter.mpr
    ⟨incluye (mem_filter.mp (H.vacantes v hv)).1,(mem_filter.mp (H.vacantes v hv)).2⟩
  noVacio e he hw := H.noVacio e (mem_filter.mpr ⟨noCero.mp hw,(mem_filter.mp he).2⟩) one_ne_zero
  enFila e he hw := H.enFila e (mem_filter.mpr ⟨noCero.mp hw,(mem_filter.mp he).2⟩) one_ne_zero
  enV e he hw := H.enV e (mem_filter.mpr ⟨noCero.mp hw,(mem_filter.mp he).2⟩) one_ne_zero

theorem entradaExt {m : ℕ} (H : PlanoTorres m (atomos R G A Y) D (fun _ => 1)) (i j : Fin m) :
    (planoExt H).entrada i j = H.entrada i j := by
  have hpar : (planoExt H).par i j = H.par i j := rfl
  unfold PlanoTorres.entrada
  rw [hpar]
  by_cases h : H.par i j ∈ fibrasFila (atomos R G A Y) D
  · have ha := (mem_filter.mp h).1
    have h' : H.par i j ∈ fibrasFila (catalogoCara R G) D :=
      mem_filter.mpr ⟨incluye ha,(mem_filter.mp h).2⟩
    rw [if_pos h,if_pos h',pesoUno ha]
  · rw [if_neg h]
    split
    next h' =>
      refine if_neg fun ha => h (mem_filter.mpr ⟨ha,(mem_filter.mp h').2⟩)
    next => rfl

theorem cortaExt {a : Escala lam} {V : ℝ} (h : Corta a d n J (atomos R G A Y) (fun _ => 1) D V) :
    Corta a d n J (catalogoCara R G) (pesoCara R G A Y) D V := by
  obtain ⟨m,H,M,f,g,q,h1,h2,h3,h4,h5,h6,h7⟩ := h
  refine ⟨m,planoExt H,M,f,g,q,h1,h2,h3,h4,fun i j => (entradaExt H i j).trans (h5 i j),?_,h7⟩
  rw [← h6]
  congr 1
  exact prod_congr rfl fun v hv => pesoUno (mem_filter.mp (H.vacantes v hv)).1

variable {C σ : ℝ} {M : Fin s → Fin s → ℝ} {u v : Fin s → ℝ} {P : Finset ℕ → ℝ}

/-- Las ramas y las hojas de la cara corregida dan `Ramas` en el catálogo extendido. -/
theorem ramasExt {a : Escala lam} (hR : Function.Injective R) (hG : Function.Injective G)
    (he : ReinasNexos.Escala.Equilibrio A C σ M u v) (hy : 3*C*(Y.card:ℝ) < (s:ℝ))
    (hhoja : ∀ D, Alcance (atomos R G A Y) (fun _ => 1) (lineas R G) (Y.image R) D ∅ →
      ReinasC2Restos.Terminal.Datos a J n (s-Y.card) (atomos R G A Y) D (P D) →
      Corta a d n J (atomos R G A Y) (fun _ => 1) D (P D))
    (h : camposR6 a J p R G A Y P) :
    Ramas a d n J p (catalogoCara R G) (pesoCara R G A Y) P (lineas R G) Y.card := by
  refine ⟨Y.image R,card_image_le,tiposExt,?_⟩
  intro D T hT
  have hT' := alcanceCara hT
  obtain ⟨hs,hb⟩ := h D T hT'
  have hf := (soloTorresExt (R:=R) (G:=G) (A:=A) (Y:=Y) (D:=D)).trans (Cara.finIff hR hG he hy hT')
  constructor
  · intro hq
    have h0 := hf.mp hq
    subst h0
    exact cortaExt (hhoja D hT' (hs rfl))
  · intro hq
    obtain ⟨i,_,hit,W,F,hC,hp⟩ := hb (mt hf.mpr hq)
    exact ⟨R i,hit,W,F,hC,hp⟩

/-- El enunciado corregido da la entrada del cierre de c₂. -/
theorem alCierre (h : LlegadaR6) : ReinasC2Cierre.Llegada := by
  intro C σ hC hσ
  have hσ' : max σ 0 < 1 := max_lt hσ zero_lt_one
  have hC0 : 0 < C := by linarith
  obtain ⟨c,δ,hr⟩ := ReinasFisica.Newton.radios hC (sub_pos.mpr hσ')
  obtain ⟨α₀,h₀,hα₀⟩ := h C σ hC hσ
  refine ⟨α₀,h₀,?_⟩
  intro α hα ht b hb hbb
  obtain ⟨p,lam,η,R,hl,hη,he,hr₀,hr',hs,hj⟩ := hα₀ α hα ht b hb hbb
  refine ⟨p,lam,min η (min (c/2) (1/(6*C))),R,hl,lt_min hη (lt_min (half_pos hr.c0) (by positivity)),
    (min_le_left _ _).trans he,hr₀,hr',hs,?_⟩
  intro J hJ
  obtain ⟨r,hrr,hρ⟩ := hj J hJ
  refine ⟨r,hrr,?_⟩
  intro ρ hp hpr ha
  obtain ⟨m₀,hm⟩ := hρ ρ hp hpr ha
  refine ⟨m₀,?_⟩
  intro m hmn
  obtain ⟨a,d,hac,har,hab,hK,had,hf⟩ := hm m hmn
  have hca : 0 ≤ a.C := by linarith
  refine ⟨a,d,hca,had,?_⟩
  filter_upwards [hf,ReinasC2Restos.Terminal.deCatalogo a J hK hca had] with n hn hterm
  intro hpos π z hz hd hc
  obtain ⟨W,hW,hbW,hq⟩ := hn hpos π z hz hd hc
  refine ⟨W,hW,hbW,?_⟩
  intro R' G hRG M u v hM
  obtain ⟨F,hA,hB,hV,hY⟩ := hq R' G hRG M u v hM
  refine ⟨F,hA,hB,hV,?_⟩
  intro Y hy x hx hF
  have hnn : (0:ℝ) ≤ ((n-parada b n:ℕ):ℝ) := Nat.cast_nonneg _
  obtain ⟨T,hT,hD⟩ := hY Y (hy.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hnn)) x hx hF
  have hsize : (0:ℝ) < ((n-parada b n : ℕ):ℝ) := by exact_mod_cast hM.1.tam
  have hy2 := hy.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hnn)
  have hy3 := hy.trans (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_right _ _)) hnn)
  have h₄ : 3*C*(Y.card:ℝ) < ((n-parada b n:ℕ):ℝ) := by
    rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ (by positivity : (0:ℝ) < 6*C)] at hy3
    linarith
  have hbN : b*(n:ℝ) ≤ ((n-parada b n : ℕ):ℝ) := by
    have hc' : ⌈b*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr
      (by simpa using (mul_le_mul_of_nonneg_right hbb.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)))
    unfold parada
    rw [Nat.sub_sub_self hc']
    exact Nat.le_ceil _
  have hsmall : (Y.card:ℝ) < c*((n-parada b n:ℕ):ℝ) := by
    linarith [mul_pos hr.c0 hsize]
  have hhalf : (Y.card:ℝ) ≤ ((n-parada b n:ℕ):ℝ)/2 := by
    linarith [mul_le_mul_of_nonneg_right hr.c1 hsize.le]
  have hle : a.c*n ≤ (((n-parada b n)-Y.card:ℕ):ℝ) := by
    have hc' : Y.card ≤ n-parada b n := by
      exact_mod_cast (show (Y.card:ℝ) ≤ ((n-parada b n:ℕ):ℝ) by linarith)
    rw [Nat.cast_sub hc']
    linarith [mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hm' : ReinasNexos.Escala.Equilibrio
      (ReinasEmpareja.Precios.mascara π (parada b n) z R' G) C (max σ 0) M u v :=
    ⟨⟨hM.1.tam,hM.1.uno,hM.1.entrada,hM.1.operador.trans (le_max_left _ _)⟩,hM.2⟩
  refine ⟨catalogoCara R' G,pesoCara R' G (ReinasEmpareja.Precios.mascara π (parada b n) z R' G) Y,T,
    lineas R' G,?_,hT,ramasExt hRG.1 hRG.2.1 hM h₄ ?_ hD⟩
  · rw [masaExt,Cara.masa hRG.1 hRG.2.1]
  · intro D' htS hdat
    exact hterm hRG.1 hRG.2.1 hm' hσ' hr hsmall hac har hle htS hdat

end
end ReinasLlegadaSeis
#print axioms ReinasLlegadaSeis.alCierre
