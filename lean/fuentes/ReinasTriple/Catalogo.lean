import ReinasSaldo

/-! Tres inserciones en grado auxiliar cero. El corte por número de factores
precede a la evaluación de las dos trazas. -/
namespace ReinasTriple.Catalogo
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2500

variable {D : Diagrama} {T : Tablero} {X : Campos T}
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)


open ReinasNexos.Cadenas

section Ciclos

variable (S : Finset Linea) {B H : MatPaq} (β : TramosB B) (δ : GradosH H)

def segundoH (δ : GradosH H) (i j : Linea) :=
  ∑ x ∈ (H i j).claves, (H i j).peso x * (if δ i j x = 1 then 1 else 0)

def adicional (c : Cadena) : ℂ :=
  (if c.sitios.sum = 1 then 1 else 0) * (0:ℂ)^gCamino c

def siguiente (l : ℕ) (i j : Linea) :=
  ∑ x ∈ (ReinasExtraccion.camino S B H l i j).claves,
    (ReinasExtraccion.camino S B H l i j).peso x * adicional (leeCamino S β δ l i j x)

/-- Se asigna el único exceso de grado al camino o al último factor. -/
theorem unaUnidad (a b c : ℕ) :
    (if a + b = 1 ∧ c = 0 then (1:ℂ) else 0) =
      (if a = 1 then 1 else 0) * (0:ℂ)^c * (0:ℂ)^b +
      ((0:ℂ)^a * (0:ℂ)^c) * (if b = 1 then 1 else 0) := by
  by_cases hc : c = 0
  · by_cases ha : a = 0
    · simp [ha,hc]
    by_cases hb : b = 0
    · simp [hb,hc]
    simp [hc,zero_pow ha,zero_pow hb,show a+b ≠ 1 by omega]
  simp [hc,zero_pow hc]

theorem paso (i j : Linea) :
    siguiente S β δ 1 i j =
      ∑ k ∈ S, (∑ u ∈ S, valorB β 0 i u * segundoH δ u k) * valorB β 0 k j := by
  unfold siguiente segundoH valorB
  simp only [ReinasExtraccion.camino,caminoProd,unePaq,cruzaPaq,sum_sigma,sum_product,mul_sum,sum_mul]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  conv_rhs => rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun w _ => sum_congr rfl fun x _ => ?_
  change (B i u).peso x * (H u k).peso y * (B k j).peso w *
    adicional (prolonga ⟨[],fun _ => β i u x⟩ (δ u k y) (β k j w)) = _
  have he : gCamino ⟨[],fun _ => β i u x⟩ = (β i u x).toNat := by
    cases h : β i u x <;> simp [gCamino,longitud,h]
  rw [adicional,gProlonga,he,pow_add]
  simp only [ReinasCorrespondencia.prolonga,List.nil_append,List.sum_cons,List.sum_nil,add_zero]
  ring

theorem principal (l : ℕ) :
    porGrados (traza S B H l) (leeTraza S β δ l) (l+1) 0 =
    ((-1:ℂ)^(l+1)/(2*((l:ℂ)+1))) *
      ∑ i ∈ S, ∑ j ∈ S, bajo S β δ l i j * bajoH δ j i := by
  simp only [porGrados,sum_filter,traza,escalaPaq,caminoProd,unePaq,cruzaPaq,
    sum_sigma,sum_product,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [bajo,bajoH,sum_mul_sum]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  let c := leeCamino S β δ l i j x
  let v := (ReinasExtraccion.camino S B H l i j).peso x
  let w := (H j i).peso y
  let α := (-1:ℂ)^(l+1)/(2*((l:ℂ)+1))
  change (if (longitud c + 1 + c.sitios.sum + δ j i y,gCamino c) = (l+1,0) then
    α * (v*w) else 0) = α * (v * minimo c * (w * (0:ℂ)^δ j i y))
  have hl : longitud c = l := longitudCamino S β δ l i j x
  have eq : l + 1 + c.sitios.sum + δ j i y = l + 1 ↔
      c.sitios.sum = 0 ∧ δ j i y = 0 := by omega
  simp only [hl,Prod.mk.injEq,eq,minimo]
  by_cases hg : gCamino c = 0
  · by_cases hs : c.sitios.sum = 0
    · by_cases hy : δ j i y = 0
      · simp [hg,hs,hy]
      · simp [hg,hs,hy,zero_pow hy]
    simp [hs,zero_pow hs]
  simp [hg,zero_pow hg]

theorem reparte (l : ℕ) :
    porGrados (traza S B H l) (leeTraza S β δ l) (l+2) 0 =
    ((-1:ℂ)^(l+1)/(2*((l:ℂ)+1))) *
      ∑ i ∈ S, ∑ j ∈ S, (siguiente S β δ l i j * bajoH δ j i +
        bajo S β δ l i j * segundoH δ j i) := by
  simp only [porGrados,sum_filter,traza,escalaPaq,caminoProd,unePaq,cruzaPaq,
    sum_sigma,sum_product,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [siguiente,bajoH,bajo,segundoH,sum_mul_sum,sum_mul_sum,← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_congr rfl fun y _ => ?_
  let c := leeCamino S β δ l i j x
  let v := (ReinasExtraccion.camino S B H l i j).peso x
  let w := (H j i).peso y
  let α := (-1:ℂ)^(l+1)/(2*((l:ℂ)+1))
  change (if (longitud c + 1 + c.sitios.sum + δ j i y,gCamino c) = (l+2,0) then
    α * (v*w) else 0) =
      α * (v*adicional c * (w * (0:ℂ)^δ j i y) +
        v*minimo c * (w * (if δ j i y = 1 then 1 else 0)))
  have hl : longitud c = l := longitudCamino S β δ l i j x
  have eq : l + 1 + c.sitios.sum + δ j i y = l + 2 ↔
      c.sitios.sum + δ j i y = 1 := by omega
  simp only [hl,Prod.mk.injEq,eq]
  rw [← mul_one (α * (v*w))]
  rw [← mul_zero (α * (v*w)),← mul_ite,unaUnidad,adicional,minimo]
  ring

variable {ι : Type} (R C : Finset Linea) (s ρ : ℝ) (N : ℕ)
    (I : Finset ι) (W : Linea → Linea → ι → ℂ → ℂ)

def jetDos (i j : Linea) := ∑ a ∈ I, jet (W i j a) 2

theorem segundoJet (h : 2 ≤ N) (i j : Linea) :
    segundoH (indiceH ρ N I W) i j = (ρ:ℂ)^2 * jetDos I W i j := by
  simp only [segundoH,hPaq,jetsPaq,indiceH,sum_product]
  rw [sum_eq_single_of_mem 1 (mem_range.mpr h)]
  · simp [escalon,jetDos,mul_sum]
  · intro k _ hk
    simp [hk]

theorem unidad (h : 2 ≤ N) {i j : Linea} (hi : i ∈ S) (hj : j ∈ S) :
    siguiente S (tramosTorres R C s) (indiceH ρ N I W) 1 i j =
      (ρ:ℂ)^2 * jetDos I W i j := by
  rw [paso]
  simp [ReinasCorrespondencia.valorTorres,segundoJet ρ N I W h,ite_mul,mul_ite,hi,hj]

theorem dosFactores (h : 2 ≤ N) :
    porGrados (traza S (pTorres R C s) (hPaq ρ N I W) 1)
      (leeTraza S (tramosTorres R C s) (indiceH ρ N I W) 1) 3 0 =
      (ρ:ℂ)^3/2 * ∑ i ∈ S, ∑ j ∈ S, jetDos I W i j * DobleTraza.H I W j i := by
  have h' : 0 < N := by omega
  have hr := reparte S (tramosTorres R C s) (indiceH ρ N I W) 1
  refine hr.trans ?_
  let f (i j : Linea) := jetDos I W i j * DobleTraza.H I W j i
  have he (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      siguiente S (tramosTorres R C s) (indiceH ρ N I W) 1 i j *
          bajoH (indiceH ρ N I W) j i +
        bajo S (tramosTorres R C s) (indiceH ρ N I W) 1 i j *
          segundoH (indiceH ρ N I W) j i =
      (ρ:ℂ)^3 * (f i j + f j i) := by
    rw [unidad S R C s ρ N I W h hi hj,uno S R C s ρ N I W h' hi hj,
      bajoJets ρ N I W h',segundoJet ρ N I W h]
    unfold f
    ring
  rw [sum_congr rfl (fun i hi => sum_congr rfl (he i hi))]
  simp only [← mul_sum,sum_add_distrib]
  rw [show (∑ i ∈ S, ∑ j ∈ S, f j i) = ∑ i ∈ S, ∑ j ∈ S, f i j from sum_comm]
  unfold f
  norm_num
  ring

theorem tresFactores (h : 0 < N) :
    porGrados (traza S (pTorres R C s) (hPaq ρ N I W) 2)
      (leeTraza S (tramosTorres R C s) (indiceH ρ N I W) 2) 3 0 =
      -((ρ:ℂ)^3/6) * ∑ i ∈ S, ∑ j ∈ S, ∑ k ∈ S,
        DobleTraza.H I W i j * DobleTraza.H I W j k * DobleTraza.H I W k i := by
  refine (principal S (tramosTorres R C s) (indiceH ρ N I W) 2).trans ?_
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun i hi => ?_
  conv_rhs => rw [sum_comm]
  rw [mul_sum,mul_sum]
  refine sum_congr rfl fun k hk => ?_
  rw [prolongacion]
  simp only [ReinasCorrespondencia.valorTorres,zero_mul,sub_zero,mul_ite,mul_one,mul_zero]
  rw [sum_ite_eq' S k,if_pos hk,sum_mul,mul_sum,mul_sum]
  refine sum_congr rfl fun j hj => ?_
  rw [uno S R C s ρ N I W h hi hj,bajoJets ρ N I W h,bajoJets ρ N I W h]
  norm_num
  ring

end Ciclos

section Descartado
variable {ι : Type} (S A E : Finset Linea) (t ρ : ℝ) (N : ℕ)
    (I : Finset ι) (W : Linea → Linea → ι → ℂ → ℂ)

theorem unFactor (hw : ∀ i a, W i i a = fun _ => 0) :
    porGrados (traza S (pTorres A E t) (hPaq ρ N I W) 0)
      (leeTraza S (tramosTorres A E t)
        (show GradosH (hPaq ρ N I W) from fun _ _ q => q.1) 0) 3 0 = 0 := by
  unfold porGrados
  refine sum_eq_zero fun x hx => ?_
  have ha := (mem_filter.mp hx).2
  obtain ⟨i,j,u,v⟩ := x
  let β := tramosTorres A E t
  let δ : GradosH (hPaq ρ N I W) := fun _ _ q => q.1
  have hg : ((range (longitud (leeCamino S β δ 0 i j u) + 1)).filter
      fun k => (leeCamino S β δ 0 i j u).usaCampo k = true).card = 0 := (Prod.mk.inj ha).2
  have hu : u.1 = 0 := by
    by_contra hn
    have hq : β i j u = true := by simp [β,tramosTorres,hn]
    have hn' : 0 ∈ (range (longitud (leeCamino S β δ 0 i j u) + 1)).filter
        fun k => (leeCamino S β δ 0 i j u).usaCampo k = true :=
      mem_filter.mpr ⟨mem_range.mpr (Nat.succ_pos _),hq⟩
    rw [card_eq_zero.mp hg] at hn'
    simp at hn'
  change ((-1:ℂ)^(0+1)/(2*(((0:ℕ):ℂ)+1))) *
    ((pTorres A E t i j).peso u * (hPaq ρ N I W j i).peso v) = (0:ℂ)
  by_cases he : i = j
  · subst j
    simp [hPaq,jetsPaq,escalon,hw,jetNulo]
  · obtain ⟨a,u⟩ := u
    change a = 0 at hu
    subst a
    simp [pTorres,unePaq,atomoPaq,he]

end Descartado

def mixta :=
  let I := fibrasFila (catalogo n U) L
  let W := columnasGram (columna n) (viva L Y.x)
  ∑ i ∈ soporte n L, ∑ j ∈ soporte n L,
    jetDos I W i j * DobleTraza.H I W j i

def cubica :=
  let H := Cuadrado.H n (catalogo n U) L (viva L Y.x)
  ∑ i ∈ soporte n L, ∑ j ∈ soporte n L, ∑ k ∈ soporte n L, H i j * H j k * H k i

theorem ciclo (h : 3 ≤ ordenInsercion J n) :
    (Balance.motor Y).ciclos 3 0 = ((2*r:ℝ):ℂ)^3 * (mixta Y / 2 - cubica Y / 6) := by
  let W := columnasGram (columna n) (viva L Y.x)
  let I := fibrasFila (catalogo n U) L
  let N := ordenInsercion J n
  let S := soporte n L
  let A := soporte n R
  let E := soporte n C
  change ciclosTraza S (tramosTorres A E (s:ℝ)) (indiceH (2*r) N I W) N 3 0 = _
  rw [cortaCiclos _ _ _ _ 3 0 h,sumaDeCiclos,sum_range_succ,sum_range_succ,sum_range_one]
  have hz : ∀ i a, W i i a = fun _ => 0 := by intro i a; funext z; simp [W,columnasGram]
  have h' : 2 ≤ N := by exact le_trans (by decide : 2 ≤ 3) h
  have hh := unFactor S A E s (2*r) N I W hz
  change porGrados _ (leeTraza S (tramosTorres A E s) (indiceH (2*r) N I W) 0) 3 0 = 0 at hh
  rw [hh,zero_add,dosFactores S A E s (2*r) N I W h',
    tresFactores S A E s (2*r) N I W (by omega)]
  change ((2*r:ℝ):ℂ)^3 / 2 * mixta Y + -(((2*r:ℝ):ℂ)^3 / 6) * cubica Y = _
  ring

section Redes

open ReinasTerna.Puerto

/-- Si la cota de rango se alcanza, las tres posiciones se identifican. -/
theorem rangoTres (hq : D.q = 3) :
    D.rango ≤ 4 ∧ (D.rango = 4 → ∀ i j, D.Mismo i j) := by
  let a : Fin D.q := ⟨0,by omega⟩
  let b : Fin D.q := ⟨1,by omega⟩
  let c : Fin D.q := ⟨2,by omega⟩
  let v := ![dif D 0 a b,dif D 1 a b,dif D 0 a c,dif D 1 a c]
  let V := Submodule.span ℝ (Set.range v)
  have ha (i : Fin D.q) (k : Fin 2) : dif D k a i ∈ V := by
    have hx : i = a ∨ i = b ∨ i = c := by
      have hi := i.isLt
      simp only [Fin.ext_iff,a,b,c]
      omega
    rcases hx with rfl | rfl | rfl
    · rw [dif_self]
      exact Submodule.zero_mem _
    · apply Submodule.subset_span
      fin_cases k
      · exact ⟨0,rfl⟩
      · exact ⟨1,rfl⟩
    · apply Submodule.subset_span
      fin_cases k
      · exact ⟨2,rfl⟩
      · exact ⟨3,rfl⟩
  have hd (i j : Fin D.q) (k : Fin 2) : dif D k i j ∈ V := by
    rw [dif_trans D k i a j,dif_symm D k a i]
    exact Submodule.add_mem _ (Submodule.neg_mem _ (ha i k)) (ha j k)
  have hle : Submodule.span ℝ D.Ecu ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨F,i,j,_,rfl⟩
    rw [ecu_eq_dif]
    exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hd i j 0)) (Submodule.smul_mem _ _ (hd i j 1))
  have h1 := Submodule.finrank_mono hle
  have h2 := finrank_range_le_card (R := ℝ) v
  simp only [Fintype.card_fin,Set.finrank] at h2
  refine ⟨h1.trans h2,?_⟩
  intro hr i j
  have he := Submodule.eq_of_le_of_finrank_le hle (h2.trans hr.ge)
  unfold Diagrama.Mismo
  rw [he]
  exact ⟨hd i j 0,hd i j 1⟩

def admite (D : Diagrama) : Prop :=
  D.q + D.k = 3 ∧ (∀ i j, D.Mismo i j) ∧
    (D.q = 0 → D.m = 2) ∧ (0 < D.q → D.f = 0)

theorem formas (_hv : D.Valido) (hc : D.Conexo) (hm : D.marca = none)
    (hj : 0 < D.coste) (hqk : D.q + D.k ≤ 3) :
    D.coste = 1 ∧ admite D ∨ D.q = 0 ∧ D.m = 1 ∧ 2 ≤ D.k := by
  have hx : D.xb = 0 := by simp [Diagrama.xb,hm]
  have he : D.coste = (D.rango:ℤ) - D.q - D.f + D.k + D.xb := rfl
  rcases (show D.q = 0 ∨ D.q = 1 ∨ D.q = 2 ∨ D.q = 3 by omega) with hq|hq|hq|hq
  · have hr := Primera.rangoUno (D:=D) (by omega)
    have hf : D.f = D.m := by simp [Diagrama.f,hq]
    obtain ⟨v,hv'⟩ := hc.1
    obtain ⟨k,_,_,hk⟩ := deNudo hq hm hv'
    by_cases h : D.m = 1
    · exact Or.inr ⟨hq,h,by omega⟩
    left
    exact ⟨by omega,by omega,fun i => by have := i.isLt; omega,by omega,by omega⟩
  · have hr := Primera.rangoUno (D:=D) (by omega)
    left
    refine ⟨by omega,by omega,?_,by omega,by omega⟩
    intro i j
    have e : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
    rw [e]
    exact mismo_refl D _
  · obtain ⟨hr,hi⟩ := Nudos.rangoDos hq
    exact Or.inl ⟨by omega,by omega,hi (by omega),by omega,by omega⟩
  · obtain ⟨hr,hi⟩ := rangoTres hq
    exact Or.inl ⟨by omega,by omega,hi (by omega),by omega,by omega⟩

theorem sinMarca (hv : D.Valido) (hm : D.marca = none) {v : Puerto} (hp : v ∈ enlaces D) :
    v ≠ primero D := by
  have hk : Puerto.marca ∉ D.Puertos := by simp [marca_mem,hm]
  have he : primero D = .marca := by simp [primero,(v_fuera hv hk).1]
  intro h
  exact hk ((h.trans he) ▸ (mem_filter.mp hp).1)

theorem ceros (A : Ficha D) (hv : D.Valido) (hg : gradoAuxiliar A = 0)
    (v) (h : v ∈ enlaces D) : tramos (A.cadena v) = ∅ ∧ 1 ≤ longitud (A.cadena v) := by
  have ht := (gradoSinTruncar A hv).2.2
  have he : paresElementales A = 0 := by omega
  have hz : (tramos (A.cadena v)).card = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he v h
  have hh := (numeroTramos (A.cadena v)).2
  exact ⟨card_eq_zero.mp hz,by omega⟩

theorem soloNudo {E : Etiquetas X} (h : Vacio.SinVuelta E)
    (hv : D.Valido) (hm : D.marca = none)
    (hq : D.q = 0) (hm' : D.m = 1) (hk : 2 ≤ D.k)
    (i : (redAbierta X D).indice) (ha : gradoSitios (fichasRed E D i) = 3)
    (hg : gradoAuxiliar (fichasRed E D i) = 0) : (redAbierta X D).peso i = 0 := by
  let A := fichasRed E D i
  have h1 := (puenteGrados A).1
  have h2 : 2 ≤ (enlaces D).card := hk
  change gradoSitios A = 3 at ha
  have hx : ∃ p ∈ enlaces D, longitud (A.cadena p) = 1 := by
    apply Classical.byContradiction
    intro hn
    have hle : (∑ _ ∈ enlaces D, (2:ℕ)) ≤ longitudTotal A := by
      refine sum_le_sum fun p hp => ?_
      have hu := (ceros A hv hg p hp).2
      have hn' : longitud (A.cadena p) ≠ 1 := fun he => hn ⟨p,hp,he⟩
      omega
    rw [sum_const,smul_eq_mul] at hle
    omega
  obtain ⟨v,hv',hl⟩ := hx
  have hp := (mem_filter.mp hv').1
  obtain ⟨k,t,rfl,hk⟩ := deNudo hq hm hp
  obtain ⟨m,u,hu,hu'⟩ := deNudo hq hm (v_par hv hp).1
  obtain rfl : k = 0 := by omega
  obtain rfl : m = 0 := by omega
  exact Vacio.vueltaRed h i 0 t u hv' hu hl (ceros A hv hg _ hv').1

theorem seleccion (A : Ficha D) (hv : D.Valido) (hm : D.marca = none)
    (hk : D.q + D.k = 3) :
    (gradoSitios A,gradoAuxiliar A) = (3,0) ↔ localiza A := by
  have hc : (enlaces D).card = D.k := rfl
  have hq : gradoSitios A = (∑ i, A.orden i) + D.q +
      (longitudTotal A + ∑ v ∈ enlaces D, (A.cadena v).sitios.sum) := by
    simp only [gradoSitios,sum_add_distrib,sum_const,smul_eq_mul,card_univ,
      Fintype.card_fin,mul_one,longitudTotal]
  constructor
  · intro h
    obtain ⟨ha,hg⟩ := Prod.mk.inj h
    have ht := (gradoSinTruncar A hv).2.2
    have hu := (puenteGrados A).2.2
    have hl : (∑ v ∈ enlaces D, (longitud (A.cadena v) - 1)) = 0 := by
      have hs : longitudTotal A =
          (∑ v ∈ enlaces D, (longitud (A.cadena v) - 1)) + D.k := by
        have hh : D.k = ∑ _ ∈ enlaces D, (1:ℕ) := by simp [hc]
        rw [hh,← sum_add_distrib]
        exact sum_congr rfl fun v hv' => (Nat.sub_add_cancel (ceros A hv hg v hv').2).symm
      omega
    have ho : (∑ i, A.orden i) = 0 := by omega
    have hs : (∑ v ∈ enlaces D, (A.cadena v).sitios.sum) = 0 := by omega
    refine ⟨fun i => (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp ho i
      (mem_univ _),?_⟩
    intro v hv'
    have he := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hl v hv'
    obtain ⟨ht',hp⟩ := ceros A hv hg v hv'
    rw [Abiertas.pasa,if_neg (sinMarca hv hm hv')]
    exact ⟨by omega,(sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp hs v hv',ht'⟩
  · intro h
    have hp (v) (hv' : v ∈ enlaces D) :
        longitud (A.cadena v) = 1 ∧ (A.cadena v).sitios.sum = 0 ∧ tramos (A.cadena v) = ∅ := by
      simpa only [Abiertas.pasa,if_neg (sinMarca hv hm hv')] using h.2 v hv'
    have hl : longitudTotal A = D.k := by
      rw [longitudTotal,sum_congr rfl (fun v hv' => (hp v hv').1)]
      simp [hc]
    have ht : paresElementales A = 0 := by
      exact sum_eq_zero fun v hv' => by rw [(hp v hv').2.2,card_empty]
    have hs : (∑ v ∈ enlaces D, (A.cadena v).sitios.sum) = 0 :=
      sum_eq_zero fun v hv' => (hp v hv').2.1
    have ho : (∑ i, A.orden i) = 0 := sum_eq_zero fun i _ => h.1 i
    have hh : Puerto.marca ∉ D.Puertos := by simp [marca_mem,hm]
    refine Prod.ext (show gradoSitios A = 3 by omega) ?_
    change gradoAuxiliar A = 0
    simp [gradoAuxiliar,ht,marcaIdentidad,hh]

def pieza (E : Etiquetas X) (D : Diagrama) :=
  porGrados (redAbierta X D) (grados (fichasRed E) D) 3 0

theorem restringe {E : Etiquetas X} (h : Vacio.SinVuelta E) (hv : D.Valido) (hc : D.Conexo)
    (hm : D.marca = none) (hj : 0 < D.coste) :
    pieza E D = if D.coste = 1 ∧ admite D then ReinasTerna.Puerto.lectura E D else 0 := by
  unfold pieza porGrados
  split
  · rename_i ha
    unfold ReinasTerna.Puerto.lectura
    refine sum_congr ?_ fun _ _ => rfl
    ext i
    simp only [mem_filter]
    exact and_congr_right fun _ => seleccion _ hv hm ha.2.1
  · rename_i hn
    refine sum_eq_zero fun i hi => ?_
    let A := fichasRed E D i
    have hg' : (gradoSitios A,gradoAuxiliar A) = (3,0) := (mem_filter.mp hi).2
    obtain ⟨ha,hg⟩ := Prod.mk.inj hg'
    have ht := (gradoSinTruncar A hv).2.2
    obtain ⟨h1,_,h2⟩ := puenteGrados A
    obtain ⟨hq,hm',hk⟩ := (formas hv hc hm hj (by omega)).resolve_left hn
    exact soloNudo h hv hm hq hm' hk i ha hg

def unos (T : Tablero) := (sumasFinitas 1 T).1.choose.filter admite

def abiertos :=
  ∑ D ∈ unos (Balance.motor Y).T, ReinasTerna.Puerto.lectura (Balance.motor Y).etiquetas D

def cerrados :=
  ∑ D ∈ (sumasFinitas 0 (Balance.motor Y).T).1.choose, pieza (Balance.motor Y).etiquetas D

theorem positivos {j : ℕ} (hj : j ≠ 0) :
    let M := Balance.motor Y
    redes M.X (grados (fichasRed M.etiquetas)) (sumasFinitas j M.T).1.choose 3 0 =
      if j = 1 then abiertos Y else 0 := by
  intro M
  change (∑ D ∈ (sumasFinitas j M.T).1.choose, pieza M.etiquetas D) = _
  by_cases he : j = 1
  · subst j
    rw [if_pos rfl,abiertos,unos,sum_filter]
    refine sum_congr rfl fun D hD => ?_
    obtain ⟨hv,hc,hm,hj'⟩ := ((sumasFinitas 1 M.T).1.choose_spec.1 D).mp hD
    have hv' : D.coste = 1 := by omega
    rw [restringe (Vacio.sinVuelta Y) hv hc hm (by omega),hv']
    simp [M]
  · rw [if_neg he]
    refine sum_eq_zero fun D hD => ?_
    obtain ⟨hv,hc,hm,hj'⟩ := ((sumasFinitas j M.T).1.choose_spec.1 D).mp hD
    exact (restringe (Vacio.sinVuelta Y) hv hc hm (by omega)).trans
      (if_neg (fun h => by have := h.1; omega))

theorem separa (h : 3 ≤ ordenInsercion J n) :
    lee (serieU (Balance.motor Y) 3) 3 0 =
      cerrados Y + abiertos Y + ((2*r:ℝ):ℂ)^3 * (mixta Y / 2 - cubica Y / 6) := by
  simp only [serieU,leeDilata,pow_zero,one_mul,ReinasUnica.tot,leeFin,leeDos,
    ordenes,ReinasExtraccion.sinMarca]
  simp only [sum_range_succ,sum_range_zero,zero_add]
  have h₁ := positivos Y (j:=1) (by decide)
  have h₂ := positivos Y (j:=2) (by decide)
  have h₃ := positivos Y (j:=3) (by decide)
  dsimp only at h₁ h₂ h₃
  rw [h₁,h₂,h₃,ciclo Y h]
  have hc : redes (Balance.motor Y).X (grados (fichasRed (Balance.motor Y).etiquetas))
      (sumasFinitas 0 (Balance.motor Y).T).1.choose 3 0 = cerrados Y := rfl
  rw [hc]
  norm_num
  ring

end Redes

section Dobles
open ReinasTerna.Puerto
open ReinasSaldo.Base (cubicas inventario inyectiva casillaDoble multiplicidad)
open ReinasMascara (cuatro cardCuatro)

/-- Selección de órdenes en ambos sitios del doble cerrado. -/
def toma (E : Etiquetas X) (I : Finset ℕ) : Etiquetas X where
  sitio := fun F i j a => if E.sitio F i j a ∈ I then 0 else 1
  campo := E.campo

theorem dupla (E : Etiquetas X) (S : Finset Fam) (hS : Cubica S) :
    pieza E (dobleCerrado S) =
      ReinasTerna.Puerto.lectura (toma E {0,1}) (dobleCerrado S) -
      ReinasTerna.Puerto.lectura (toma E {0}) (dobleCerrado S) -
      ReinasTerna.Puerto.lectura (toma E {1}) (dobleCerrado S) := by
  let D := dobleCerrado S
  have ht : enlaces D = ∅ := card_eq_zero.mp (doble_k S)
  unfold pieza porGrados ReinasTerna.Puerto.lectura
  simp only [sum_filter,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  let A := fichasRed E D i
  let m := A.orden (d0 S)
  let l := A.orden (d1 S)
  have hg := ReinasCorrespondencia.gradoCero A (doble_valido S hS) (doble_conexo S hS)
    (doble_coste S hS)
  have ha : gradoSitios A = m+1+(l+1) := by
    unfold gradoSitios
    rw [ht,sum_empty,add_zero]
    change (∑ i : Fin 2, (A.orden i + 1)) = _
    rw [Fin.sum_univ_two]
    rfl
  have he (I : Finset ℕ) : localiza (fichasRed (toma E I) D i) ↔ m ∈ I ∧ l ∈ I := by
    have hh (k : Fin D.q) : (fichasRed (toma E I) D i).orden k =
        if A.orden k ∈ I then 0 else 1 := by
      dsimp only [A]
      obtain ⟨_,_,_,_,_⟩ := i
      rfl
    constructor
    · intro h
      have h0 := h.1 (d0 S)
      have h1 := h.1 (d1 S)
      rw [hh] at h0 h1
      simpa [m,l] using And.intro h0 h1
    · intro h
      refine ⟨fun k => ?_,?_⟩
      · rw [hh]
        rcases doble_cub S k with rfl|rfl
        · exact if_pos h.1
        · exact if_pos h.2
      · intro v hv
        rw [ht] at hv
        simp at hv
  have ht' : grados (fichasRed E) D i = (gradoSitios A,gradoAuxiliar A) := rfl
  have chooser (z : ℂ) :
      (if m+1+(l+1) = 3 then z else 0) =
        (if m ∈ ({0,1} : Finset ℕ) ∧ l ∈ ({0,1} : Finset ℕ) then z else 0) -
        (if m ∈ ({0} : Finset ℕ) ∧ l ∈ ({0} : Finset ℕ) then z else 0) -
        (if m ∈ ({1} : Finset ℕ) ∧ l ∈ ({1} : Finset ℕ) then z else 0) := by
    simp only [mem_insert,mem_singleton]
    split_ifs <;> first | omega | ring
  let z := (redAbierta X D).peso i
  change (if grados (fichasRed E) D i = (3,0) then z else 0) =
    (if localiza (fichasRed (toma E {0,1}) D i) then z else 0) -
    (if localiza (fichasRed (toma E {0}) D i) then z else 0) -
    (if localiza (fichasRed (toma E {1}) D i) then z else 0)
  simp only [ht',ha,hg,Prod.mk.injEq,he,and_true]
  exact chooser z

def entradaSitio (k : ℕ) (u : Fin n × Fin n) :=
  ((2*r:ℝ):ℂ)^(k+1) * jet (ReinasMetas.Exterior.sitio (catalogo n U) L (viva L Y.x)
    (∅ : Finset Fam) u.1 u.2 ()) (k+1)

theorem leeSitio (I : Finset ℕ) (hI : I ⊆ range (ordenInsercion J n))
    (F : Finset Fam) (u : Fin n × Fin n) :
    sitioLeido (toma (Balance.motor Y).etiquetas I) F u.1 u.2 =
      ∑ k ∈ I, entradaSitio Y k u := by
  let y := ReinasMetas.Exterior.sitio (catalogo n U) L (viva L Y.x) F u.1 u.2
  let P := jetsPaq (2*r) (ordenInsercion J n) univ y
  change (∑ b ∈ P.claves with (if b.1 ∈ I then 0 else (1:ℕ)) = 0, P.peso b) = _
  rw [sum_filter]
  simp only [P,jetsPaq,sum_product,Fintype.sum_unique]
  have hf : (range (ordenInsercion J n)).filter (fun k => k ∈ I) = I := by
    ext k
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hI h,h⟩⟩
  have hg (k : ℕ) : (if k ∈ I then 0 else (1:ℕ)) = 0 ↔ k ∈ I := by simp
  simp only [hg]
  rw [← sum_filter,hf]
  rfl

theorem evaluaDoble (I : Finset ℕ) (hI : I ⊆ range (ordenInsercion J n))
    (S : Finset Fam) (hS : Cubica S) :
    ReinasTerna.Puerto.lectura (toma (Balance.motor Y).etiquetas I) (dobleCerrado S) =
    ((-1:ℂ)^S.card / 2) * ∑ u, (∑ k ∈ I, entradaSitio Y k u)^2 := by
  let D := dobleCerrado S
  let T := (Balance.motor Y).T
  let E := toma (Balance.motor Y).etiquetas I
  let lam : Fin D.m → ℤ := fun k => Fin.elim0 k
  haveI : IsEmpty (Fin D.m) := inferInstanceAs (IsEmpty (Fin 0))
  have hpi : Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k)) = {lam} := by
    ext l
    simp only [Fintype.mem_piFinset,IsEmpty.forall_iff,true_iff,mem_singleton]
    funext k
    exact isEmptyElim k
  have hm : D.lineasMarca T = {0} := rfl
  have hf : Paralelas.factor T D = 1/2 := by
    have hpf : D.pesoMarca T = 1 := by simp [Diagrama.pesoMarca,D,dobleCerrado]
    have hq : D.q = 2 := rfl
    have h0 : D.m = 0 := rfl
    unfold Paralelas.factor
    rw [hpf,Fintype.prod_empty,hq,h0]
    norm_num [Nat.factorial]
  rw [casillaDoble _ S hS,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  change termino E D (fun _ => u) = _
  unfold termino
  rw [hpi,sum_singleton,hm,sum_singleton,hf]
  have he (i : Fin D.q) : sitioLeido E (D.dirs i) u.1 u.2 = ∑ k ∈ I, entradaSitio Y k u :=
    leeSitio Y I hI _ u
  have hp (F) (hF : F ∈ S) :
      parLeido E D (fun _ => u) lam 0 (.sitio 0 F) = -1 := by
    rw [evalua]
    simp [entrada,ReinasTerna.Puerto.orienta,Diagrama.entrada,D,Puerto.esNudo,
      Diagrama.lineaP,dobleCerrado,hF,delta]
  have hpr : D.primeros = S.image (Puerto.sitio 0) := doble_primeros S
  rw [prod_congr rfl (fun i _ => he i),prod_const,card_univ,Fintype.card_fin,hpr,
    prod_image (fun _ _ _ _ e => by cases e; rfl),prod_congr rfl hp,prod_const,
    show D.q = 2 from rfl]
  ring


def v (a : Finset ℕ) := jet (viva L Y.x a) 2

def cruce := ∑ u : Fin n × Fin n,
  (if cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L then v Y (cuatro u.1 u.2) else 0) *
    ReinasRetorno.Marca.sitio Y u

theorem dobles (h : 2 ≤ ordenInsercion J n) :
    cerrados Y = -3 * (((2*r:ℝ):ℂ)^3 * cruce Y) := by
  have h0 : ({0} : Finset ℕ) ⊆ range (ordenInsercion J n) :=
    singleton_subset_iff.mpr (mem_range.mpr (by omega))
  have h1 : ({1} : Finset ℕ) ⊆ range (ordenInsercion J n) :=
    singleton_subset_iff.mpr (mem_range.mpr h)
  have h2 : ({0,1} : Finset ℕ) ⊆ range (ordenInsercion J n) :=
    insert_subset (singleton_subset_iff.mp h0) h1
  rw [cerrados,inventario,sum_image inyectiva.injOn]
  have he : (-3:ℂ) = (∑ S ∈ cubicas, (-1:ℂ)^S.card / 2) * 2 := by
    rw [ReinasSaldo.Base.multiplicidad]
    norm_num
  rw [he,sum_mul,sum_mul]
  refine sum_congr rfl fun S hs => ?_
  have hS : Cubica S := (mem_filter.mp hs).2
  rw [dupla _ S hS,evaluaDoble Y _ h2 S hS,evaluaDoble Y _ h0 S hS,evaluaDoble Y _ h1 S hS]
  simp only [cruce,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun u _ => ?_
  have h₀ : entradaSitio Y 0 u = ((2*r:ℝ):ℂ) * ReinasRetorno.Marca.sitio Y u := by
    unfold entradaSitio ReinasRetorno.Marca.sitio ReinasMetas.Exterior.sitio
    split <;> simp [dx,jetSig,jetCero,dslope_same]
  have h₁ : entradaSitio Y 1 u = ((2*r:ℝ):ℂ)^2 *
      (if cuatro u.1 u.2 ∈ fibrasFila (catalogo n U) L then v Y (cuatro u.1 u.2) else 0) := by
    unfold entradaSitio ReinasMetas.Exterior.sitio
    split <;> simp [v,jetNulo]
  rw [sum_insert (by decide : (0:ℕ) ∉ ({1} : Finset ℕ)),sum_singleton,sum_singleton,h₀,h₁]
  ring

end Dobles

section Cruces
open ReinasMascara (cuatro cardCuatro)
open ReinasRetorno.Marca (masas)
open ReinasFisica.Ordinarios (contacto hastaCuatro)

theorem enCruce :
    let I := fibrasFila (catalogo n U) L
    let z := ReinasRetorno.Marca.masas Y
    cruce Y = ∑ a ∈ I, ∑ e ∈ I, contacto n (a ∩ e) * v Y a * z e := by
  intro I z
  have he (u : Fin n × Fin n) (a : Finset ℕ) (ha : a ∈ I) : cuatro u.1 u.2 ⊆ a ↔ a = cuatro u.1 u.2 := by
    refine ⟨fun h => (eq_of_subset_of_card_le h ?_).symm,fun h => by rw [h]⟩
    rw [cardCuatro]
    exact hastaCuatro ha
  let f (u : Fin n × Fin n) (a e : Finset ℕ) :=
    (if cuatro u.1 u.2 ⊆ a ∩ e then (1:ℂ) else 0) * v Y a * z e
  have paso (u : Fin n × Fin n) :
      (if cuatro u.1 u.2 ∈ I then v Y (cuatro u.1 u.2) else 0) *
        ReinasRetorno.Marca.sitio Y u = ∑ a ∈ I, ∑ e ∈ I, f u a e := by
    have aux (a) (ha : a ∈ I) (e) (he' : e ∈ I) : f u a e =
        (if a = cuatro u.1 u.2 then v Y a else 0) * (if e = cuatro u.1 u.2 then z e else 0) := by
      have hx : cuatro u.1 u.2 ⊆ a ∩ e ↔ a = cuatro u.1 u.2 ∧ e = cuatro u.1 u.2 :=
        ⟨fun h => ⟨(he u a ha).mp (h.trans inter_subset_left),
          (he u e he').mp (h.trans inter_subset_right)⟩,
          fun h => subset_inter ((he u a ha).mpr h.1) ((he u e he').mpr h.2)⟩
      unfold f
      simp only [hx]
      by_cases h : a = cuatro u.1 u.2 <;> by_cases h' : e = cuatro u.1 u.2 <;>
        simp [h,h']
    rw [sum_congr rfl (fun a ha => sum_congr rfl (aux a ha))]
    simp only [← mul_sum,← sum_mul]
    simp [I,z,ReinasRetorno.Marca.sitio,ReinasRetorno.Marca.masas]
  rw [cruce,sum_congr rfl (fun u _ => paso u),sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [contacto,sum_mul,f]


theorem alMargen {i : ℕ} (hi : i ∈ L) :
    let I := fibrasFila (catalogo n U) L
    let W := columnasGram (columna n) (viva L Y.x)
    (∑ j ∈ soporte n L, jetDos I W (nombre n i) j * DobleTraza.H I W j (nombre n i)) =
      ∑ a ∈ I, ∑ e ∈ I, if i ∈ a ∩ e then
        ((a ∩ e).card:ℂ) * v Y a * masas Y e else 0 := by
  intro I W
  let A := catalogo n U
  let x := viva L Y.x
  let y := fun a : Finset ℕ => if i ∈ a then v Y a else 0
  let z := fun e : Finset ℕ => if i ∈ e then masas Y e else 0
  have he : (∑ j ∈ soporte n L, jetDos I W (nombre n i) j * DobleTraza.H I W j (nombre n i)) =
      Pares.bilineal A L y z := by
    rw [Pares.contrae,soporte,sum_image (inyectivo n).injOn]
    refine sum_congr rfl fun j _ => ?_
    have h2 : jetDos I W (nombre n i) (nombre n j) =
        Cuadrado.H n A L (Segunda.pendiente x) (nombre n i) (nombre n j) :=
      sum_congr rfl fun a _ => Segunda.gram n x _ _ a
    rw [h2]
    change _ * Cuadrado.H n A L x (nombre n j) (nombre n i) = _
    have hi' : Pares.proyecta A L (dx (Segunda.pendiente x) 0) i = 0 := Segunda.conserva Y hi
    have hi'' : Pares.proyecta A L (dx x 0) i = 0 := Margenes.derivada Y hi
    rw [Cuadrado.simetria n A L x (nombre n j),Cuadrado.entrada n i j hi',Cuadrado.entrada n i j hi'']
    have hy (a) : v Y a = dx (Segunda.pendiente x) 0 a := Segunda.segundo (x a)
    simp only [Pares.proyecta,y,z,hy]
    rfl
  rw [he]
  unfold Pares.bilineal
  refine sum_congr rfl fun a _ => sum_congr rfl fun e _ => ?_
  by_cases ha : i ∈ a <;> by_cases he' : i ∈ e <;> simp [ha,he',y,z]

theorem enMixta :
    let I := fibrasFila (catalogo n U) L
    mixta Y = ∑ a ∈ I, ∑ e ∈ I,
      ((a ∩ e).card:ℂ) * (((a ∩ e).card - 1:ℕ):ℂ) * v Y a * masas Y e := by
  intro I
  let A := catalogo n U
  have h0 : Pares.bilineal A L (v Y) (masas Y) = 0 := by
    rw [Pares.contrae]
    refine sum_eq_zero fun i hi => ?_
    have hi' : Pares.proyecta A L (masas Y) i = 0 := Margenes.derivada Y hi
    rw [hi',mul_zero]
  conv_lhs => rw [← sub_zero (mixta Y),← h0]
  dsimp only [mixta,soporte,Pares.bilineal]
  have hM := sum_congr rfl (fun i hi => alMargen Y hi)
  dsimp only [soporte] at hM
  rw [sum_image (inyectivo n).injOn,hM,sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  have hm : a ∩ e ⊆ L := inter_subset_left.trans (mem_filter.mp ha).2
  have hf : L.filter (fun k => k ∈ a ∩ e) = a ∩ e := by
    ext k
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hm h,h⟩⟩
  rw [← sum_filter,hf,sum_const,nsmul_eq_mul]
  by_cases h : 1 ≤ (a ∩ e).card
  · rw [Nat.cast_sub h,Nat.cast_one]
    ring
  simp [show (a ∩ e).card = 0 by omega]

def pares :=
  let I := fibrasFila (catalogo n U) L
  ∑ a ∈ I, ∑ e ∈ I, (((a ∩ e).card - 1:ℕ):ℂ) * v Y a * masas Y e

theorem combinado : mixta Y - 6 * cruce Y = 2 * pares Y := by
  rw [enMixta,enCruce]
  dsimp only [pares]
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun a ha => ?_
  rw [mul_sum,← sum_sub_distrib,mul_sum]
  refine sum_congr rfl fun e he => ?_
  rw [Ordinarios.unCruce ha he]
  by_cases h : 2 ≤ (a ∩ e).card
  · rcases ReinasTransferencias.Marca.dosAnchos ha he h with h₂ | h₄
    · norm_num [h₂]
      ring
    · norm_num [h₄]
      ring
  rw [if_neg (by omega),show (a ∩ e).card - 1 = 0 by omega]
  simp

end Cruces

theorem motor (h : 3 ≤ ordenInsercion J n) :
    lee (serieU (Balance.motor Y) 3) 3 0 =
      ((2*r:ℝ):ℂ)^3 * (pares Y - cubica Y / 6) + abiertos Y := by
  rw [separa Y h,dobles Y (by omega)]
  linear_combination (((2*r:ℝ):ℂ)^3 / 2) * combinado Y

section Matrices

theorem cubo {ι : Type} (I : Finset ι) (M : Matrix I I ℂ) (f : ι → ι → ℂ)
    (h : ∀ i j, M i j = f i j) :
    Matrix.trace (M * (M * M)) =
      ∑ i ∈ I, ∑ j ∈ I, ∑ k ∈ I, f i j * f j k * f k i := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.mul_apply,mul_sum,h,univ_eq_attach]
  simp only [← mul_assoc]
  rw [← sum_attach I (fun i => ∑ j ∈ I, ∑ k ∈ I, f i j * f j k * f k i)]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_attach I (fun j => ∑ k ∈ I, f i j * f j k * f k i)]
  exact sum_congr rfl fun j _ => sum_attach I (fun k => f i j * f j k * f k i)

theorem ciclica {ι κ : Type} [Fintype ι] [Fintype κ] (A : Matrix ι κ ℂ) (B : Matrix κ ι ℂ) :
    Matrix.trace ((A * B) * ((A * B) * (A * B))) =
      Matrix.trace ((B * A) * ((B * A) * (B * A))) := by
  rw [Matrix.mul_assoc A B,Matrix.trace_mul_comm A]
  simp only [Matrix.mul_assoc]

def conAnchos (I : Finset (Finset ℕ)) (u : Finset ℕ → ℂ) :=
  ∑ a ∈ I, ∑ b ∈ I, ∑ e ∈ I,
    (((a ∩ b).card:ℂ)*u a) * (((b ∩ e).card:ℂ)*u b) * (((e ∩ a).card:ℂ)*u e)

theorem triangulo :
    cubica Y = conAnchos (fibrasFila (catalogo n U) L) (dx (viva L Y.x) 0) := by
  let I := fibrasFila (catalogo n U) L
  let u := dx (viva L Y.x) 0
  let H := Cuadrado.H n (catalogo n U) L (viva L Y.x)
  let A : Matrix L I ℂ := fun i a => if i.val ∈ a.val then 1 else 0
  let B : Matrix I L ℂ := fun a i => if i.val ∈ a.val then u a else 0
  have hA (i j : L) : (A*B) i j = H (nombre n i) (nombre n j) := by
    have hh : Pares.proyecta (catalogo n U) L u j = 0 := Margenes.derivada Y j.property
    rw [Matrix.mul_apply,univ_eq_attach]
    unfold H
    rw [Cuadrado.simetria,Cuadrado.entrada n _ _ hh]
    simp only [A,B,ite_mul,zero_mul,one_mul]
    exact sum_attach I (fun a => if i.val ∈ a then (if j.val ∈ a then u a else 0) else 0)
  have hB (a e : I) : (B*A) a e = ((a.val ∩ e.val).card:ℂ) * u a := by
    rw [Matrix.mul_apply,univ_eq_attach]
    have hm : a.val ∩ e.val ⊆ L := inter_subset_left.trans (mem_filter.mp a.property).2
    have hf : L.filter (fun i => i ∈ a.val ∩ e.val) = a.val ∩ e.val := by
      ext i
      exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hm h,h⟩⟩
    have he (i : L) : B a i * A i e = if i.val ∈ a.val ∩ e.val then u a else 0 := by
      by_cases h : i.val ∈ a.val <;> by_cases k : i.val ∈ e.val <;> simp [A,B,h,k]
    rw [sum_congr rfl (fun i _ => he i),
      sum_attach L (fun i => if i ∈ a.val ∩ e.val then u a else 0),
      ← sum_filter,hf,sum_const,nsmul_eq_mul]
  dsimp only [cubica,soporte]
  simp only [sum_image (inyectivo n).injOn]
  exact (cubo L (A*B) (fun i j => H (nombre n i) (nombre n j)) hA).symm.trans
    ((ciclica A B).trans (cubo I (B*A) (fun a e : Finset ℕ => ((a ∩ e).card:ℂ) * u a) hB))

end Matrices

section Escala
open ReinasTerna.Puerto
open ReinasRetorno.Marca (escalaPar)

def posicion (Y : DatosRama n s J p b B K r U L R C w) (D : Diagrama)
    (pos : Fin D.q → Fin n × Fin n) :=
  let T := (Balance.motor Y).T
  ∑ lam ∈ Fintype.piFinset (fun k : Fin D.m => T.lineas (D.fam k)),
    Paralelas.factor T D *
      ((∏ i : Fin D.q, ReinasRetorno.Marca.sitio Y (pos i)) *
      ∏ a ∈ D.primeros,
        entrada T D pos lam 0 a (ReinasRetorno.Marca.nucleo Y (primero D) a))

theorem sitioTercero (h : 0 < ordenInsercion J n) (hv : D.Valido)
    (hm : D.marca = none) (hd : admite D) (pos : Fin D.q → Fin n × Fin n) :
    termino (Balance.motor Y).etiquetas D pos = ((2*r:ℝ):ℂ)^3 * posicion Y D pos := by
  let T := (Balance.motor Y).T
  let W := (enlaces D).erase (primero D)
  have ht : W.card + D.q = 3 := by
    have he : primero D ∉ enlaces D := fun h => sinMarca hv hm h rfl
    rw [show W = enlaces D from erase_eq_of_not_mem he,add_comm]
    exact hd.1
  have hw : D.primeros.filter (fun a => a ∈ W) = W := by
    ext a
    exact mem_filter.trans (and_iff_right_of_imp (fun h => by
      obtain ⟨hp,_,ho⟩ := mem_filter.mp (mem_of_mem_erase h)
      exact mem_filter.mpr ⟨hp,ho⟩))
  have he : (∏ a ∈ D.primeros, if a ∈ W then ((2*r:ℝ):ℂ) else 1) =
      ((2*r:ℝ):ℂ)^W.card := by rw [← prod_filter,hw,prod_const]
  have hs (i : Fin D.q) :
      sitioLeido (Balance.motor Y).etiquetas (D.dirs i) (pos i).1 (pos i).2 =
      ((2*r:ℝ):ℂ) * ReinasRetorno.Marca.sitio Y (pos i) := by
    rw [sitioRama Y h _ (pos i)]
    simp [sitioFisico,ReinasRetorno.Marca.sitio,mul_ite]
  have hu : D.lineasMarca T = {0} := by rw [Diagrama.lineasMarca,hm]
  dsimp only [posicion,termino]
  rw [mul_sum]
  refine sum_congr rfl fun lam _ => ?_
  rw [hu,sum_singleton,prod_congr rfl (fun i _ => hs i),prod_mul_distrib,prod_const,
    card_univ,Fintype.card_fin]
  simp only [evalua,campoRama Y h]
  rw [prod_congr rfl (fun a ha => escalaPar Y (T:=T) pos lam 0 a ha),prod_mul_distrib,
    he,← ht,pow_add]
  ring

def configuracion (D : Diagrama) :=
  if h : D.q = 0 then posicion Y D (fun i => False.elim (by have := i.isLt; omega))
  else ∑ u : Fin n × Fin n, posicion Y D (fun _ => u)

def finitos := ∑ D ∈ unos (Balance.motor Y).T, configuracion Y D

theorem escala (h : 0 < ordenInsercion J n) :
    abiertos Y = ((2*r:ℝ):ℂ)^3 * finitos Y := by
  rw [abiertos,finitos,mul_sum]
  refine sum_congr rfl fun D hD => ?_
  obtain ⟨hD,hd⟩ := mem_filter.mp hD
  obtain ⟨hv,_,hm,_⟩ := ((sumasFinitas 1 (Balance.motor Y).T).1.choose_spec.1 D).mp hD
  unfold configuracion
  split
  · rename_i hq
    rw [desarma]
    let pos : Fin D.q → Fin n × Fin n := fun i => False.elim (by have := i.isLt; omega)
    change (∑ p : Fin D.q → Fin n × Fin n, termino (Balance.motor Y).etiquetas D p) = _
    rw [sum_eq_single_of_mem pos (mem_univ _)]
    · exact sitioTercero Y h hv hm hd pos
    · intro p _ hp
      exact (hp (funext fun i => by have := i.isLt; omega)).elim
  · rename_i hq
    have hx : D.xb = 0 := by simp [Diagrama.xb,hm]
    have ha : apto D := ⟨hd.2.2.2 (by omega),by rw [hx,add_zero,add_comm]; exact hd.1,hd.2.1⟩
    rw [casilla _ hv (by omega) ha,mul_sum]
    exact sum_congr rfl fun _ _ => sitioTercero Y h hv hm hd _

end Escala

end
end ReinasTriple.Catalogo
