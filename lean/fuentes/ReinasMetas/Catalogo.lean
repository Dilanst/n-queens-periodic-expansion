import ReinasMetas.Puertos
namespace ReinasMetas.Puertos
open Finset ReinasRecorte ReinasCorrespondencia ReinasExtraccion ReinasInserta
open ReinasMarca ReinasUnica ReinasComponentes ReinasDiscos ReinasCoste
open scoped Classical
noncomputable section
set_option maxHeartbeats 3800000
variable {D : Diagrama} {T : Tablero} {X : Campos T}

/-- En ausencia de nombres, el grado auxiliar y el coste original coinciden.
    Esto no presupone ninguna identidad de la expansión de la marca. -/
theorem sinNombresCoste (A : Ficha D) (hv : D.Valido) (ha : gradoSitios A = 0) :
    D.coste = (gradoAuxiliar A : ℤ) := by
  obtain ⟨h1,h2,h3⟩ := puenteGrados A
  have hq : D.q = 0 := by omega
  have hf : D.f = D.m := by simp [Diagrama.f,hq]
  have hm : (marcaIdentidad A).card = D.xb := by
    by_cases hp : Puerto.marca ∈ D.Puertos
    · have hx := (marca_mem D).mp hp
      cases ht : D.tipo .marca with
      | identidad =>
        have he : Puerto.marca ∉ extremos A := by
          intro he
          have := (mem_filter.mp he).2.1
          rw [ht] at this
          contradiction
        simp [marcaIdentidad,hp,he,Diagrama.xb,hx,ht]
      | campo =>
        have he : Puerto.marca ∈ extremos A :=
          mem_filter.mpr ⟨hp,campoSinSitios A hv ha hp ht⟩
        simp [marcaIdentidad,he,Diagrama.xb,ht]
    · have hx := mt (marca_mem D).mpr hp
      simp [marcaIdentidad,hp,Diagrama.xb,hx]
  have ht := (gradoSinTruncar A hv).1
  rw [libresSinSitios A hv ha,card_range] at ht
  rw [Diagrama.coste,hf,rangoVacio hq]
  omega

theorem lecturaCero (L : Etiquetas X) (hv : D.Valido) {j : ℕ} (hj : D.coste = (j:ℤ)) :
    porGrados (redAbierta X D) (grados (fichasRed L) D) 0 j =
    contraccionZ D (sitioZ L) (campoZ L) 0 := by
  have H := jetGenera (redAbierta X D) (fun i => (grados (fichasRed L) D i).1) 0
  rw [jetCero] at H
  rw [← desarmaRed L D,H]
  unfold porGrados
  refine sum_congr (filter_congr ?_) (fun _ _ => rfl)
  intro i _
  change (gradoSitios (fichasRed L D i), gradoAuxiliar (fichasRed L D i)) = (0,j) ↔
    gradoSitios (fichasRed L D i) = 0
  constructor
  · exact fun h => (Prod.mk.inj h).1
  intro h
  have hh := sinNombresCoste _ hv h
  rw [h,show gradoAuxiliar (fichasRed L D i) = j by omega]

theorem costeDistinto (L : Etiquetas X) (j : ℕ) (hne : j ≠ 1) :
    conMarca X (grados (fichasRed L)) j 0 1 = 0 := by
  unfold conMarca redes
  refine sum_eq_zero fun D hd => ?_
  obtain ⟨hv,_,_,hc⟩ := ((sumasFinitas j T).2.choose_spec.1 D).mp hd
  unfold porGrados
  refine sum_eq_zero fun i hi => ?_
  obtain ⟨h₀,h₁⟩ := Prod.mk.inj (show (gradoSitios (fichasRed L D i),
    gradoAuxiliar (fichasRed L D i)) = (0,1) from (mem_filter.mp hi).2)
  have hh := sinNombresCoste _ hv h₀
  omega

theorem inventario (L : Etiquetas X) :
    conMarca X (grados (fichasRed L)) 1 0 1 =
    ∑ u ∈ buenas, contraccionZ (arma u) (sitioZ L) (campoZ L) 0 := by
  have hs : buenas.image arma ⊆ (sumasFinitas 1 T).2.choose := by
    intro D hd
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hd
    exact ((sumasFinitas 1 T).2.choose_spec.1 _).mpr (realizado hu)
  unfold conMarca redes
  rw [← sum_subset hs, sum_image inyectiva.injOn]
  · exact sum_congr rfl fun u hu => lecturaCero L (realizado hu).1 (realizado hu).2.2.2
  · intro D hd hout
    obtain ⟨hv,_,hm,_⟩ := ((sumasFinitas 1 T).2.choose_spec.1 D).mp hd
    unfold porGrados
    refine sum_eq_zero fun i hi => ?_
    obtain ⟨h₀,h₁⟩ := Prod.mk.inj (show (gradoSitios (fichasRed L D i),
      gradoAuxiliar (fichasRed L D i)) = (0,1) from (mem_filter.mp hi).2)
    exact (hout (captura _ hv hm h₀ h₁)).elim

theorem inventarioMotor {s : ℕ} {K : ℝ} (M : Motor s K) :
    lee (serieV M 3) 0 1 = (s:ℂ) *
    ∑ u ∈ buenas, contraccionZ (arma u) (sitioZ M.etiquetas) (campoZ M.etiquetas) 0 := by
  simp only [serieV,leeDilata,ReinasUnica.pos,leeFin,leeDos,ordenes,pow_one]
  rw [sum_eq_single 0]
  · exact congrArg ((s:ℂ) * ·) (inventario M.etiquetas)
  · intro i _ hi; exact costeDistinto _ _ (by omega)
  · simp

/-- Entrada con la orientación real del catálogo. -/
def salida (T : Tablero) (a : Tipo) (u v : ReinasExtraccion.Linea) : ℝ :=
  if a = .identidad then ReinasCoste.delta u v else -T.d v u

theorem prodCubo (T : Tablero) (t : Fin 3) (F G : Fam) (a : Tipo)
    (p : Fin (cubo t F G a).q → Fin T.n × Fin T.n)
    (l : Fin (cubo t F G a).m → ℤ) (j : ℤ) :
    (∏ pp ∈ (cubo t F G a).primeros, (cubo t F G a).entrada T p l j pp) =
      salida T a (F,l ⟨0,by exact Nat.zero_lt_one⟩) (G,j) *
        T.d (F,l ⟨0,by exact Nat.zero_lt_one⟩) (F,l ⟨0,by exact Nat.zero_lt_one⟩) := by
  obtain ⟨hm,hx,hy,hz,km,kx,ky,kz⟩ := tablas t F G a
  have hn : punta t ≠ y t := by
    unfold punta; split
    · exact (distintos t).1
    · simp [y]
  rw [primeros,prod_insert (by simpa using hn),prod_singleton]
  unfold punta
  split <;> cases a <;>
    simp only [Diagrama.entrada,hx,hm,hy,kx,km,ky] <;>
    simp [salida,Diagrama.lineaP,cubo,Puerto.esNudo,x,y,z,ReinasCoste.delta,eq_comm]

theorem sumaUno (S : Finset ℤ) (f : ℤ → ℝ) :
    (∑ l ∈ Fintype.piFinset (fun _ : Fin 1 => S), f (l 0)) = ∑ i ∈ S, f i := by
  refine sum_bij (fun l _ => l 0) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro l hl;exact Fintype.mem_piFinset.mp hl 0
  · intro x _ y _ e; funext i;rw [Subsingleton.elim i 0];exact e
  · intro i hi; exact ⟨fun _ => i,Fintype.mem_piFinset.mpr (fun _ => hi),rfl⟩

def escalaC (T : Tablero) := pesoNudo 3 * (1 / (2 * T.s))

theorem pesoCrudo (T : Tablero) (t : Fin 3) (F G : Fam) (a : Tipo) :
    valor T (cubo t F G a) =
    ∑ i ∈ T.lineas F, ∑ j ∈ T.lineas G,
      escalaC T * (salida T a (F,i) (G,j) * T.d (F,i) (F,i)) := by
  unfold valor
  simp_rw [prodCubo]
  have hf : (fun κ : Fin (cubo t F G a).m => T.lineas ((cubo t F G a).fam κ)) =
      (fun _ : Fin 1 => T.lineas F) := by
    funext κ; change Fin 1 at κ;rw [Subsingleton.elim κ 0];rfl
  have hp : (∏ κ : Fin (cubo t F G a).m, pesoNudo ((cubo t F G a).puertos κ)) =
      pesoNudo 3 := by
    change (∏ κ : Fin 1, pesoNudo ((cubo t F G a).puertos κ)) = _
    rw [Fin.prod_univ_one];rfl
  haveI : IsEmpty (Fin (cubo t F G a).q) := inferInstanceAs (IsEmpty (Fin 0))
  simp only [prod_of_isEmpty,hf,hp,one_mul, Fintype.sum_unique]
  have hr : (1 / (((cubo t F G a).q.factorial : ℝ) * (cubo t F G a).m.factorial)) = 1 := by
    norm_num [cubo,Nat.factorial]
  rw [hr,one_mul]
  exact sumaUno (T.lineas F) (fun i => ∑ j ∈ T.lineas G,
      escalaC T * (salida T a (F,i) (G,j) * T.d (F,i) (F,i)))

def lineas (T : Tablero) (F : Fam) := (T.lineas F).image (fun i => (F,i))
def axial (T : Tablero) := lineas T .R ∪ lineas T .C
def origenT (T : Tablero) := dTorres (lineas T .R) (lineas T .C) T.s

theorem dis (T : Tablero) : Disjoint (lineas T .R) (lineas T .C) := by
  apply disjoint_left.mpr
  intro i hi hj
  obtain ⟨j,_,rfl⟩ := mem_image.mp hi
  obtain ⟨k,_,h⟩ := mem_image.mp hj
  cases h

theorem cant (T : Tablero) (F : Fam) : (lineas T F).card = (T.lineas F).card :=
  card_image_of_injective _ (fun _ _ e => (Prod.mk.inj e).2)

def parT (T : Tablero) (u v : ReinasExtraccion.Linea) : ℝ :=
  (ReinasCoste.delta u v - T.d v u) * T.d u u

theorem tipos (T : Tablero) (t : Fin 3) (F G : Fam) :
    (∑ a ∈ ({Tipo.campo,Tipo.identidad} : Finset Tipo),
      if (a = .identidad → F = G) then valor T (cubo t F G a) else 0) =
    escalaC T * ∑ i ∈ T.lineas F, ∑ j ∈ T.lineas G, parT T (F,i) (G,j) := by
  by_cases h : F = G
  · simp only [sum_insert (show Tipo.campo ∉ ({Tipo.identidad} : Finset Tipo) by simp),
      sum_singleton,h,implies_true,if_true,pesoCrudo,mul_sum,← sum_add_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [salida,parT]; ring
  · simp only [sum_insert (show Tipo.campo ∉ ({Tipo.identidad} : Finset Tipo) by simp),
      sum_singleton,ne_eq,reduceCtorEq, false_implies,true_implies,if_true,if_neg h,add_zero,
      pesoCrudo,mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp [salida,parT,ReinasCoste.delta,h]

theorem ejeSuma (T : Tablero) (f : ReinasExtraccion.Linea → ℝ) :
    (∑ G ∈ ({Fam.R,Fam.C} : Finset Fam), ∑ i ∈ T.lineas G, f (G,i)) =
      ∑ u ∈ axial T, f u := by
  rw [axial,sum_union (dis T),sum_insert (by simp),sum_singleton,lineas,lineas,
    sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2),
    sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]

theorem sumaF (T : Tablero) (hd : T.d = origenT T) :
    (∑ F : Fam, ∑ G ∈ ({Fam.R,Fam.C} : Finset Fam),
       ∑ i ∈ T.lineas F, ∑ j ∈ T.lineas G, parT T (F,i) (G,j)) =
    ∑ i ∈ axial T, ∑ j ∈ axial T, contraccionPar (lineas T .R) (lineas T .C) T.s i j := by
  have hu (i j : ReinasExtraccion.Linea) : parT T i j =
      contraccionPar (lineas T .R) (lineas T .C) T.s i j := by
    unfold parT contraccionPar
    rw [hd,origenT,simetriaTorres (dis T) T.s j i]
  rw [← ejeSuma]
  symm
  calc
    _ = ∑ F ∈ ({Fam.R,Fam.C} : Finset Fam), ∑ G ∈ ({Fam.R,Fam.C} : Finset Fam),
          ∑ i ∈ T.lineas F, ∑ j ∈ T.lineas G, parT T (F,i) (G,j) := by
      apply sum_congr rfl
      intro F _
      rw [sum_comm (s:=({Fam.R,Fam.C} : Finset Fam)) (t:=T.lineas F)]
      refine sum_congr rfl fun i _ => ?_
      simp_rw [← hu]
      exact (ejeSuma T (parT T (F,i))).symm
    _ = _ := by
      refine sum_subset (subset_univ _) ?_
      intro F _ hn
      simp only [mem_insert,mem_singleton,not_or] at hn
      refine sum_eq_zero fun G _ => sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
      have r : (F,i) ∉ lineas T .R := by simp [lineas, Ne.symm hn.1]
      have c : (F,i) ∉ lineas T .C := by simp [lineas, Ne.symm hn.2]
      simp [parT,hd,origenT,dTorres,r,c]

theorem sumaCruda (T : Tablero) (hd : T.d = origenT T)
    (hs : 0 < T.s) (hr : ((T.lineas .R).card:ℝ) = T.s) (hc : ((T.lineas .C).card:ℝ) = T.s) :
    T.s * (∑ u ∈ buenas, valor T (arma u)) = 3/8 := by
  have h := masaCubicaExacta (dis T) hs (by rw [cant,hr]) (by rw [cant,hc])
  rw [buenas,sum_filter]
  unfold llaves
  simp only [sum_product,arma,tipos]
  simp only [← mul_sum]
  rw [sumaF T hd]
  unfold masaCubica at h
  simp only [sum_const,card_range,card_univ,Fintype.card_fin,nsmul_eq_mul] at h ⊢
  unfold axial escalaC
  convert h using 1
  ring

theorem aristaInicial (S : Finset ReinasExtraccion.Linea) (E : MatPaq)
    {B H : MatPaq} (β : TramosB B) (δ : GradosH H)
    (L : ℕ) (i j : ReinasExtraccion.Linea) :
    genera (arista S E B H L i j)
      (fun u => gradoPuerto (leeArista S E β δ L i j u)) 0 = totalPaq (E i j) := by
  unfold genera
  simp only [gradoPuerto,longitudArista]
  simp only [arista,unePaq,sum_sigma,sum_range_succ']
  rw [add_comm,← add_zero (totalPaq (E i j))]
  congr 1
  · change (∑ u ∈ (E i j).claves, (E i j).peso u * (0:ℂ)^(0 + elemental.sitios.sum)) = _
    simp [totalPaq,elemental]
  · refine sum_eq_zero fun l _ => sum_eq_zero fun u _ => ?_
    apply mul_eq_zero.mpr
    right
    apply zero_pow
    omega

theorem marcaReal {s : ℕ} {K : ℝ} (M : Motor s K)
    (hd : ∀ i j, campoZ M.etiquetas i j 0 = (origenT M.T i j : ℂ))
    (hs : 0 < M.T.s) (hr : ((M.T.lineas .R).card:ℝ) = M.T.s)
    (hc : ((M.T.lineas .C).card:ℝ) = M.T.s) : lee (serieV M 3) 0 1 = 3/8 := by
  let P := tableroZ M.T (fun _ _ => 0) (origenT M.T)
  have hx : ∀ F i j, sitioZ M.etiquetas F i j 0 = ((0:ℝ):ℂ) := by
    intro F i j
    simp [sitioZ,genera]
  have eq (u : Clave) : contraccionZ (arma u) (sitioZ M.etiquetas) (campoZ M.etiquetas) 0 =
      (valor P (arma u) : ℂ) :=
    contraccionEnReal (a:=fun _ _ => 0) hx hd _
  rw [inventarioMotor]
  simp_rw [eq]
  rw [← Complex.ofReal_sum,← Complex.ofReal_natCast,← M.escala,← Complex.ofReal_mul]
  have h : M.T.s * (∑ u ∈ buenas, valor P (arma u)) = 3/8 :=
    sumaCruda P rfl hs hr hc
  rw [h];norm_num
open ReinasUnica.Bloques

/-- La normalización se exige sobre las líneas axiales de T. Ni los
    sitios de diagonal ni los coeficientes de orden positivo se prescriben. -/
theorem desdeCamposInicial {s : ℕ} {K R r B : ℝ} {ι κ : Type}
    {S R₀ C₀ : Finset ReinasExtraccion.Linea}
    (T : Tablero) (he : T.s = (s:ℝ)) (hs : 1 ≤ T.s)
    (hn : (T.n:ℝ) ≤ K*T.s) (hl : ∀ F, ((T.lineas F).card:ℝ) ≤ K*T.s)
    (hk : 1 ≤ K) (ha : Disjoint R₀ C₀) (hr₀ : (R₀.card:ℝ) ≤ T.s)
    (hc₀ : (C₀.card:ℝ) ≤ T.s)
    (hr : 0 < R) (hp : 0 ≤ r) (hh : (2*r)/R ≤ 1/2) (hb : 0 ≤ B)
    (hu : 2*(2*((2*r)/R)*B) ≤ 1/2) (hk' : 1+8*(2*((2*r)/R)*B) ≤ K)
    (I : Finset ι) (Y : ReinasExtraccion.Linea → ReinasExtraccion.Linea → ι → ℂ → ℂ)
    (h : Incidencias S I Y R B T.s)
    (O : Finset κ) (X : Finset Fam → Fin T.n → Fin T.n → κ → ℂ → ℂ)
    (hd : ∀ F i j, ∀ a ∈ O, DifferentiableOn ℂ (X F i j a) (Metric.closedBall 0 R))
    (hx : ∀ F i j, ∀ z : ℂ, ‖z‖ = R →
      ∑ a ∈ O, ‖X F i j a z - X F i j a 0‖ ≤ B/T.s)
    (N : ℕ) (hR : R₀ = lineas T .R) (hC : C₀ = lineas T .C)
    (ca : ((T.lineas .R).card:ℝ) = T.s) (cb : ((T.lineas .C).card:ℝ) = T.s) :
    let M := desdeCampos T he hs hn hl hk ha hr₀ hc₀ hr hp hh hb hu hk' I Y h O X hd hx N
    lee (serieV M 3) 0 1 = 3/8 := by
  intro M
  apply marcaReal M _ (zero_lt_one.trans_le hs) ca cb
  intro i j
  let H := hPaq (2*r) N I Y
  let δ : GradosH H := fun _ _ q => q.1
  let β := tramosTorres R₀ C₀ T.s
  refine (aristaInicial S (eTorres R₀ C₀ T.s) β δ N i j).trans ?_
  change totalPaq (atomoPaq (dTorres R₀ C₀ T.s i j)) = (origenT T i j : ℂ)
  simp [totalPaq,atomoPaq,hR,hC,origenT]

def PendientePositivo {s : ℕ} {K : ℝ} (M : Motor s K) (b : Serie2) (N G : ℕ) : Prop :=
  (∀ a < N, ∀ g ≤ G, g ≠ 1 → LocalU M (fondoW b) a g) ∧
  (1 ≤ G → ∀ a < N, LeePares M b a) ∧
  (1 ≤ G → ∀ a ∈ Icc 1 N, lee (serieV M (a+3*1)) a 1 = blancoMarca (transformada b) a) ∧
  (∀ a ≤ N, ∀ g ∈ Icc 2 G, LocalV M (fondoW b) (marcaWick b) a g)

theorem recortaMarca {s : ℕ} {K : ℝ} (M : Motor s K) (b : Serie2) (N G : ℕ)
    (h : lee (serieV M 3) 0 1 = 3/8) : PendienteFisico M b N G ↔ PendientePositivo M b N G := by
  constructor
  · rintro ⟨u,p,v,q⟩
    exact ⟨u,p,fun hg a ha => v hg a (mem_Icc.mp ha).2,q⟩
  · rintro ⟨u,p,v,q⟩
    refine ⟨u,p,fun hg a ha => ?_,q⟩
    rcases Nat.eq_zero_or_pos a with hh|hh
    · subst a
      have h0 : transformada b 0 1 = 0 := by simp [transformada]
      simpa [blancoMarca,filasConexas,h0] using h
    exact v hg a (mem_Icc.mpr ⟨hh,ha⟩)

end
end ReinasMetas.Puertos
