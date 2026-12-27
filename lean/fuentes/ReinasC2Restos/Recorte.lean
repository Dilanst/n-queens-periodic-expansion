import ReinasC2Fisica

/-! Artículo 6, inserción de una hoja de torres. El grado en la
variable de la matriz es el número de aristas prescritas. El orden
de la variable factorial y el coste siguen siendo distintos. -/
namespace ReinasC2Restos.Recorte
open Finset Filter Topology Metric ReinasRecorte ReinasInserta ReinasExtraccion
open ReinasComponentes.Llegada ReinasCorrespondencia ReinasComponentes
open ReinasUnica ReinasMarca ReinasUnica.Bloques
open ReinasOperador (fondo gradoAux costeMax)
open scoped Classical
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 2200

variable {s k n N J G : ℕ} {r K ρ : ℝ} {D : Fin s → Fin s → ℝ}

/-- Las letras de la hoja son los emparejamientos parciales de la
matriz centrada. Cada letra de orden k toca exactamente k ejes por lado. -/
def nivel (D : Fin s → Fin s → ℝ) (k : ℕ) : ℂ :=
  ∑ U ∈ parciales s with U.card = k, ((∏ e ∈ U, centrada D e : ℝ) : ℂ)

def brutaHoja (D : Fin s → Fin s → ℝ) (r : ℝ) (k h : ℕ) : ℂ :=
  if h = k then ((2*r)^k) • nivel D k else 0

theorem constante (D : Fin s → Fin s → ℝ) (r : ℝ) : brutaHoja D r 0 0 = 1 := by
  have h : (parciales s).filter (fun U => U.card = 0) = {∅} := by
    ext U
    simp only [mem_filter,Finset.card_eq_zero,mem_singleton]
    refine and_iff_right_of_imp (fun hu => ?_)
    subst U
    simp [parciales,ejesLibres,Set.InjOn]
  rw [brutaHoja,if_pos rfl,nivel,h]
  simp

/-- Mayorante sobre conjuntos sin repetir. Se usa sobre la suma de
los módulos de toda la matriz, sin un factor adicional por el máximo. -/
theorem subconjuntos {ι : Type} (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i)
    (T : Finset ι) (k : ℕ) :
    (∑ U ∈ T.powersetCard k, ∏ i ∈ U, v i) ≤ (∑ i ∈ T, v i)^k := by
  induction T using Finset.induction_on generalizing k with
  | empty =>
    cases k with
    | zero => simp
    | succ k =>
      rw [powersetCard_eq_empty.mpr (by simp)]
      simp
  | @insert x T hx ih =>
    cases k with
    | zero => simp
    | succ k =>
      have hm (U : Finset ι) (hu : U ∈ T.powersetCard k) : x ∉ U :=
        fun h => hx ((mem_powersetCard.mp hu).1 h)
      have hd : Disjoint (T.powersetCard (k+1)) ((T.powersetCard k).image (insert x)) := by
        refine disjoint_left.mpr ?_
        intro U hu hv'
        obtain ⟨V,_,rfl⟩ := mem_image.mp hv'
        exact hx ((mem_powersetCard.mp hu).1 (mem_insert_self x V))
      have hi : Set.InjOn (fun U : Finset ι => insert x U) ↑(T.powersetCard k) := by
        intro A ha B hb he
        have e := congrArg (fun t : Finset ι => t.erase x) he
        simpa only [erase_insert (hm A ha),erase_insert (hm B hb)] using e
      rw [powersetCard_succ_insert hx,sum_union hd,sum_image hi,sum_insert hx]
      have hp : (∑ U ∈ T.powersetCard k, ∏ i ∈ insert x U, v i) =
          v x * ∑ U ∈ T.powersetCard k, ∏ i ∈ U, v i := by
        rw [mul_sum]
        exact sum_congr rfl fun U hu => prod_insert (hm U hu)
      rw [hp]
      refine (add_le_add (ih (k+1)) (mul_le_mul_of_nonneg_left (ih k) (hv x))).trans ?_
      let m := ∑ i ∈ T, v i
      have h0 : 0 ≤ m := sum_nonneg fun i _ => hv i
      have h1 := pow_le_pow_left₀ h0 (le_add_of_nonneg_left (hv x)) k
      calc
        m^(k+1) + v x * m^k = (v x + m)*m^k := by ring
        _ ≤ (v x + m) * (v x + m)^k := mul_le_mul_of_nonneg_left h1 (add_nonneg (hv x) h0)
        _ = _ := (pow_succ' (v x+m) k).symm

theorem presupuesto (h : ReinasDiscos.Ancla.Clase D K ρ)
    (hf : ∀ i, ∑ j, D i j = 1) (hr : 0 ≤ r) (N : ℕ) :
    Presupuesto (brutaHoja D r) N ((2*r)*(2*1*s)) := by
  intro k _ _
  have hs : 0 < (s:ℝ) := by exact_mod_cast h.tam
  let v := fun e => |centrada D e|
  have hc : ∑ e, v e ≤ 2*s := by
    rw [Fintype.sum_prod_type]
    have hrow (i : Fin s) : (∑ j : Fin s, v (i,j)) ≤ 2 := by
      refine (sum_le_sum (s:=univ) (g:=fun j => D i j + (s:ℝ)⁻¹) ?_).trans ?_
      · intro j _
        exact (abs_sub _ _).trans_eq (by
          rw [abs_of_nonneg (h.entrada i j).1,abs_of_nonneg (by positivity : 0 ≤ (s:ℝ)⁻¹)])
      rw [sum_add_distrib,hf,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
        mul_inv_cancel₀ hs.ne']
      norm_num
    exact (sum_le_sum (fun i _ => hrow i)).trans_eq (by simp [mul_comm])
  have hn : ‖nivel D k‖ ≤ (2*(s:ℝ))^k := by
    unfold nivel
    refine (norm_sum_le _ _).trans ?_
    simp only [Complex.norm_real,Real.norm_eq_abs,Finset.abs_prod]
    have hsub : (parciales s).filter (fun U => U.card = k) ⊆ univ.powersetCard k := by
      intro U hU
      exact mem_powersetCard.mpr ⟨subset_univ _,(mem_filter.mp hU).2⟩
    refine (sum_le_sum_of_subset_of_nonneg (f:=fun U => ∏ e ∈ U, v e) hsub
      (fun U _ _ => prod_nonneg fun e _ => abs_nonneg _)).trans ?_
    exact (subconjuntos v (fun _ => abs_nonneg _) univ k).trans
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) hc k)
  rw [sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [brutaHoja,if_pos rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      mul_one,mul_pow (2*r) (2*(s:ℝ))]
    exact mul_le_mul_of_nonneg_left hn (by positivity)
  intro i _ hi
  simp [brutaHoja,hi]

/-- El factor factorial se extrae por grado antes de tomar el logaritmo. -/
theorem coeficiente (D : Fin s → Fin s → ℝ) (hs : 0 < s) (hk : k ≤ s) :
    jet (polDisco D) k = (fondo s k / fondo s 0) • nivel D k := by
  let Y : Paquete := ⟨Finset (Fin s × Fin s), parciales s, fun U =>
    ((((s:ℝ)^U.card * ∏ e ∈ U, centrada D e) *
      (s-U.card).factorial / s.factorial : ℝ) : ℂ)⟩
  have e := jetGenera Y (fun U : Finset (Fin s × Fin s) => U.card) k
  change jet (genera Y (fun U : Finset (Fin s × Fin s) => U.card)) k = _
  rw [e,nivel,Finset.smul_sum]
  have hs' : 0 < (s:ℝ) := by exact_mod_cast hs
  have hf : 0 < (s.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos s
  have eq (x : ℝ) : ((s:ℝ)^k*x)*((s-k).factorial:ℝ)/s.factorial =
      (fondo s k / fondo s 0)*x := by
    rw [ReinasOperador.valorFondo,ReinasOperador.valorFondo,Nat.sub_zero]
    have he := Real.exp_pos (s:ℝ)
    field_simp
    rw [show (s:ℝ)^s = (s:ℝ)^(s-k)*(s:ℝ)^k from by
      rw [←pow_add,Nat.sub_add_cancel hk]]
    ring
  change (∑ U ∈ parciales s with U.card = k,
    ((((s:ℝ)^U.card * ∏ e ∈ U, centrada D e) *
      (s-U.card).factorial / s.factorial : ℝ) : ℂ)) = _
  refine sum_congr rfl ?_
  intro U hu
  rw [(mem_filter.mp hu).2,eq,Complex.real_smul,Complex.ofReal_mul]

theorem deLaMatriz (D : Fin s → Fin s → ℝ) (hs : 0 < s) (hN : N ≤ s)
    (r : ℝ) (a : ℕ) (ha : a < N) :
    ((2*r)^(a+1)) • coefGermen (fun z => Complex.log (polDisco D z)) a =
      valorTorres (cargaPal (palabrasLog (brutaHoja D r) a)) s := by
  have ho := ReinasC2Filas.Hojas.origen D
  have hz : AnalyticAt ℂ (polDisco D) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Eventually.of_forall fun _ => ?_
    unfold polDisco
    fun_prop
  refine hFDesdeCoeficientes (hz.clog (by simp [ho])) (by simp [ho]) _ ?_ a ha
  intro k _ hk
  have he : (fun z => Complex.exp (Complex.log (polDisco D z))) =ᶠ[𝓝 (0:ℂ)] polDisco D := by
    filter_upwards [hz.continuousAt.eventually_ne (show polDisco D 0 ≠ 0 by simp [ho])]
      with z hne
    exact Complex.exp_log hne
  rw [jetCongr he,coeficiente D hs (hk.trans hN),
    sum_eq_single_of_mem k (mem_range.mpr (Nat.lt_succ_self _))]
  · rw [brutaHoja,if_pos rfl,smul_comm]
  intro i _ hi
  simp [brutaHoja,hi]

/-- La derivada y la marca se reúnen en el numerador antes de dividir.
Se conservan los términos de la marca sin sitios. -/
theorem coincide (M : Motor s K) {b : Serie2} (hb : b 0 0 = 1)
    (hU : Inserta N G (serieU M (N+3*G)) (fondoW b))
    (hV : Une N G (serieV M (N+3*G)) (fondoW b) (marcaWick b)) :
    Recurre b (logRed M) N G := by
  let A := sinMarca M.X (ordenes M) M.ciclos
  obtain ⟨hu,hv⟩ := soportesUV M.X (ordenes M) M.ciclos
    (registradas M.X (fichasRed M.etiquetas)) M.gradoC
  have h1 : Cerca (N+1) G (dos (conContacto momento b))
      ((1 + serieV M (N+3*G))*dos (fondoW b)) := by
    intro a ha g hg
    rw [leeDos,add_mul,one_mul,ReinasUnica.leeSuma,leeDos,← uneSerie.mp hV a ha g hg,leeDos,marcaWick]
    ring
  have he := derivaConjunta (Z:=dos (conContacto momento b)) (F:=serieF M (N+3*G))
    (insertaSerie.mp hU) h1 (pisoEscala s hv (N+3*G)) le_rfl
    (escalaMarca s A hv (le_refl (N+3*G))).deriva
  have ef (i : ℕ) (hi : i < N) (k : ℕ) (hk : k ≤ G) :
      lee (serieF M (N+3*G)) (i+1) k = logRed M i k :=
    totalLee s (cabeMarca hu hv) (le_refl (N+3*G)) i hi k hk
  have hz : conContacto momento b 0 = libreFactor momento := by
    funext g
    cases g <;> simp [conContacto,libreFactor,ReinasOperador.marca,hb]
  refine retiraLibre (T:=momento) (by rw [momentoInicial]; exact one_ne_zero)
    recurrencia (ecuacionDeRed ?_)
  intro a ha g hg
  have hh := he a ha g hg
  rw [leeD,leeDos,leePorD] at hh
  have eq : ((a:ℂ)+1)*conContacto momento b (a+1) g =
      ∑ i ∈ range (a+1), ((i:ℂ)+1)*estrella (logRed M i)
        (conContacto momento b (a-i)) g := by
    rw [hh]
    refine sum_congr rfl fun i hi => ?_
    rw [mem_range] at hi
    unfold estrella
    apply congrArg (((i:ℂ)+1)*·)
    refine sum_congr rfl fun k hk => ?_
    rw [mem_range] at hk
    rw [ef i (by omega) k (by omega),leeDos]
  rw [sum_range_succ,Nat.sub_self,hz,conmuta (logRed M a),add_comm (∑ i ∈ range a, ((i:ℂ)+1)*estrella (logRed M i) (conContacto momento b (a-i)) g)] at eq
  exact eq

/-- Recorte en el tamaño exacto de la hoja. La igualdad se mantiene
con signo hasta que se retiran todos los costes de 0 a J. -/
theorem recorteHoja (M : Motor s K) (hk : 1 ≤ K) {C : ℝ}
    (h : ReinasDiscos.Ancla.Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hr : 0 ≤ r) (hr' : 32*r ≤ 1) (hN : N ≤ s)
    {P : ℂ → ℂ} (hp : AnalyticAt ℂ P 0)
    (hU : Inserta N (gradoAux N J) (serieU M (N+3*gradoAux N J)) (fondoW (brutaHoja D r)))
    (hV : Une N (gradoAux N J) (serieV M (N+3*gradoAux N J))
      (fondoW (brutaHoja D r)) (marcaWick (brutaHoja D r)))
    (hP : CampoConexo M P (fun _ => 0) r J N) :
    ReinasOperador.Recorte N J (baseCoste (baseDiagramas*K^18)) s
      (fun i => ‖coefGermen (desfase (polDisco D) P) i‖ * (2*r)^(i+1)) := by
  let W := fun a => cargaPal (palabrasLog (brutaHoja D r) a)
  let Y := sinMarca M.X (ordenes M) M.ciclos
  let Z := conMarca M.X (ordenes M)
  let V := ReinasRecorte.marca Y Z
  have hs : 0 < (s:ℝ) := by exact_mod_cast h.tam
  have hd := registradas M.X (fichasRed M.etiquetas)
  have ht := soporteFisico M.X (ordenes M) M.ciclos hd M.gradoC N
  have hw (a) (ha : a < N) : Admisible (W a) a s :=
    pagaLog hr zero_le_one (by simpa using hr')
      (longitudesDesdeLetras (presupuesto h hf hr N) ha)
  have hm : DatosCoste N J (baseDiagramas*K^18) s (descarte N J V) := by
    refine desdeAsignaciones (by positivity) hs Y Z ?_ (fun _ _ _ _ => rfl)
    intro j hj _
    rw [← M.escala]
    exact huFisica M.X (ordenes M) M.ciclos hk M.tam M.dom _ _ j hj
  have he := coincide M (constante D r) hU hV
  have hz : AnalyticAt ℂ (polDisco D) 0 := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    refine Eventually.of_forall fun _ => ?_
    unfold polDisco
    fun_prop
  apply recorteFirmado (F:=fun a => valorIns (W a)) (g:=fun a => tablaIns (W a))
    (fun a ha => palabrasAdmisibles ha (hw a ha)) (cotaDeCostes (by positivity) hs hm)
  intro a ha
  have hr0 : desfase (polDisco D) (fun _ => 0) = (fun z => Complex.log (polDisco D z)) := by
    funext z
    simp [desfase, ReinasC2Filas.Hojas.origen]
  have heq : (∑ g ∈ range (gradoAux N J+1), ((1/(s:ℝ))^g) • tablaIns (W a) g) =
      ((2*r)^(a+1)) • coefGermen (relativo P (fun _ => 0)) a +
      ∑ i ∈ range (costeMax N J-J), descarte N J V i a := by
    rw [identificaCampo hP a ha,logCampo,← proyectaPotencial M.X (ordenes M) M.ciclos hd M.gradoC (a+1) J]
    exact (sum_congr rfl fun g hg => identificaG h.tam he a ha g
      (Nat.le_of_lt_succ (mem_range.mp hg))).trans (parteRectangulo ha ht)
  rw [separaCoef (L:=fun _ => 0) hz hp analyticAt_const
      (by simp [ReinasC2Filas.Hojas.origen]),hr0,smul_sub,deLaMatriz D h.tam hN r a ha,
      valorEnFondo (hw a ha) (lt_of_lt_of_le ha hN),heq]
  abel

/-- Sólo dos contrastes de primitivas, sobre el mismo fondo y sin
tomar normas. La activación y la marca usan el mismo inverso finito. -/
def Primitivas (M : Motor s K) (D : Fin s → Fin s → ℝ) (r : ℝ) (N G : ℕ) : Prop :=
  let b := brutaHoja D r
  Cerca N G (aisladoU (fondoW b) (N+1+3*G)) (dz (serieU M (N+3*G))) ∧
  Cerca (N+1) G (aisladoV (fondoW b) (marcaWick b) (N+1+3*G)) (serieV M (N+3*G))

/-- Proyección del catálogo a las variables del potencial de la hoja.
La constante logPlano se resta antes de aplicar tres círculos. -/
theorem catalogo (M : Motor s K) (hk : 1 ≤ K) {C : ℝ}
    (h : ReinasDiscos.Ancla.Clase D C ρ) (hf : ∀ i, ∑ j, D i j = 1)
    (hr : 0 ≤ r) (hr' : 32*r ≤ 1) (hN : N ≤ s)
    {P : ℂ → ℂ} (hp : AnalyticAt ℂ P 0)
    {x : SitiosZ M.T} {d : AristasZ} {c : ℂ → ℂ}
    (hxx : ∀ F i j, Ajuste r N (x F i j) (sitioZ M.etiquetas F i j))
    (hd : ∀ i j, Ajuste r N (d i j) (campoZ M.etiquetas i j))
    (hc : AlRadio r N c (olvidaG M.ciclos))
    (hP : P =ᶠ[𝓝 0] fun z => potencialZ s J (fun _ => 0) c x d z - logPlano s)
    (hM : Primitivas M D r N (gradoAux N J)) :
    ReinasOperador.Recorte N J (baseCoste (baseDiagramas*K^18)) s
      (fun i => ‖coefGermen (desfase (polDisco D) P) i‖ * (2*r)^(i+1)) := by
  have hz : fondoW (brutaHoja D r) 0 0 = 1 := by
    simp [fondoW,brutoInicial,constante]
  obtain ⟨hu,hv⟩ := (dosPrimitivas (N:=N) (G:=gradoAux N J)
    (A:=serieU M (N+3*gradoAux N J)) (B:=serieV M (N+3*gradoAux N J))
    (Z:=marcaWick (brutaHoja D r)) hz).mpr hM
  apply recorteHoja M hk h hf hr hr' hN hp hu hv
  obtain ⟨u,v,hU,hV,he⟩ := campoPorEntradas M (fun _ => 0) J hxx hd hc
  refine ⟨u,v,hU,hV,EventuallyEq.trans ?_ he⟩
  filter_upwards [hP] with z heq
  unfold relativo
  rw [hP.eq_of_nhds,heq]
  ring

end
end ReinasC2Restos.Recorte
