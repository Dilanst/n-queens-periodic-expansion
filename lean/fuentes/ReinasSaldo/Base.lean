import ReinasContraccion

/-! Vacío de grado auxiliar cero y dos sitios. Los costes positivos
obligan a cerrar una arista en el mismo nudo. Las cuatro ternas y el
conjunto completo de familias se suman después de identificar la casilla. -/
namespace ReinasSaldo.Base
open Finset ReinasCoste ReinasExtraccion ReinasCorrespondencia ReinasRecorte
open ReinasEmpareja ReinasNexos ReinasComponentes ReinasDiscos ReinasInserta
open ReinasMetas.Exterior ReinasRefina ReinasRamas ReinasFibras.Insercion
open ReinasFisica ReinasMarca ReinasUnica ReinasUnica.Bloques
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2500

variable {D : Diagrama} {T : Tablero} {X : Campos T}
variable {n s J p : ℕ} {b B K r : ℝ} {U L R C : Finset ℕ}
    {w : Finset ℕ → ℂ → ℂ} (Y : DatosRama n s J p b B K r U L R C w)

/-- Localización previa a cualquier evaluación del campo. -/
theorem positivo (A : Ficha D) (hv : D.Valido) (hc : D.Conexo)
    (hm : D.marca = none) (hj : 0 < D.coste)
    (ha : gradoSitios A = 2) (hg : gradoAuxiliar A = 0) :
    ∃ t u, Puerto.nudo 0 t ∈ enlaces D ∧ D.par (.nudo 0 t) = .nudo 0 u ∧
      longitud (A.cadena (.nudo 0 t)) = 1 ∧ tramos (A.cadena (.nudo 0 t)) = ∅ := by
  have ht := (gradoSinTruncar A hv).2.2
  have he : paresElementales A = 0 := by omega
  obtain ⟨h1,_,h2⟩ := puenteGrados A
  have hx : D.xb = 0 := by simp [Diagrama.xb,hm]
  unfold Diagrama.coste at hj
  have hq : D.q = 0 := by
    by_cases h : D.q = 2
    · have := (Nudos.rangoDos h).1
      omega
    have := Primera.rangoUno (D:=D) (by omega)
    omega
  have hr := Primera.rangoUno (D:=D) (by omega)
  have hf : D.f = D.m := by simp [Diagrama.f,hq]
  have hn (v) (hv : v ∈ D.Puertos) : ∃ k t, k < D.m ∧ v = Puerto.nudo k t := by
    cases v with
    | sitio i F => have := ((sitio_mem ..).mp hv).1; omega
    | marca => simp [marca_mem,hm] at hv
    | nudo k t => exact ⟨k,t,((nudo_mem ..).mp hv).1,rfl⟩
  obtain ⟨v,hv'⟩ := hc.1
  obtain ⟨k,_,hk,_⟩ := hn v hv'
  have hm' : D.m = 1 := by omega
  have hj' : (enlaces D).card = 2 := show D.k = 2 by omega
  have hz (v) (h : v ∈ enlaces D) : (tramos (A.cadena v)).card = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he v h
  have hx' : ∃ p ∈ enlaces D, longitud (A.cadena p) = 1 := by
    apply Classical.byContradiction
    intro h
    have hle : (∑ _ ∈ enlaces D, (2:ℕ)) ≤ longitudTotal A := by
      refine sum_le_sum fun p hp => ?_
      have := (numeroTramos (A.cadena p)).2
      have := hz p hp
      have hn : longitud (A.cadena p) ≠ 1 := fun he => h ⟨p,hp,he⟩
      omega
    rw [sum_const,smul_eq_mul,hj'] at hle
    omega
  obtain ⟨v,hv',hl⟩ := hx'
  have hp := (mem_filter.mp hv').1
  obtain ⟨k,t,hk,rfl⟩ := hn v hp
  obtain ⟨m,u,hu,hu'⟩ := hn _ (v_par hv hp).1
  obtain rfl : k = 0 := by omega
  obtain rfl : m = 0 := by omega
  exact ⟨t,u,hv',hu',hl,card_eq_zero.mp (hz _ hv')⟩

theorem borra {E : Etiquetas X} (h : Vacio.SinVuelta E) {j : ℕ} (hj : j ≠ 0) :
    redes X (grados (fichasRed E)) (sumasFinitas j T).1.choose 2 0 = 0 := by
  unfold redes
  refine sum_eq_zero fun d hd => ?_
  obtain ⟨hv,hc,hm,hj'⟩ := ((sumasFinitas j T).1.choose_spec.1 d).mp hd
  unfold porGrados
  refine sum_eq_zero fun i hi => ?_
  let A := fichasRed E d i
  have he : (gradoSitios A, gradoAuxiliar A) = (2,0) := (mem_filter.mp hi).2
  obtain ⟨ha,hg⟩ := Prod.mk.inj he
  obtain ⟨t,u,hp,he',hl,ht⟩ := positivo A hv hc hm (by omega) ha hg
  exact Vacio.vueltaRed h i 0 t u hp he' hl ht

def cubicas : Finset (Finset Fam) := univ.filter fun S => S.card = 3 ∨ S.card = 4

theorem inventario (T : Tablero) :
    (sumasFinitas 0 T).1.choose = cubicas.image dobleCerrado := by
  ext D
  rw [(sumasFinitas 0 T).1.choose_spec.1 D,mem_image]
  constructor
  · rintro ⟨hv,hc,_,hj⟩
    obtain ⟨S,hS,rfl⟩ := (costeCeroFinal D hv hc).2.1 (by omega)
    exact ⟨S,mem_filter.mpr ⟨mem_univ _,hS⟩,rfl⟩
  · rintro ⟨S,hS,rfl⟩
    have hc := (mem_filter.mp hS).2
    exact ⟨doble_valido S hc,doble_conexo S hc,rfl,by rw [doble_coste S hc]; rfl⟩

theorem inyectiva : Function.Injective dobleCerrado := by
  intro S S' h
  exact congrArg (fun d => Diagrama.dirs d 0) h

open ReinasTerna.Puerto

theorem recorta (E : Etiquetas X) (S : Finset Fam) (hS : Cubica S) :
    porGrados (redAbierta X (dobleCerrado S)) (grados (fichasRed E) (dobleCerrado S)) 2 0 =
      lectura E (dobleCerrado S) := by
  have ht : enlaces (dobleCerrado S) = ∅ := card_eq_zero.mp (doble_k S)
  unfold porGrados ReinasTerna.Puerto.lectura
  refine sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [mem_filter]
  apply and_congr_right
  intro _
  let A := fichasRed E (dobleCerrado S) i
  change (gradoSitios A,gradoAuxiliar A) = (2,0) ↔ localiza A
  have hg := ReinasCorrespondencia.gradoCero A (doble_valido S hS) (doble_conexo S hS)
    (doble_coste S hS)
  have hp : Abiertas.perfil (primero (dobleCerrado S)) A := by
    intro v hv
    rw [ht] at hv
    simp at hv
  have ha : gradoSitios A = (∑ i, A.orden i) + 2 := by
    simp [gradoSitios,ht,sum_add_distrib,show (dobleCerrado S).q = 2 from rfl]
  rw [ha,hg]
  simp only [localiza,hp,and_true,Prod.mk.injEq]
  constructor
  · intro h i
    have he : (∑ i, A.orden i) = 0 := by omega
    exact (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp he i (mem_univ _)
  · intro h
    simp [h]

theorem casillaDoble (E : Etiquetas X) (S : Finset Fam) (hS : Cubica S) :
    lectura E (dobleCerrado S) =
      ∑ u : Fin T.n × Fin T.n, termino E (dobleCerrado S) (fun _ => u) := by
  let D := dobleCerrado S
  let f := fun u : Fin T.n × Fin T.n => fun _ : Fin D.q => u
  have hin : Function.Injective f := fun _ _ h => congrFun h (d0 S)
  have him : (∑ p ∈ univ.image f, termino E D p) = ∑ u, termino E D (f u) :=
    sum_image hin.injOn
  rw [desarma]
  refine Eq.trans ?_ him
  symm
  refine sum_subset (subset_univ _) fun pos _ hn => anula E (doble_valido S hS) pos ?_
  intro hs
  refine hn (mem_image.mpr ⟨pos (d0 S),mem_univ _,funext fun j => ?_⟩)
  rcases doble_cub S j with rfl | rfl
  · rfl
  · exact coincide hs (doble_mismo S hS)

theorem evaluaDoble (h : 0 < ordenInsercion J n) (S : Finset Fam) (hS : Cubica S) :
    lectura (Balance.motor Y).etiquetas (dobleCerrado S) =
    ((-1:ℂ)^S.card / 2) * (((2*r:ℝ):ℂ)^2 * Ordinarios.diagonal Y) := by
  let D := dobleCerrado S
  let T := (Balance.motor Y).T
  let E := (Balance.motor Y).etiquetas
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
  rw [casillaDoble _ S hS,Ordinarios.diagonal,mul_sum,mul_sum]
  refine sum_congr rfl fun u _ => ?_
  change termino E D (fun _ => u) = _
  unfold termino
  rw [hpi,sum_singleton,hm,sum_singleton,hf]
  have he (i : Fin D.q) : sitioLeido E (D.dirs i) u.1 u.2 = sitioFisico Y u :=
    sitioRama Y h _ u
  have hp (F) (hF : F ∈ S) :
      parLeido E D (fun _ => u) lam 0 (.sitio 0 F) = -1 := by
    rw [evalua]
    simp [entrada,ReinasTerna.Puerto.orienta,Diagrama.entrada,D,Puerto.esNudo,
      Diagrama.lineaP,dobleCerrado,hF,delta]
  have hs : sitioFisico Y u = ((2*r:ℝ):ℂ) * ReinasRetorno.Marca.sitio Y u := by
    simp [sitioFisico,ReinasRetorno.Marca.sitio,mul_ite]
  have hpr : D.primeros = S.image (Puerto.sitio 0) := doble_primeros S
  rw [prod_congr rfl (fun i _ => he i),prod_const,card_univ,Fintype.card_fin,hs,hpr,
    prod_image (fun _ _ _ _ e => by cases e; rfl),prod_congr rfl hp,prod_const,
    show D.q = 2 from rfl]
  ring

theorem multiplicidad : (∑ S ∈ cubicas, (-1:ℂ)^S.card / 2) = -(3/2) := by
  have h3 : (cubicas.filter fun S => S.card = 3).card = 4 := by decide
  have h4 : (cubicas.filter fun S => ¬S.card = 3).card = 1 := by decide
  rw [← sum_filter_add_sum_filter_not cubicas (fun S => S.card = 3)]
  have a (S) (h : S ∈ cubicas.filter fun S => S.card = 3) :
      (-1:ℂ)^S.card / 2 = (-1:ℂ)^3 / 2 := by rw [(mem_filter.mp h).2]
  have b (S) (h : S ∈ cubicas.filter fun S => ¬S.card = 3) :
      (-1:ℂ)^S.card / 2 = (-1:ℂ)^4 / 2 := by
    obtain ⟨hs,hn⟩ := mem_filter.mp h
    rw [((mem_filter.mp hs).2.resolve_left hn)]
  rw [sum_congr rfl a,sum_congr rfl b,sum_const,sum_const,h3,h4]
  norm_num

theorem redesCero (h : 0 < ordenInsercion J n) :
    let M := Balance.motor Y
    redes M.X (grados (fichasRed M.etiquetas)) (sumasFinitas 0 M.T).1.choose 2 0 =
      -(3/2) * (((2*r:ℝ):ℂ)^2 * Ordinarios.diagonal Y) := by
  intro M
  unfold redes
  rw [inventario,sum_image inyectiva.injOn,← multiplicidad,sum_mul]
  refine sum_congr rfl fun S hS => ?_
  have hc : Cubica S := (mem_filter.mp hS).2
  exact (recorta M.etiquetas S hc).trans (evaluaDoble Y h S hc)

theorem vacio (h : 0 < ordenInsercion J n) (l : ℕ) :
    lee (serieU (Balance.motor Y) l) 2 0 =
      -(3/2) * (((2*r:ℝ):ℂ)^2 * Ordinarios.diagonal Y) + (Balance.motor Y).ciclos 2 0 := by
  simp only [serieU,leeDilata,pow_zero,one_mul,ReinasUnica.tot,leeFin,leeDos,
    ordenes,sinMarca]
  rw [sum_eq_single_of_mem 0 (mem_range.mpr (Nat.succ_pos _))]
  · rw [redesCero Y h,if_pos rfl]
  · intro j _ hj
    rw [if_neg hj,add_zero]
    exact borra (Vacio.sinVuelta Y) hj

section Ciclos

variable {ι : Type} (S A E : Finset ReinasExtraccion.Linea) (t ρ : ℝ) (N : ℕ)
    (I : Finset ι) (W : ReinasExtraccion.Linea → ReinasExtraccion.Linea → ι → ℂ → ℂ)

/-- La diagonal nula del Gram descarta la traza de un solo factor. -/
theorem unFactor (hw : ∀ i a, W i i a = fun _ => 0) :
    porGrados (traza S (pTorres A E t) (hPaq ρ N I W) 0)
      (leeTraza S (tramosTorres A E t)
        (show GradosH (hPaq ρ N I W) from fun _ _ q => q.1) 0) 2 0 = 0 := by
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

/-- Los dos tramos de grado cero son identidades. Cada derivada lineal
aporta ρ y la simetría del ciclo aporta un divisor cuatro. -/
theorem dosFactores (h : 2 ≤ N) :
    porGrados (traza S (pTorres A E t) (hPaq ρ N I W) 1)
      (leeTraza S (tramosTorres A E t)
        (show GradosH (hPaq ρ N I W) from fun _ _ q => q.1) 1) 2 0 =
    ((ρ:ℂ)^2/4) * (∑ i ∈ S, ∑ j ∈ S, DobleTraza.H I W i j * DobleTraza.H I W j i) := by
  have h' : 0 < N := by omega
  have e (l r : ℕ) : 2+l+r = 2 ↔ l = 0 ∧ r = 0 := by omega
  have e' (l r : ℕ) : 1+1+l+r = 2 ↔ l = 0 ∧ r = 0 := by omega
  simp only [porGrados,sum_filter,traza,escalaPaq,unePaq,caminoProd,
    ReinasExtraccion.camino,cruzaPaq,sum_sigma,sum_product]
  simp only [pTorres,unePaq,sum_sigma,sum_range_succ,sum_range_zero,zero_add]
  simp [pTorres,unePaq,sum_sigma,sum_range_succ,leeTraza,gradosTraza,leeCamino,
    tramosTorres,longitud,atomoPaq,escalaPaq,eTorres,hPaq,jetsPaq,sum_product,
    ReinasCorrespondencia.prolonga,Finset.range_succ,filter_insert,e,e',h',
    ite_mul,mul_ite,ite_and]
  have g0 : (({0}:Finset ℕ).filter fun l => l = 1) = ∅ := by decide
  have g1 : (({0}:Finset ℕ).filter fun l => ¬l = 1) = {0} := by decide
  simp only [g0,g1,card_singleton,card_empty,eq_self,if_true,mul_sum]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  try
    rw [sum_eq_single_of_mem j hj]
    rotate_left
    · intro k _ hk
      simp [hk,Ne.symm hk,hi,hj]
  try
    rw [sum_eq_single_of_mem i hi]
    rotate_left
    · intro w _ hw
      simp [hw,Ne.symm hw,hi,hj]
  try simp [hi,hj,ite_and]
  unfold DobleTraza.H
  rw [sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  simp only [ReinasCorrespondencia.escalon,pow_one,jetSig,jetCero,dslope_same]
  ring

end Ciclos

open ReinasRetorno.Marca (vuelta masas dosAtomos)

theorem ciclo (h : 2 ≤ ordenInsercion J n) :
    (Balance.motor Y).ciclos 2 0 = (((2*r:ℝ):ℂ)^2/4) * ∑ i ∈ soporte n L, vuelta Y i := by
  change ciclosTraza (soporte n L) (tramosTorres (soporte n R) (soporte n C) (s:ℝ))
    (show GradosH (hPaq (2*r) (ordenInsercion J n) (fibrasFila (catalogo n U) L)
      (columnasGram (columna n) (viva L Y.x))) from fun _ _ q => q.1)
    (ordenInsercion J n) 2 0 = _
  rw [cortaCiclos _ _ _ _ 2 0 h,sumaDeCiclos,sum_range_succ,sum_range_one,
    unFactor _ _ _ _ _ _ _ (columnasGram (columna n) (viva L Y.x))
      (by intro i a; funext z; simp [columnasGram]),zero_add,
    dosFactores _ _ _ _ _ _ _ _ h]
  rfl

theorem contactos :
    (∑ i ∈ soporte n L, vuelta Y i) =
      2 * Pares.sobrante (catalogo n U) L (masas Y) + 6 * Ordinarios.diagonal Y := by
  rw [Ordinarios.porInterseccion]
  dsimp only [soporte,Pares.sobrante]
  rw [sum_image (inyectivo n).injOn,sum_congr rfl (fun k hk => dosAtomos Y hk),
    sum_comm,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun e he => ?_
  have hm : a ∩ e ⊆ L := inter_subset_left.trans (mem_filter.mp ha).2
  have hf : L.filter (fun k => k ∈ a ∩ e) = a ∩ e := by
    ext k
    exact mem_filter.trans ⟨fun h => h.2,fun h => ⟨hm h,h⟩⟩
  rw [← sum_filter,hf,sum_const,nsmul_eq_mul,Ordinarios.unCruce ha he]
  by_cases h : 2 ≤ (a ∩ e).card
  · rcases ReinasTransferencias.Marca.dosAnchos ha he h with h₂ | h₄
    · norm_num [h₂]
    · norm_num [h₄]
      ring
  rw [if_neg (by omega),show (a ∩ e).card - 1 = 0 by omega]
  simp

theorem derivada (h : 2 ≤ ordenInsercion J n) (l : ℕ) :
    lee (dz (serieU (Balance.motor Y) l)) 1 0 =
      ((2*r:ℝ):ℂ)^2 * Pares.sobrante (catalogo n U) L (dx (viva L Y.x) 0) := by
  rw [leeD,show (1:ℕ)+1 = 2 from rfl,vacio Y (by omega) l,ciclo Y h,contactos Y]
  unfold masas
  norm_num
  ring

end
end ReinasSaldo.Base
