import ReinasFibras.PotencialTubo

/-! En el fondo sólo cuentan las etiquetas de los ejes. Un nudo en
una familia oblicua tiene forzosamente un par de campo nulo. Las líneas
de cada eje se pueden renumerar de modo independiente. -/
namespace ReinasRamas.Extremos
open Finset Filter Topology ReinasFirmada ReinasMetas.Exterior ReinasRefina
open ReinasInserta ReinasRecorte ReinasExtraccion ReinasCorrespondencia
open ReinasDiscos ReinasFibras.Tubo ReinasConjunto ReinasFila.Fisico
open ReinasTrayecto hiding soporte accion valor
open ReinasComponentes ReinasUnica
open ReinasCoste (Tablero Diagrama Puerto Fam)
open scoped Classical ComplexConjugate
noncomputable section
set_option maxHeartbeats 1400000
set_option maxRecDepth 1600

variable {n s t j p J s₀ : ℕ} {L R C D : Finset ℕ} {b B K r A : ℝ}
  {w : Finset ℕ → ℂ → ℂ} {Y : DatosRama n s J p b B K r D L R C (via n s₀ D)}

open ReinasCoste (v_ident v_par v_puertos sitio_mem nudo_mem marca_mem orden_inj)

def eje (F : Fam) := F = .R ∨ F = .C

structure Plano (T : Tablero) (s : ℕ) : Prop where
  sitioCero : ∀ i k, T.x i k = 0
  escala : T.s = s
  cuenta : ∀ F, eje F → (T.lineas F).card = s
  campo : ∀ l k : Linea, l.2 ∈ T.lineas l.1 → k.2 ∈ T.lineas k.1 → T.d l k = campoTorres s l k

theorem torresPlano (s : ℕ) : Plano (torresLazos s) s := by
  refine ⟨fun _ _ => rfl,rfl,?_,fun _ _ _ _ => rfl⟩
  rintro F (rfl|rfl) <;> simp [torresLazos,ReinasCoste.lineasFis]

variable {T T' : Tablero} {G : Diagrama}

theorem marcaEje (hv : G.Valido) (h : Puerto.marca ∈ G.Puertos) : eje (G.famP .marca) := by
  obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp ((marca_mem G).mp h)
  rw [ReinasCoste.Diagrama.famP,hF]
  exact hv.2.2.2.2.1 F hF

theorem lineaViva (hq : G.q = 0) (pos : Fin G.q → Fin T.n × Fin T.n)
    {lam : Fin G.m → ℤ} {mu : ℤ} (hl : ∀ i : Fin G.m, lam i ∈ T.lineas (G.fam i))
    (hm : mu ∈ G.lineasMarca T) {v : Puerto} (hv : v ∈ G.Puertos) :
    (G.lineaP T pos lam mu v).1 = G.famP v ∧
    (G.lineaP T pos lam mu v).2 ∈ T.lineas (G.lineaP T pos lam mu v).1 := by
  cases v with
  | sitio i F => exact (Nat.not_lt_zero i (hq ▸ ((sitio_mem G i F).mp hv).1)).elim
  | nudo i k =>
    have hi := ((nudo_mem G i k).mp hv).1
    rw [ReinasCoste.Diagrama.lineaP,dif_pos hi]
    exact ⟨rfl,hl ⟨i,hi⟩⟩
  | marca =>
    obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp ((marca_mem G).mp hv)
    simp only [ReinasCoste.Diagrama.lineasMarca,hF] at hm
    exact ⟨rfl,by simp [ReinasCoste.Diagrama.lineaP,hF,hm]⟩

theorem entradaNula (H : Plano T s) (hv : G.Valido) (hq : G.q = 0)
    (pos : Fin G.q → Fin T.n × Fin T.n)
    {lam : Fin G.m → ℤ} {mu : ℤ} (hl : ∀ i : Fin G.m, lam i ∈ T.lineas (G.fam i))
    (hm : mu ∈ G.lineasMarca T) {v : Puerto} (hp : v ∈ G.Puertos) (ht : G.tipo v = .campo)
    (hn : ¬ eje (G.famP v) ∨ ¬ eje (G.famP (G.par v))) :
    G.entrada T pos lam mu v = 0 := by
  obtain ⟨hf,ha⟩ := lineaViva hq pos hl hm hp
  obtain ⟨hg,hb⟩ := lineaViva hq pos hl hm (v_par hv hp).1
  have he : ¬ (eje (G.famP v) ∧ eje (G.famP (G.par v))) :=
    fun h => hn.elim (fun hn => hn h.1) (fun hn => hn h.2)
  have he' : ¬ (eje (G.famP (G.par v)) ∧ eje (G.famP v)) := fun h => he h.symm
  unfold eje at he he'
  unfold ReinasCoste.Diagrama.entrada
  rw [ht]
  cases v.esNudo <;> cases (G.par v).esNudo <;>
    simp only [H.campo _ _ ha hb,H.campo _ _ hb ha,campoTorres,hf,hg,if_neg he,if_neg he',neg_zero]

theorem valorNulo (H : Plano T s) (hv : G.Valido) (hq : G.q = 0)
    (i : Fin G.m) (hn : ¬ eje (G.fam i)) : ReinasCoste.valor T G = 0 := by
  let v := Puerto.nudo i 0
  have hp : v ∈ G.Puertos := (nudo_mem G i 0).mpr ⟨i.isLt,lt_of_lt_of_le
    (by decide : 0 < 3) (v_puertos hv i.isLt)⟩
  obtain ⟨hp',hpp,hne,htt⟩ := v_par hv hp
  have ht : G.tipo v = .campo := by
    cases h : G.tipo v with
    | campo => rfl
    | identidad =>
      obtain ⟨hf,hh⟩ := v_ident hv hp h
      cases h' : G.par v with
      | nudo i' j' => exact (hh ⟨rfl,by rw [h']; rfl⟩).elim
      | sitio a F =>
        rw [h',sitio_mem,hq] at hp'
        exact (Nat.not_lt_zero _ hp'.1).elim
      | marca =>
        rw [h'] at hf hp'
        exact (hn (hf ▸ marcaEje hv hp' : eje (G.famP v))).elim
  unfold ReinasCoste.valor
  refine mul_eq_zero_of_right _ (sum_eq_zero fun pos _ => sum_eq_zero fun lam hl =>
    sum_eq_zero fun mu hm => mul_eq_zero_of_right _ ?_)
  have hl' := Fintype.mem_piFinset.mp hl
  by_cases h : v.orden < (G.par v).orden
  · exact prod_eq_zero (mem_filter.mpr ⟨hp,h⟩) (entradaNula H hv hq pos hl' hm hp ht (.inl hn))
  · have h' : (G.par v).orden < (G.par (G.par v)).orden := by
      rw [hpp]
      have : v.orden ≠ (G.par v).orden := fun he => hne (orden_inj he).symm
      omega
    exact prod_eq_zero (mem_filter.mpr ⟨hp',h'⟩)
      (entradaNula H hv hq pos hl' hm hp' (htt.trans ht) (.inr (by rw [hpp]; exact hn)))

structure Cambio (T T' : Tablero) where
  f : Fam → ℤ → ℤ
  g : Fam → ℤ → ℤ
  va : ∀ F, eje F → ∀ a ∈ T.lineas F, f F a ∈ T'.lineas F ∧ g F (f F a) = a
  vuelve : ∀ F, eje F → ∀ a ∈ T'.lineas F, g F a ∈ T.lineas F ∧ f F (g F a) = a

def permuta (H : Plano T s) (H' : Plano T' s) : Cambio T T' := by
  let e (F : Fam) (h : eje F) : T.lineas F ≃ T'.lineas F :=
    Fintype.equivOfCardEq (by rw [Fintype.card_coe,Fintype.card_coe,H.cuenta F h,H'.cuenta F h])
  refine ⟨fun F a => if h : eje F then if ha : a ∈ T.lineas F
      then (e F h ⟨a,ha⟩).val else 0 else 0,
    fun F a => if h : eje F then if ha : a ∈ T'.lineas F
      then ((e F h).symm ⟨a,ha⟩).val else 0 else 0,?_,?_⟩
  · intro F h a ha
    simp [h,ha]
  · intro F h a ha
    simp [h,ha]

def mover (e : Cambio T T') (l : Linea) : Linea := (l.1,e.f l.1 l.2)
def moverM (f : Fam → ℤ → ℤ) (G : Diagrama) (mu : ℤ) :=
  match G.marca with
  | none => mu
  | some F => f F mu
def moverL (f : Fam → ℤ → ℤ) (G : Diagrama) (lam : Fin G.m → ℤ) : Fin G.m → ℤ :=
  fun i => f (G.fam i) (lam i)

theorem moverLinea (e : Cambio T T') (hq : G.q = 0)
    (pos : Fin G.q → Fin T.n × Fin T.n) (pos' : Fin G.q → Fin T'.n × Fin T'.n)
    (lam : Fin G.m → ℤ) (mu : ℤ) {v : Puerto} (hv : v ∈ G.Puertos) :
    G.lineaP T' pos' (moverL e.f G lam) (moverM e.f G mu) v =
      mover e (G.lineaP T pos lam mu v) := by
  cases v with
  | sitio i F => exact (Nat.not_lt_zero i (hq ▸ ((sitio_mem G i F).mp hv).1)).elim
  | nudo i k =>
    have hi := ((nudo_mem G i k).mp hv).1
    simp only [ReinasCoste.Diagrama.lineaP,dif_pos hi,moverL,mover]
  | marca =>
    obtain ⟨F,hF⟩ := Option.isSome_iff_exists.mp ((marca_mem G).mp hv)
    simp [ReinasCoste.Diagrama.lineaP,hF,moverM,mover]

theorem moverDelta (e : Cambio T T') {l k : Linea} (ha : eje l.1) (hb : eje k.1)
    (hl : l.2 ∈ T.lineas l.1) (hk : k.2 ∈ T.lineas k.1) :
    ReinasCoste.delta l k = ReinasCoste.delta (mover e l) (mover e k) := by
  have hr (u : Linea) (h : eje u.1) (hm : u.2 ∈ T.lineas u.1) :
      ((mover e u).1,e.g (mover e u).1 (mover e u).2) = u := by
    simp only [mover,(e.va _ h _ hm).2]
  have h : l = k ↔ mover e l = mover e k := by
    refine ⟨congrArg (mover e),fun h => ?_⟩
    exact (hr l ha hl).symm.trans ((congrArg (fun i : Linea => (i.1,e.g i.1 i.2)) h).trans (hr k hb hk))
  exact if_congr h rfl rfl

theorem moverCampo (e : Cambio T T') (H : Plano T s) (H' : Plano T' s) {l k : Linea}
    (ha : eje l.1) (hb : eje k.1) (hl : l.2 ∈ T.lineas l.1) (hk : k.2 ∈ T.lineas k.1) :
    T.d l k = T'.d (mover e l) (mover e k) := by
  rw [H.campo _ _ hl hk,H'.campo (mover e l) (mover e k) (e.va _ ha _ hl).1 (e.va _ hb _ hk).1]
  rfl

theorem moverEntrada (e : Cambio T T') (H : Plano T s) (H' : Plano T' s)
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
    simp only [moverDelta e hu hu' ha hb,moverCampo e H H' hu hu' ha hb,moverCampo e H H' hu' hu hb ha]

theorem mueveMarca (hv : G.Valido) (f g : Fam → ℤ → ℤ)
    (he : ∀ F, eje F → ∀ a ∈ T.lineas F, f F a ∈ T'.lineas F ∧ g F (f F a) = a)
    (mu : ℤ) (hm : mu ∈ G.lineasMarca T) :
    moverM f G mu ∈ G.lineasMarca T' ∧ moverM g G (moverM f G mu) = mu := by
  cases h : G.marca with
  | none => simp [moverM,ReinasCoste.Diagrama.lineasMarca,h] at hm ⊢; exact hm
  | some F =>
    simp only [moverM,ReinasCoste.Diagrama.lineasMarca,h] at hm ⊢
    exact he F (hv.2.2.2.2.1 F h) _ hm

theorem mueveNudos (hn : ∀ i : Fin G.m, eje (G.fam i)) (f g : Fam → ℤ → ℤ)
    (he : ∀ F, eje F → ∀ a ∈ T.lineas F, f F a ∈ T'.lineas F ∧ g F (f F a) = a)
    (lam : Fin G.m → ℤ) (hl : lam ∈ Fintype.piFinset (fun i : Fin G.m => T.lineas (G.fam i))) :
    moverL f G lam ∈ Fintype.piFinset (fun i : Fin G.m => T'.lineas (G.fam i)) ∧
      moverL g G (moverL f G lam) = lam := by
  have hi (i) := he _ (hn i) _ (Fintype.mem_piFinset.mp hl i)
  exact ⟨Fintype.mem_piFinset.mpr fun i => (hi i).1,funext fun i => (hi i).2⟩

theorem valorSinSitios (H : Plano T s) (hp : 0 < G.q) : ReinasCoste.valor T G = 0 := by
  have hx (pos : Fin G.q → Fin T.n × Fin T.n) :
      (∏ i, T.x (pos i).1 (pos i).2) = 0 :=
    prod_eq_zero (mem_univ (⟨0,hp⟩ : Fin G.q)) (H.sitioCero _ _)
  simp only [ReinasCoste.valor,hx,zero_mul,sum_const_zero,mul_zero]

theorem valorPlano (H : Plano T s) (H' : Plano T' s) (hv : G.Valido) :
    ReinasCoste.valor T G = ReinasCoste.valor T' G := by
  rcases Nat.eq_zero_or_pos G.q with hq|hp
  · by_cases hn : ∀ i : Fin G.m, eje (G.fam i)
    · let e := permuta H H'
      haveI : IsEmpty (Fin G.q) := ⟨fun i => Nat.not_lt_zero _ (Nat.lt_of_lt_of_eq i.isLt hq)⟩
      unfold ReinasCoste.valor
      rw [Fintype.sum_unique,Fintype.sum_unique]
      congr 1
      refine sum_bij' (fun lam _ => moverL e.f G lam) (fun lam _ => moverL e.g G lam)
        (fun l h => (mueveNudos hn _ _ e.va l h).1)
        (fun l h => (mueveNudos hn _ _ e.vuelve l h).1)
        (fun l h => (mueveNudos hn _ _ e.va l h).2)
        (fun l h => (mueveNudos hn _ _ e.vuelve l h).2) ?_
      intro lam hl
      refine sum_bij' (fun mu _ => moverM e.f G mu) (fun mu _ => moverM e.g G mu)
        (fun m h => (mueveMarca hv _ _ e.va m h).1)
        (fun m h => (mueveMarca hv _ _ e.vuelve m h).1)
        (fun m h => (mueveMarca hv _ _ e.va m h).2)
        (fun m h => (mueveMarca hv _ _ e.vuelve m h).2) ?_
      intro mu hm
      simp only [Fintype.prod_empty,ReinasCoste.Diagrama.pesoMarca,H.escala,H'.escala]
      congr 1
      exact prod_congr rfl fun v hp =>
        moverEntrada e H H' hv hq hn _ _ (Fintype.mem_piFinset.mp hl) hm (mem_filter.mp hp).1
    · obtain ⟨i,hi⟩ := not_forall.mp hn
      rw [valorNulo H hv hq i hi,valorNulo H' hv hq i hi]
  · rw [valorSinSitios H hp,valorSinSitios H' hp]

theorem filaSoporte {l : Linea} (hl : l ∈ soporte n L) :
    l ∈ soporte n (ejesF n L) ↔ l.1 = .R := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
  rw [pertenece,ejesF,enFilas]
  simp only [hk,true_and,nombre]
  split_ifs <;> simp <;> omega

theorem columnaSoporte {l : Linea} (hl : l ∈ soporte n L) :
    l ∈ soporte n (ejesC n L) ↔ l.1 = .C := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hl
  rw [pertenece,ejesC,enColumnas]
  simp only [hk,true_and,nombre]
  split_ifs <;> simp <;> omega

theorem vivaEnTablero (l : Linea) : l.2 ∈ (tablero n s L).lineas l.1 ↔ l ∈ soporte n L := by
  constructor
  · intro h
    obtain ⟨k,hk,he⟩ := mem_image.mp h
    obtain ⟨hm,hf⟩ := mem_filter.mp hk
    exact (Prod.ext hf he : k = l) ▸ hm
  · exact fun h => mem_image.mpr ⟨l,mem_filter.mpr ⟨h,rfl⟩,rfl⟩

theorem cuentaVivas {U : Atomos} (H : FondoAxial U L (ejesF n L) (ejesC n L) s)
    (F : Fam) (hF : eje F) : ((tablero n s L).lineas F).card = s := by
  change (((soporte n L).filter (fun i => i.1 = F)).image Prod.snd).card = _
  rw [card_image_of_injOn]
  · rcases hF with rfl|rfl
    · have he : (soporte n L).filter (fun i => i.1 = .R) = soporte n (ejesF n L) := by
        ext i
        exact mem_filter.trans ⟨fun h => (filaSoporte h.1).mpr h.2,fun h =>
          ⟨restringe n H.filas h,(filaSoporte (restringe n H.filas h)).mp h⟩⟩
      rw [he,ReinasMetas.Exterior.cardinal,H.nr]
    · have he : (soporte n L).filter (fun i => i.1 = .C) = soporte n (ejesC n L) := by
        ext i
        exact mem_filter.trans ⟨fun h => (columnaSoporte h.1).mpr h.2,fun h =>
          ⟨restringe n H.cols h,(columnaSoporte (restringe n H.cols h)).mp h⟩⟩
      rw [he,ReinasMetas.Exterior.cardinal,H.nc]
  · intro x hx y hy h
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) h

def campoCero (n s : ℕ) (L : Finset ℕ) (i k : Linea) : ℝ :=
  if i ∈ soporte n L ∧ k ∈ soporte n L then campoTorres s i k else 0

theorem formulaCampo (s : ℕ) (i k : Linea) :
    (1/2 : ℂ) * ((if i.1 = .R ∨ i.1 = .C then (1:ℂ) else 0) *
      ((if k.1 = .R ∨ k.1 = .C then 1 else 0) / (2*s))) +
      (if i.1 = .R then (1:ℂ) else if i.1 = .C then -1 else 0) *
      ((if k.1 = .R then 1 else if k.1 = .C then -1 else 0) / (2*s)) =
      (campoTorres s i k : ℂ) := by
  rcases i with ⟨i,x⟩
  rcases k with ⟨k,y⟩
  cases i <;> cases k <;> simp [campoTorres,div_eq_mul_inv,mul_inv_rev] <;> ring

theorem aristasCero (Y : DatosRama n s J p b B K r D L R C w)
    (hr : R = ejesF n L) (hc : C = ejesC n L) (i k : Linea) :
    aristas Y i k 0 = (campoCero n s L i k : ℂ) := by
  have hn := normaEjes (soporte n L) (soporte n R) (soporte n C)
    (restringe n Y.H.filas) (restringe n Y.H.cols) (separadas n Y.H.separa)
    (show ((soporte n R).card:ℝ) = s by rw [ReinasMetas.Exterior.cardinal,Y.H.nr])
    (by rw [ReinasMetas.Exterior.cardinal,Y.H.nc])
  have hi' := (propiedadesUno (Nat.cast_pos.mpr Y.hs) hn).2
  simp only [aristas,soporteGram,fondoGram n Y.H (origenVivo Y.ho),matrizBase,hi',
    sub_sub_cancel,campoCero]
  by_cases hi : i ∈ soporte n L
  · by_cases hk : k ∈ soporte n L
    · simp only [extiendeCero,dif_pos hi,dif_pos hk,if_pos (And.intro hi hk),
        Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,proyeccion,proyUno,signoEjes,
        unidadEjes,mem_union,hr,hc,filaSoporte hi,filaSoporte hk,columnaSoporte hi,
        columnaSoporte hk,Complex.ofReal_natCast]
      exact formulaCampo s i k
    · simp [hi,hk,extiendeCero]
  · simp [hi,extiendeCero]


end
end ReinasRamas.Extremos
