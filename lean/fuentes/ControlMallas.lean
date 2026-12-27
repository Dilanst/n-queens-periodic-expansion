import ExistenciaC2
import ReinasTramo
import ReinasC2Mixtas

/-! Controles de `Mallas (estacionarios Efis Lfis bfis)` y `MallasDiagramas`.
No se demuestra ninguno de los dos. Se comprueba qué piden, qué parte ya está en la biblioteca, qué forma
más débil basta y qué da `TodosK`. -/
namespace RevisionMallas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
noncomputable section
open scoped Classical
set_option maxHeartbeats 1600000

/-! ## 1. La forma más débil: basta la malla de la suma, y es también necesaria -/

/-- `TodosK` contiene la malla de la suma `juntaFis`. -/
theorem mallasDesdeTodosK (h : TodosK) : Mallas (juntaFis Λlazos) := by
  obtain ⟨_,_,_,A,hA,_⟩ := h
  intro j hj p
  exact ⟨_,trasladaCorte (w := -salto j)
    (fun n hn => by rw [(normalizacion j n hj hn).2]; ring) (hA j hj p)⟩

/-- Con las trayectorias, `TodosK` equivale a la malla de la suma de cada coste. -/
theorem todosKIff (ht : Trayectorias) : TodosK ↔ Mallas (juntaFis Λlazos) :=
  ⟨mallasDesdeTodosK,fun h => kPorResto origenDeReinas ReinasTramo.c5K ht h⟩

/-- Los lazos sumados por coste. -/
def MallasLazos : Prop :=
  ∀ j : ℕ, 1 ≤ j → PuenteMalla.Serie (fun n => (n:ℝ)^j * ReinasCoste.B j (Tfis Λlazos n))

theorem lazosDesdeDiagramas (h : MallasDiagramas) : MallasLazos := PuenteMalla.serieB h

/-- `expansionK` con la hipótesis de lazos sumada por coste. -/
theorem expansionPorCoste (ht : Trayectorias) (he : Mallas (estacionarios Efis Lfis bfis))
    (hl : MallasLazos) : TodosK :=
  (todosKIff ht).mpr fun j hj => PuenteMalla.mas (he j hj) (hl j hj)

/-- Si la fila estacionaria tiene malla, los lazos sumados son exactamente lo que falta. -/
theorem lazosIff (ht : Trayectorias) (he : Mallas (estacionarios Efis Lfis bfis)) :
    TodosK ↔ MallasLazos := by
  refine ⟨fun h j hj => ?_,expansionPorCoste ht he⟩
  have hs := PuenteMalla.mas (mallasDesdeTodosK h j hj)
    (PuenteMalla.por (PuenteMalla.constante (-1)) (he j hj))
  convert hs using 1
  funext n
  change _ = (_ + (n:ℝ)^j * ReinasCoste.B j (Tfis Λlazos n)) + _
  ring

/-! ## 2. Lo que ya se sabe de cada diagrama -/

/-- El tablero de la raíz es, desde un tamaño, el tablero físico de la tabla de Poisson. -/
theorem tableroRaiz : ∀ᶠ n : ℕ in atTop,
    Tfis Λlazos n = ReinasCoste.tableroFis n (tablaRaiz n) := by
  filter_upwards [puntoEnRaiz,eventually_ge_atTop 1] with n hq hn
  exact raizEnLazos n hn hq

/-- Cada diagrama válido y conexo, por separado, con marca o sin ella, tiene límite con error o(1/n)
en la potencia que marca su coste. No hace falta sumar para que esté acotado. -/
theorem diagramaPlano (j : ℕ) (D : ReinasCoste.Diagrama) (hv : D.Valido) (hc : D.Conexo)
    (hj : D.coste = j) :
    ∃ τ : ℝ, Plano (fun n => (n:ℝ)^j * ReinasCoste.valor (Tfis Λlazos n) D) τ := by
  obtain ⟨c,K,p,hT,hp⟩ := tablasRaiz
  obtain ⟨τ,h⟩ := ReinasCoste.l4DiagramaDesde c K p tablaRaiz hT hp D hv hc
  refine ⟨τ,ReinasTasas.cambiaPlano ?_ h⟩
  filter_upwards [tableroRaiz] with n hn
  rw [hn,hj,Int.toNat_natCast]

/-- Un límite plano da el corte de precisión cero. -/
theorem corteCero {u : ℕ → ℝ} {t : ℝ} (h : Plano u t) : ∃ a, Corte u a 0 := by
  refine ⟨fun _ _ => t,fun _ _ => ⟨1,by decide,fun _ => rfl⟩,?_⟩
  obtain ⟨N,hN⟩ := h 1 one_pos
  refine ⟨1,N,zero_le_one,fun n hn hp => ?_⟩
  have h1 := hN n hn hp
  have hp' : (0:ℝ) < n := by exact_mod_cast hp
  simp only [sumaMalla,zero_add,sum_range_one,pow_zero,div_one,pow_one]
  rw [le_div_iff₀ hp',mul_comm]
  rwa [abs_mul,abs_of_pos hp'] at h1

/-- La precisión p = 0 de `MallasDiagramas` es un teorema. -/
theorem diagramasCero (j : ℕ) (D : ReinasCoste.Diagrama) (hv : D.Valido) (hc : D.Conexo)
    (hj : D.coste = j) :
    ∃ a, Corte (fun n => (n:ℝ)^j * ReinasCoste.valor (Tfis Λlazos n) D) a 0 := by
  obtain ⟨τ,h⟩ := diagramaPlano j D hv hc hj
  exact corteCero h

/-! ## 3. Lo que ya se sabe de los campos estacionarios -/

theorem filasEstacionarias : LeyFilasEstacionarias := by
  obtain ⟨h₁,h₂⟩ := ReinasC2Articulo.coeficientes ReinasC2Mixtas.comparacionC1
  exact ⟨_,_,h₁,h₂⟩

/-- La precisión p = 0 del coste 1 de `Mallas (estacionarios …)` es un teorema. -/
theorem estacionariaUno : ∃ a, Corte (estacionarios Efis Lfis bfis 1) a 0 := by
  obtain ⟨_,_,h,_⟩ := filasEstacionarias
  exact corteCero h

/-- Cada fila estacionaria está acotada, para todo coste j ≥ 1 (radio común de los tres campos). -/
theorem estacionariaAcotada (j : ℕ) (hj : 1 ≤ j) : ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n →
    |estacionarios Efis Lfis bfis j n| ≤ C := by
  obtain ⟨A,R,N,hA,hR,h⟩ := ReinasTramo.serieJ
  obtain ⟨B,S,M,hB,hS,g⟩ := ReinasTramo.serieL
  obtain ⟨D,T,K,hD,hT,f⟩ := ReinasTramo.serieB
  refine ⟨A*R^(j+1)+B*S^(j+2)+D*T^j,N+M+K,by positivity,fun n hn hp => ?_⟩
  have h1 := (h n (by omega) hp).2 (j+1)
  have h2 := (g n (by omega) hp).2 (j+2)
  have h3 := (f n (by omega) hp).2 j
  simp only [centra,Nat.succ_ne_zero,if_false] at h1
  simp only [centra,show j ≠ 0 by omega,if_false] at h3
  unfold estacionarios
  rw [abs_le] at *
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2]

/-- Los tres campos son analíticos en t = 0 desde un tamaño, y los determinantes son positivos. Los
coeficientes de `campoDe` son entonces los de Taylor y no valores por defecto. -/
theorem camposRegulares : ∀ᶠ n : ℕ in atTop,
    AnalyticAt ℝ (campoJ n) 0 ∧ AnalyticAt ℝ (campoL n) 0 ∧ AnalyticAt ℝ (campoB n) 0 ∧
    0 < detFis n ∧ EsPunto n (raiz n) 0 (familiaRaiz n 0) := by
  filter_upwards [ReinasTramo.regularEventual,detFisPos,eventually_ge_atTop 128] with n h hd hn
  exact ⟨h.1,h.2.1,h.2.2,hd,ReinasTramo.perfilOrigen hn⟩

/-! ## 4. Qué da `TodosK` -/

private theorem limiteCiclico {f : ℕ → ℝ} {p : ℕ} (hp : 0 < p) (hf : Periodo f p) {x : ℝ}
    (h : Tendsto f atTop (𝓝 x)) (r : ℕ) : f r = x := by
  have ht : Tendsto (fun k : ℕ => r + k*p) atTop atTop :=
    tendsto_atTop_mono (fun k => (Nat.le_mul_of_pos_right k hp).trans (Nat.le_add_left _ _)) tendsto_id
  have hc : (fun k : ℕ => f (r + k*p)) = fun _ => f r := by
    funext k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul,← Nat.add_assoc,hf,ih]
  have h' := h.comp ht
  change Tendsto (fun k : ℕ => f (r + k*p)) atTop (𝓝 x) at h'
  rw [hc] at h'
  exact tendsto_nhds_unique tendsto_const_nhds h'

private theorem constanteEnteros {f : ℤ → ℝ} (hf : ∃ p : ℕ, 0 < p ∧ PeriodoZ f p) {x : ℝ}
    (h : Tendsto (fun n : ℕ => f n) atTop (𝓝 x)) : ∀ z, f z = x := by
  obtain ⟨p,hp,hp'⟩ := hf
  have hn : ∀ n : ℕ, f n = x := limiteCiclico hp
    (fun n => by simpa only [Nat.cast_add] using hp' n) h
  exact congrFun (identidadZ f (fun _ => x) p 1 hp one_pos hp' (fun _ => rfl) hn)

/-- Una serie periódica para el mismo resto, junto con el teorema de existencia de 𝔠 y c₂, tiene sus dos
primeros coeficientes constantes e iguales a esos dos números. -/
theorem dosConstantes {ℓ : ℕ → ℝ} {c : ℕ → ℤ → ℝ} (hc : SerieZ (residuoLog Q ℓ) c) {x y : ℝ}
    (h : ConcluyeDos ℓ x y) : ∀ z, c 1 z = x ∧ c 2 z = y := by
  let R := residuoLog Q ℓ
  have hR : Tendsto (fun n : ℕ => (n:ℝ)^2*(R n-x/n)) atTop (𝓝 y) := h.2
  have hinv := tendsto_inverse_atTop_nhds_zero_nat
  have hcota (C : ℝ) : Tendsto (fun n : ℕ => C/(n:ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using hinv.const_mul C
  have resto (k : ℕ) (hk : 1 ≤ k) : Tendsto (fun n : ℕ =>
      (n:ℝ)^k*(R n - parcial (fun j n => c j n) (k-1) n) - c k n) atTop (𝓝 0) := by
    obtain ⟨C,N,_,hN⟩ := recuperacion R _ hc.2.2 k hk
    refine squeeze_zero_norm' ?_ (hcota C)
    filter_upwards [eventually_ge_atTop N,eventually_gt_atTop 0] with n hn hp
    exact hN n hn hp
  have h1 : ∀ z, c 1 z = x := by
    refine constanteEnteros (hc.2.1 1 le_rfl) ?_
    have ha : Tendsto (fun n : ℕ => (n:ℝ)⁻¹*((n:ℝ)^2*(R n-x/n))+x) atTop (𝓝 (0*y+x)) :=
      (hinv.mul hR).add_const x
    have hb := ha.sub (resto 1 le_rfl)
    rw [zero_mul,zero_add,sub_zero] at hb
    refine hb.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    simp only [parcial,Nat.sub_self,range_zero,sum_empty,sub_zero,pow_one]
    field_simp
    ring
  have h2 : ∀ z, c 2 z = y := by
    refine constanteEnteros (hc.2.1 2 (by decide)) ?_
    have hb := hR.sub (resto 2 (by decide))
    rw [sub_zero] at hb
    refine hb.congr fun n => ?_
    simp only [parcial,show (2-1:ℕ) = 1 from rfl,sum_range_one,zero_add,pow_one,h1]
    ring
  exact fun z => ⟨h1 z,h2 z⟩

/-- Una serie periódica del artículo para el predictor canónico: coeficientes periódicos en ℤ y resto
O(n^{-K-1}) para todo K ≥ 1. El índice 0, que no se usa, se fija en cero. -/
def EsSerie (c : ℕ → ℤ → ℝ) : Prop :=
  c 0 = (fun _ => 0) ∧ (∀ s : ℕ, 1 ≤ s → ∃ p : ℕ, 0 < p ∧ ∀ z : ℤ, c s (z+p) = c s z) ∧
  ∀ K : ℕ, 1 ≤ K → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → 0 < n →
    |Real.log (Q n) - predictorCanonico n - ∑ i ∈ range K, c (i+1) n/(n:ℝ)^(i+1)| ≤ C/(n:ℝ)^(K+1)

theorem esSerieIff (c : ℕ → ℤ → ℝ) : EsSerie c ↔ SerieZ (residuoLog Q predictorFis) c := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp ReinasMetas.identidadCanonica
  have pasa : (∀ K : ℕ, 1 ≤ K → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → 0 < n →
      |Real.log (Q n) - predictorCanonico n - ∑ i ∈ range K, c (i+1) n/(n:ℝ)^(i+1)| ≤
        C/(n:ℝ)^(K+1)) ↔ ∀ K : ℕ, 1 ≤ K → ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n : ℕ, N ≤ n → 0 < n →
      |residuoLog Q predictorFis n - parcial (fun j n => c j n) K n| ≤ C/(n:ℝ)^(K+1) := by
    refine forall_congr' fun K => forall_congr' fun _ => ⟨?_,?_⟩ <;>
    · rintro ⟨C,N,hC,hN⟩
      refine ⟨C,max M N,hC,fun n hn hp => ?_⟩
      have := hN n (le_of_max_le_right hn) hp
      have e := hM n (le_of_max_le_left hn)
      simpa only [residuoLog,parcial,e] using this
  constructor
  · rintro ⟨h0,hd,he⟩
    refine ⟨h0,hd,?_,pasa.mp he⟩
    intro j hj
    obtain ⟨p,hp,hf⟩ := hd j hj
    exact ⟨p,hp,fun n => by simpa only [Nat.cast_add] using hf n⟩
  · rintro ⟨h0,hd,_,he⟩
    exact ⟨h0,hd,pasa.mpr he⟩

/-- El teorema del artículo desde `TodosK`: Q es positivo desde un tamaño, la serie existe y es única, y sus dos
primeros coeficientes son las constantes 𝔠 = d₀ + τ̄₂ y c₂ = d₁ + τ̄₃ de la existencia ya demostrada. -/
theorem articulo (h : TodosK) : (∃ N : ℕ, ∀ n ≥ N, 0 < Q n) ∧ (∃! c, EsSerie c) ∧
    ∃ u v : ℝ, ReinasC2Articulo.Segundo.B u v ∧ ∀ c, EsSerie c → ∀ z,
      c 1 z = ReinasC2Cierre.Primera.valorUno+u ∧ c 2 z = ReinasC2Cierre.Trazas.valorDos+v := by
  obtain ⟨c,hc,hu⟩ := h.2.2.1
  obtain ⟨u,v,hb,hq,hl⟩ := ReinasExistenciaC2.conValores
  refine ⟨h.1,⟨c,(esSerieIff c).mpr hc,fun d hd => hu d ((esSerieIff d).mp hd)⟩,u,v,hb,fun c hc => ?_⟩
  refine dosConstantes ((esSerieIff c).mp hc) ⟨hq,hl.congr' ?_⟩
  filter_upwards [ReinasMetas.identidadCanonica] with n hn
  simp only [residuoLog,hn]

/-! ## 5. Lo que se deduce gratis de un corte y formas equivalentes -/

/-- Si un diagrama tiene corte de precisión p ≥ 1, sus dos primeros coeficientes son la constante límite y
cero, sea cual sea el corte. -/
theorem diagramaPrimeros (j : ℕ) (D : ReinasCoste.Diagrama) (hv : D.Valido) (hc : D.Conexo)
    (hj : D.coste = j) : ∃ τ : ℝ, ∀ (p : ℕ) (a : ℕ → ℕ → ℝ), 1 ≤ p →
      Corte (fun n => (n:ℝ)^j * ReinasCoste.valor (Tfis Λlazos n) D) a p →
      (∀ n, a 0 n = τ) ∧ ∀ n, a 1 n = 0 := by
  obtain ⟨τ,h⟩ := diagramaPlano j D hv hc hj
  exact ⟨τ,fun p a hp ha => ⟨(mallaOnce hp ha h).1,(mallaOnce hp ha h).2.1⟩⟩

theorem cambiaCorte {u v : ℕ → ℝ} (h : u =ᶠ[atTop] v) {a : ℕ → ℕ → ℝ} {p : ℕ} (hu : Corte u a p) :
    Corte v a p := by
  obtain ⟨M,hM⟩ := eventually_atTop.mp h
  obtain ⟨C,N,hC,hN⟩ := hu.2
  refine ⟨hu.1,C,max M N,hC,fun n hn hp => ?_⟩
  have := hN n (le_of_max_le_right hn) hp
  dsimp only at this ⊢
  rwa [hM n (le_of_max_le_left hn)] at this

/-- `MallasDiagramas` se puede demostrar entera en el tablero físico de `ReinasCoste`, cuyo campo es
E + I − (I + H)⁻¹ en las 6n − 2 líneas, sin máscaras ni rellenos. -/
theorem diagramasIff : MallasDiagramas ↔ ∀ j : ℕ, 1 ≤ j → ∀ D : ReinasCoste.Diagrama,
    D.Valido → D.Conexo → D.coste = j → ∀ p : ℕ, ∃ a, Corte
      (fun n => (n:ℝ)^j * ReinasCoste.valor (ReinasCoste.tableroFis n (tablaRaiz n)) D) a p := by
  refine forall_congr' fun j => forall_congr' fun _ => forall_congr' fun D => forall_congr' fun _ =>
    forall_congr' fun _ => forall_congr' fun _ => forall_congr' fun p => ⟨?_,?_⟩
  · rintro ⟨a,ha⟩
    refine ⟨a,cambiaCorte ?_ ha⟩
    filter_upwards [tableroRaiz] with n hn
    rw [hn]
  · rintro ⟨a,ha⟩
    refine ⟨a,cambiaCorte ?_ ha⟩
    filter_upwards [tableroRaiz] with n hn
    rw [hn]

/-- Lado, escala y líneas de la raíz: n, n y las líneas físicas. Los rellenos 2n y 4n no están. -/
theorem raizSinRellenos : ∀ᶠ n : ℕ in atTop, (Tfis Λlazos n).n = n ∧ (Tfis Λlazos n).s = n ∧
    (Tfis Λlazos n).lineas = ReinasCoste.lineasFis n := by
  filter_upwards [tableroRaiz] with n hn
  rw [hn]
  exact ⟨rfl,rfl,rfl⟩

/-- Basta la malla de U_j y de V_j sumados por coste, cada uno por separado. -/
theorem lazosDesdeUV
    (hu : ∀ j : ℕ, 1 ≤ j → PuenteMalla.Serie (fun n => (n:ℝ)^j * ReinasCoste.U j (Tfis Λlazos n)))
    (hv : ∀ j : ℕ, 1 ≤ j → PuenteMalla.Serie (fun n => (n:ℝ)^j * ReinasCoste.V j (Tfis Λlazos n))) :
    MallasLazos := by
  intro j hj
  let T : ℕ → ReinasCoste.Tablero := Tfis Λlazos
  let term := fun (v n : ℕ) => (n:ℝ)^j * (((-1:ℝ)^(v-1)/(v:ℝ)) *
    ((ReinasCoste.composiciones v j).map fun c => (c.map fun i => ReinasCoste.V i (T n)).prod).sum)
  have ht (v : ℕ) : PuenteMalla.Serie (term v) := by
    let u := fun (c : List ℕ) (n : ℕ) => (n:ℝ)^j * (c.map fun i => ReinasCoste.V i (T n)).prod
    have hc (c : List ℕ) (h : c ∈ ReinasCoste.composiciones v j) : PuenteMalla.Serie (u c) := by
      have e : u c = fun n : ℕ => (c.map fun i => (n:ℝ)^i * ReinasCoste.V i (T n)).prod := by
        funext n
        unfold u
        rw [← ReinasCoste.rd_comp_sum v j c h, ReinasCoste.rd_pow_prod]
      rw [e]
      exact PuenteMalla.productoLista c (fun i n => (n:ℝ)^i * ReinasCoste.V i (T n))
        (fun i hi => hv i (PuenteMalla.partesPositivas v j c h i hi))
    have hs := PuenteMalla.por (PuenteMalla.constante ((-1:ℝ)^(v-1)/(v:ℝ)))
      (PuenteMalla.sumaLista (ReinasCoste.composiciones v j) u hc)
    convert hs using 1
    funext n
    unfold term
    rw [mul_left_comm,← List.sum_map_mul_left]
  change PuenteMalla.Serie (fun n => (n:ℝ)^j * ReinasCoste.B j (T n))
  simp only [ReinasCoste.B,mul_add,mul_sum]
  exact PuenteMalla.mas (hu j hj) (PuenteMalla.suma (Icc 1 j) term (fun v _ => ht v))

/-! ## 6. `Corte` no es trivial -/

/-- Una sucesión acotada sin corte ni siquiera de precisión cero: la paridad de ⌊log₂ n⌋. -/
def paridadLog (n : ℕ) : ℝ := if Even (Nat.log 2 n) then 1 else 0

theorem corteNoTrivial : ¬ ∃ a, Corte paridadLog a 0 := by
  rintro ⟨a,ha,C,N,hC,hN⟩
  obtain ⟨P,hP,hp⟩ := ha 0 le_rfl
  have hr (k : ℕ) : a 0 (P*k) = a 0 0 := by
    simpa [Nat.mul_comm] using repeticionMalla hp k 0
  obtain ⟨i,hi⟩ := pow_unbounded_of_one_lt (R := ℕ) (N+2*⌈C⌉₊+1) one_lt_two
  have cota (e : ℕ) (he : i ≤ e) : |paridadLog (P*2^e) - a 0 0| < 1/2 := by
    have hpot : 2^i ≤ P*2^e := (Nat.pow_le_pow_right two_pos he).trans (Nat.le_mul_of_pos_left _ hP)
    have hb := hN (P*2^e) (by omega) (by omega)
    simp only [sumaMalla,zero_add,sum_range_one,pow_zero,div_one,pow_one,hr] at hb
    refine hb.trans_lt ?_
    have hbig : 2*C + 1 ≤ ((P*2^e:ℕ):ℝ) := by
      have h1 : 2*⌈C⌉₊+1 ≤ P*2^e := by omega
      have h2 : ((2*⌈C⌉₊+1:ℕ):ℝ) ≤ ((P*2^e:ℕ):ℝ) := by exact_mod_cast h1
      have := Nat.le_ceil C
      push_cast at h2 ⊢
      linarith
    rw [div_lt_iff₀ (by linarith)]
    linarith
  have h1 := abs_lt.mp (cota i le_rfl)
  have h2 := abs_lt.mp (cota (i+1) (Nat.le_succ i))
  have hl : Nat.log 2 (P*2^(i+1)) = Nat.log 2 (P*2^i) + 1 := by
    rw [pow_succ,← Nat.mul_assoc]
    exact Nat.log_mul_base one_lt_two (by positivity)
  by_cases he : Even (Nat.log 2 (P*2^i))
  · have e1 : paridadLog (P*2^i) = 1 := if_pos he
    have e2 : paridadLog (P*2^(i+1)) = 0 := if_neg (by rw [hl,Nat.even_add_one]; exact not_not.mpr he)
    rw [e1] at h1
    rw [e2] at h2
    linarith [h1.1,h1.2,h2.1,h2.2]
  · have e1 : paridadLog (P*2^i) = 0 := if_neg he
    have e2 : paridadLog (P*2^(i+1)) = 1 := if_pos (by rw [hl,Nat.even_add_one]; exact he)
    rw [e1] at h1
    rw [e2] at h2
    linarith [h1.1,h1.2,h2.1,h2.2]

end
end RevisionMallas

#print axioms RevisionMallas.todosKIff
#print axioms RevisionMallas.lazosIff
#print axioms RevisionMallas.diagramaPlano
#print axioms RevisionMallas.diagramasCero
#print axioms RevisionMallas.filasEstacionarias
#print axioms RevisionMallas.estacionariaUno
#print axioms RevisionMallas.estacionariaAcotada
#print axioms RevisionMallas.camposRegulares
#print axioms RevisionMallas.articulo
#print axioms RevisionMallas.diagramaPrimeros
#print axioms RevisionMallas.diagramasIff
#print axioms RevisionMallas.raizSinRellenos
#print axioms RevisionMallas.lazosDesdeUV
#print axioms RevisionMallas.corteNoTrivial
