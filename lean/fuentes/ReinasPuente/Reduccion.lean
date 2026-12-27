import ReinasPuente.ReduccionMeta
import ReinasContinuacion.FisicoB3
import ReinasContinuacion.Cierre
import ReinasConjunto.ControlesDesde
import ReinasGanancia.Perdidas
import ReinasEstabilidad.Torres
import ReinasPaso.Raiz
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

/-- La raíz ya está en el tubo a tiempo cero. Aquí no se usa la existencia de
la familia de escalas ni se elige un orden futuro tras observar una ruta. -/
theorem puntoEnRaiz : LeyPuntoEnRaiz := by
  obtain ⟨ρ,hρ,h⟩ := existePuntos (1/2) (by norm_num) (by norm_num)
  obtain ⟨m,hm⟩ := h ρ hρ le_rfl
  obtain ⟨N,hN⟩ := hm m le_rfl
  obtain ⟨M,hM⟩ := inicioFisico m ρ hρ
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop M, eventually_ge_atTop 1] with n hn hu hp
  have hl : ParcialLegal (1 : OrdenFila n) 0 id := by
    constructor
    · funext i
      simp [restringe]
    · simp [filasRuta]
  exact (hN n hn hp 1 0 (Nat.zero_le _) id hl ((hM n hu hp).trans (by linarith))).2

theorem coincideRaiz (h : LeyRaizEnLazos) :
    ∀ᶠ n : ℕ in atTop, ∀ j, sumaFis j n = bLazos tablaRaiz j n := by
  filter_upwards [puntoEnRaiz, eventually_ge_atTop 1] with n hq hn
  intro j
  unfold sumaFis
  rw [h n hn hq]
  rfl

theorem fondoDesdeTodos (hh : LeyTorresHomogeneasLazos) (hr : LeyRestoTorresLazos) :
    FondoDos := by
  obtain ⟨t,ht⟩ := hh
  have he := (torresStirling ht).mp hr
  obtain ⟨N,hN⟩ := torresPorCorte ht 2
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hp
  intro i hi
  rw [hN n hn hp i hi, he _ (Nat.succ_pos _)]

theorem origenNeto (hI : LeyInterfazLazos) (hh : LeyTorresHomogeneasLazos)
    (hF : FondoDos) (hx : LeyExtrasLazos) (ht : LeyTablasRaiz) (hr : LeyRaizEnLazos)
    (m J : ℕ) :
    InicioNeto (fun n => (procesoFisico Λlazos m J n).origen)
      Pfis detFis sumaFis torresB J := by
  constructor
  · obtain ⟨N,hN⟩ := eventually_atTop.1 hF
    exact ⟨N,fun n hn hp => ⟨origenFisico Λlazos m J n hp hI costeUniversalLazos,hN n hn⟩⟩
  intro i hi hiJ
  obtain ⟨c,K,p,hT,_⟩ := ht
  obtain ⟨C,N,hC,hN⟩ := hx c K tablaRaiz hT J i hi hiJ
  obtain ⟨t,h⟩ := hh
  obtain ⟨M,hM⟩ := h i (by omega)
  obtain ⟨R,hR⟩ := eventually_atTop.1 (coincideRaiz hr)
  refine ⟨C + |t i|,N+M+R,by positivity,?_⟩
  intro n hn hp
  have h1 : 1 ≤ (n:ℝ) := by exact_mod_cast hp
  have hpow : 0 < (n:ℝ)^i := pow_pos (zero_lt_one.trans_le h1) _
  have hu := hN n (by omega) hp
  rw [pow_zero,div_one] at hu
  refine le_trans (b:=(C + |t i|) / (n:ℝ)^i) ?_
    (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ h1 hi))
  change |sumaFis i n - torresB i n| ≤ _
  rw [hR n (by omega) i,hM n (by omega) hp,le_div_iff₀ hpow,mul_comm]
  rw [show (n:ℝ)^i * |bLazos tablaRaiz i n - t i / (n:ℝ)^i| =
      |(n:ℝ)^i * (bLazos tablaRaiz i n - t i / (n:ℝ)^i)| by rw [abs_mul,abs_of_pos hpow],
      mul_sub,mul_div_cancel₀ _ hpow.ne']
  exact (abs_sub _ _).trans (add_le_add hu le_rfl)

theorem limitePlano {u : ℕ → ℝ} {a : ℝ} (h : Plano u a) :
    Tendsto (fun n : ℕ => (n:ℝ) * (u n - a)) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr ?_
  intro ε he
  obtain ⟨N,hN⟩ := h (ε/2) (half_pos he)
  filter_upwards [eventually_ge_atTop N, eventually_ge_atTop 1] with n hn hp
  rw [Real.dist_eq,sub_zero]
  exact (hN n hn hp).trans_lt (half_lt_self he)

theorem limiteConjunto (ht : LeyTablasRaiz) (hr : LeyRaizEnLazos)
    (hd : LeyFilasEstacionarias) :
    ∃ x y : ℝ, Tendsto (fun n : ℕ =>
      (n:ℝ) * (junta (estacionarios Efis Lfis bfis) sumaFis 1 n - x) +
      junta (estacionarios Efis Lfis bfis) sumaFis 2 n) atTop (𝓝 y) := by
  obtain ⟨d₀,d₁,h₀,h₁⟩ := hd
  obtain ⟨c,K,p,hT,hp⟩ := ht
  obtain ⟨⟨a,ha⟩,b,hb⟩ := ReinasCoste.filasC2Desde c K p tablaRaiz hT hp
  have h := limitePlano (juntaPlana (a:=estacionarios Efis Lfis bfis) (B:=bLazos tablaRaiz)
    (j:=1) h₀ ha)
  have h' : Tendsto (junta (estacionarios Efis Lfis bfis) (bLazos tablaRaiz) 2)
      atTop (𝓝 (d₁+b)) := h₁.add hb
  refine ⟨d₀+a,d₁+b,?_⟩
  have hu := h.add h'
  rw [zero_add] at hu
  apply hu.congr'
  filter_upwards [coincideRaiz hr] with n hn
  simp only [junta,hn]

theorem pasoAlObjetivo : LeyPasoAlObjetivo := by
  intro hC hT hs hI hh hF hx ht hr ho he hd
  obtain ⟨lam,cara,fuera,σ,hl,hc,hf,hp,hll⟩ := hT
  obtain ⟨l,c,f,s,hl',hc',hf',h⟩ :=
    objetivoBaseDesdeCampos Λlazos lam cara fuera σ hl hc hf hC hp hll hs
  obtain ⟨J,hJ⟩ := escogeJ 2 s hl' hc' hf'
  obtain ⟨a,ha,ha',u,hu,hu'⟩ := h J hJ
  obtain ⟨v,hv,hv'⟩ := mallasFirmadasFisicas a ha ha'
  have hw := lt_min hu hv
  obtain ⟨M,hM⟩ := hu' (min u v) hw (min_le_left _ _)
  obtain ⟨N,hN⟩ := hv' (min u v) hw (min_le_right _ _)
  let m := max M N
  obtain ⟨x,y,hy⟩ := limiteConjunto ht hr hd
  refine ⟨x,y,?_⟩
  exact (cierreFirmado (lado:=ReinasCoste.Tablero.n) (x:=ReinasCoste.Tablero.x)
    (F:=ReinasCoste.B) (T:=Tfis Λlazos) (T₀:=torresLazos) (𝔠:=x) (c₂:=y) (b:=bfis)
    hJ (hM m (le_max_left _ _)) (hN m (le_max_right _ _) Λlazos J)
    (origenNeto hI hh hF hx ht hr m J) costeUniversalLazos ho he).mpr hy

/-- La firma de las 19:10 es consecuencia de la versión más corta. -/
theorem objetivoFinalDesde : LeyObjetivoFinalDesde := by
  intro _ _ hC _ hT hs hI hh hF hx ht hr ho he hd
  exact pasoAlObjetivo hC hT hs hI hh (fondoDesdeTodos hh hF) hx ht hr ho he hd

end
end ReinasPuente
