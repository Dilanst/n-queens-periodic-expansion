import ReinasPuente.InvarianteMeta
namespace ReinasPuente
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

theorem controlTablaUno : ControlTablaUno := by
  intro c K P h
  obtain ⟨hc,_,hr,_,hd⟩ := h
  have a := hr 0
  have b := hd .D 0 (Or.inl rfl)
  simp [ReinasCoste.idx] at a b
  rw [Fintype.sum_prod_type] at b
  simp at b
  linarith

theorem invariante : LeyInvariante := by
  intro J n
  unfold inicial
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (sumaFis j n + if j = 0 then 0 else salto j / (n:ℝ)^j) -
    (torresB j n + if j = 0 then 0 else salto j / (n:ℝ)^j) = _
  exact add_sub_add_right_eq_sub _ _ _

theorem normalizacion : LeyNormalizacion := by
  intro j n hj hn
  have hn' : 0 < (n:ℝ)^j := by positivity
  constructor
  · change torresB j n + (if j = 0 then 0 else salto j / (n:ℝ)^j) = _
    rw [if_neg hj.ne',← mul_right_inj' hn'.ne',mul_add,mul_div_cancel₀ _ hn'.ne',
      mul_div_cancel₀ _ hn'.ne',torresEscala j n hn]
    unfold salto
    ring
  · change estacionarios Efis Lfis bfis j n +
      (n:ℝ)^j * (sumaFis j n + if j = 0 then 0 else salto j / (n:ℝ)^j) =
      (estacionarios Efis Lfis bfis j n + (n:ℝ)^j * sumaFis j n) + salto j
    rw [if_neg hj.ne',mul_add,mul_div_cancel₀ _ hn'.ne',add_assoc]

theorem costeN : CosteUniversalFila ReinasCoste.Tablero.n ReinasCoste.Tablero.x normal := by
  intro T s p h
  rw [normal,if_pos rfl,add_zero]
  exact costeUniversalLazos T s p h

theorem inicioN (m J n : ℕ) (hp : 0 < n) :
    (procesoFisico Λlazos m J n).origen = inicial Pfis detFis fisN fondoN J n := by
  rw [invariante J n]
  exact origenFisico Λlazos m J n hp interfazLazos costeUniversalLazos

theorem extrasN (ht : LeyTablasRaiz) (J : ℕ) : ExtrasRaiz J fisN := by
  intro i hi hij
  obtain ⟨c,K,p,h,_⟩ := ht
  obtain ⟨C,N,hC,hN⟩ := extrasLazos c K tablaRaiz h J i hi hij
  obtain ⟨M,hM⟩ := eventually_atTop.1 (coincideRaiz raizEnLazos)
  refine ⟨C + |salto i|, N+M, by positivity, ?_⟩
  intro n hn hp
  have hn' : 0 < (n:ℝ)^i := by positivity
  have he := hN n (by omega) hp
  rw [pow_zero,div_one] at he
  change |(n:ℝ)^i * (sumaFis i n + if i = 0 then 0 else salto i / (n:ℝ)^i)| ≤ _
  rw [if_neg (show i ≠ 0 by omega),mul_add,mul_div_cancel₀ _ hn'.ne',
    hM n (by omega) i,pow_zero,div_one]
  exact (abs_add_le _ _).trans (add_le_add he le_rfl)

theorem existenciaFisica : LeyExistenciaFisica := by
  intro hT hs ht ho he hd
  obtain ⟨lam,cara,fuera,σ,hl,hc,hf,hp,hll⟩ := hT
  obtain ⟨l,c,f,s,hl',hc',hf',h⟩ :=
    objetivoBaseDesdeCampos Λlazos lam cara fuera σ hl hc hf cotaLazos hp hll hs
  obtain ⟨J,hJ⟩ := escogeJ 2 s hl' hc' hf'
  obtain ⟨a,ha,ha',u,hu,hu'⟩ := h J hJ
  obtain ⟨v,hv,hv'⟩ := mallasFirmadasFisicas a ha ha'
  have hw := lt_min hu hv
  obtain ⟨M,hM⟩ := hu' (min u v) hw (min_le_left _ _)
  obtain ⟨N,hN⟩ := hv' (min u v) hw (min_le_right _ _)
  let m := max M N
  have init : InicioHasta (fun n => (procesoFisico Λlazos m J n).origen) Pfis detFis fisN fondoN J :=
    ⟨1,fun n _ hn => ⟨inicioN m J n hn,fun i _ => (normalizacion (i+1) n (by omega) hn).1⟩⟩
  obtain ⟨x,y,hy⟩ := limiteConjunto ht raizEnLazos hd
  refine ⟨x + salto 1,y + salto 2,?_⟩
  apply (cierreFirmado (lado:=ReinasCoste.Tablero.n) (x:=ReinasCoste.Tablero.x)
    (F:=normal) (T:=Tfis Λlazos) (T₀:=torresLazos) (𝔠:=x + salto 1) (c₂:=y + salto 2) (b:=bfis)
    hJ (hM m (le_max_left _ _)) (hN m (le_max_right _ _) Λlazos J)
    (inicioNeto hJ.1 init (extrasN ht J)) costeN ho he).mpr
  apply (hy.add_const (salto 2)).congr'
  filter_upwards [eventually_ge_atTop 1] with n hn
  change (n:ℝ) * (juntaFis Λlazos 1 n - x) + juntaFis Λlazos 2 n + salto 2 =
    (n:ℝ) * (filaN 1 n - (x + salto 1)) + filaN 2 n
  rw [(normalizacion 1 n (by decide) hn).2,(normalizacion 2 n (by decide) hn).2]
  ring

end
end ReinasPuente
