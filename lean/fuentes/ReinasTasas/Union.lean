import ReinasTasas.MallaBandas


namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000


/-- Se permite cancelar la primera fila a escala n con la segunda. -/
def sumaM (n : ℕ) : ℝ := (n:ℝ)*estaticaUno n + estaticaDos n

def Afin (a b : ℝ) : Prop :=
  Tendsto (fun n : ℕ => sumaM n - (n:ℝ)*a) atTop (𝓝 b)

def pendienteM (n : ℕ) := (sumaM (2*n) - sumaM n) / (n:ℝ)
def ordenadaM (n : ℕ) := 2*sumaM n - sumaM (2*n)

theorem afinIff (a b : ℝ) :
    Afin a b ↔ Plano pendienteM a ∧ Tendsto ordenadaM atTop (𝓝 b) := by
  unfold Afin
  constructor
  · intro h
    have hd : Tendsto (fun n : ℕ => 2*n) atTop atTop :=
      tendsto_atTop_mono (f:=id) (fun n => show n ≤ 2*n by omega) tendsto_id
    have h₂ := h.comp hd
    constructor
    · have hp : Tendsto (fun n : ℕ => (n:ℝ)*(pendienteM n - a)) atTop (𝓝 0) := by
        have hs := h₂.sub h
        rw [sub_self] at hs
        refine hs.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with n hn
        have hn' : (n:ℝ) ≠ 0 := by positivity
        simp only [Function.comp_apply,pendienteM,Nat.cast_mul,Nat.cast_ofNat]
        field_simp
        <;> ring
      intro ε hε
      obtain ⟨N,hN⟩ := eventually_atTop.mp (Metric.tendsto_nhds.mp hp ε hε)
      refine ⟨N,fun n hn _ => ?_⟩
      simpa only [Real.dist_eq,sub_zero] using (hN n hn).le
    · have hs := (h.add h).sub h₂
      rw [add_sub_cancel_right] at hs
      refine hs.congr' ?_
      filter_upwards with n
      simp only [Function.comp_apply,ordenadaM,Nat.cast_mul,Nat.cast_ofNat]
      ring
  · rintro ⟨ha,hb⟩
    have h := (limitePlano ha).add hb
    rw [zero_add] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn' : (n:ℝ) ≠ 0 := by positivity
    dsimp only [pendienteM,ordenadaM]
    field_simp
    <;> ring

def MallaUnida : Prop :=
  (∀ ε : ℝ, 0 < ε → ∃ N, 0 < N ∧ EnBanda pendienteM ε N) ∧
  (∀ ε : ℝ, 0 < ε → ∃ N, EnCola ordenadaM ε N)

theorem unidaIff : MallaUnida ↔ ∃ a b : ℝ, Afin a b := by
  unfold MallaUnida
  rw [← bandaPlanoIff]
  constructor
  · rintro ⟨⟨a,ha⟩,h⟩
    obtain ⟨b,hb⟩ := limitePorCola h
    exact ⟨a,b,(afinIff a b).mpr ⟨ha,hb⟩⟩
  · rintro ⟨a,b,h⟩
    obtain ⟨ha,hb⟩ := (afinIff a b).mp h
    refine ⟨⟨a,ha⟩,fun ε hε => ?_⟩
    obtain ⟨M,hM⟩ := Metric.cauchySeq_iff.mp hb.cauchySeq ε hε
    refine ⟨M,fun n hn m hm => ?_⟩
    rw [← Real.dist_eq]
    exact (hM m (by omega) n hn).le

/-- Los dos límites de lazos ya se conocen. Al retirar su suma queda
una única condición sobre el campo de la raíz. -/
theorem desplaza :
    ∃ c d : ℝ, ∀ a b : ℝ, Afin a b ↔ DiferenciaSegunda (a+c) (b+d) := by
  obtain ⟨c₀,K,p,hT,hp⟩ := tablasRaiz
  obtain ⟨⟨c,hc⟩,d,hd⟩ := ReinasCoste.filasC2Desde c₀ K p tablaRaiz hT hp
  have hl : Tendsto (fun n : ℕ => (n:ℝ)*((n:ℝ)^1 * bLazos tablaRaiz 1 n - c)
      + (n:ℝ)^2 * bLazos tablaRaiz 2 n) atTop (𝓝 d) := by
    have h := (limitePlano hc).add hd
    rw [zero_add] at h
    exact h
  refine ⟨c,d,fun a b => ?_⟩
  have he : (fun n : ℕ => (n:ℝ) * (juntaFis Λlazos 1 n - (a+c)) + juntaFis Λlazos 2 n)
      =ᶠ[atTop] (fun n : ℕ => (sumaM n - (n:ℝ)*a) +
        ((n:ℝ)*((n:ℝ)^1 * bLazos tablaRaiz 1 n - c) + (n:ℝ)^2 * bLazos tablaRaiz 2 n)) := by
    filter_upwards [coincideRaiz raizEnLazos,dosFilas,filasFijas] with n hn h₁ h₂
    change (n:ℝ)*(junta (estacionarios Efis Lfis bfis) sumaFis 1 n - (a+c)) +
      junta (estacionarios Efis Lfis bfis) sumaFis 2 n = _
    simp only [junta,sumaM,hn,h₁.1,h₁.2,h₂.1,h₂.2]
    ring
  unfold DiferenciaSegunda Afin
  rw [tendsto_congr' he]
  constructor
  · exact fun h => h.add hl
  · intro h
    have hh := h.sub hl
    simpa only [add_sub_cancel_right] using hh

theorem conjuntaIff : MallaUnida ↔ ∃ x y : ℝ, DiferenciaSegunda x y := by
  rw [unidaIff]
  obtain ⟨c,d,h⟩ := desplaza
  constructor
  · rintro ⟨a,b,ha⟩
    exact ⟨a+c,b+d,(h a b).mp ha⟩
  · rintro ⟨x,y,hx⟩
    exact ⟨x-c,y-d,(h _ _).mpr (by simpa using hx)⟩

theorem bastaSeparada (h : MallaBandas) : MallaUnida := by
  obtain ⟨x,y,ht⟩ := limiteConjunto tablasRaiz raizEnLazos (mallaBandasIff.mpr h)
  exact conjuntaIff.mpr ⟨x,y,ht⟩

end
end ReinasTasas
