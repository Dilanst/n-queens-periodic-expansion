import ReinasDoble

/-! Masas de Poisson en las máscaras activas y control común de sus ramas. -/
namespace ReinasRefina
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo ReinasRecorte ReinasInserta
open ReinasExtraccion ReinasCorrespondencia ReinasUnica ReinasComponentes ReinasDiscos
open ReinasMetas.Exterior ReinasDoble.Equilibrio
open scoped Classical
noncomputable section
set_option maxHeartbeats 2800000
set_option maxRecDepth 1800

variable {n t j s J p : ℕ} {L R C D : Finset ℕ} {B b K r δ : ℝ} {U : Atomos}
    {w F : Finset ℕ → ℂ → ℂ}


def via (n s : ℕ) (L : Finset ℕ) :=
  recorrido (atomos n L) (filas n L) (ReinasCorrespondencia.columnas n L) s (masaPoisson n L)

structure PesosFila (n s : ℕ) (L : Finset ℕ) (B : ℝ) : Prop where
  pos : ∀ a ∈ atomos n L, 0 ≤ masaPoisson n L a
  eq : ∀ i ∈ L, ∑ a ∈ atomos n L with i ∈ a, masaPoisson n L a = 1
  dif : ∀ a ∈ atomos n L, 1 < a.card → masaPoisson n L a ≤ B/s
  dual : ∃ u : ℕ → ℝ, ∀ a ∈ atomos n L, masaPoisson n L a = Real.exp (∑ i ∈ a, u i)

theorem pesosFila (hp : EsPunto n L 0 (puntoEscala n L 0))
    (hc : ∀ a, (inc n L a).card = 4 → puntoEscala n L 0 a ≤ B/s) : PesosFila n s L B := by
  obtain ⟨v,hv⟩ := hp.estacion
  let u := fun i => if h : i ∈ L then v (L.equivFin ⟨i,h⟩) else 0
  have hu (k) : u (enumera L k) = v k := by
    simp only [u,dif_pos (enum_mem L k)]
    simp [enumera]
  have he (a) : masaPoisson n L (enumera (atomos n L) a) = puntoEscala n L 0 a := by
    rw [masaPoisson,fp_pesoEnumera]
  have hd (a) (ha : a ∈ atomos n L) :
      masaPoisson n L a = Real.exp (∑ i ∈ a, u i) := by
    obtain ⟨k,rfl⟩ := enum_ex ha
    have hh : puntoEscala n L 0 k = Real.exp (ReinasMascara.lectura (inc n L) v k) := by
      simpa using hv k
    rw [he,hh,← original n L k,sum_image (enum_iny L).injOn]
    simp only [hu,ReinasMascara.lectura]
  refine ⟨fun a ha => by rw [hd a ha]; positivity,?_,?_,u,hd⟩
  · intro i hi
    obtain ⟨j,rfl⟩ := enum_ex hi
    rw [← enum_filtro (atomos n L) (fun S => enumera L j ∈ S),sum_image (enum_iny _).injOn]
    have h := hp.eq j (mem_univ _)
    change (∑ k ∈ univ with j ∈ inc n L k, puntoEscala n L 0 k) = 1 at h
    simpa only [he,reduce_mem] using h
  · intro a ha hcard
    obtain ⟨k,rfl⟩ := enum_ex ha
    rw [he]
    apply hc
    rw [← original n L k,card_image_of_injective _ (enum_iny L)] at hcard
    rcases (ReinasTrayecto.soporte n L k).2.1 with h|h <;> omega

theorem poissonUniforme :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ b : ℝ, 0 < b → b < 1 →
    ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r → ∃ a : ℕ, ∀ m ≥ a, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ), t < parada b n → ∀ z, ParcialLegal π t z →
    totalTC (Dfis m n) π t z < ρ → PesosFila n (n-t) (vivas π t z) B := by
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ',h⟩ := reconstruccionFisica
  refine ⟨max 1 (2*M),le_max_left _ _,?_⟩
  intro b hb hb'
  obtain ⟨r,hr,h⟩ := h b hb hb'
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb'
  obtain ⟨N₁,hN₁⟩ := poissonMascara hM hι hγ hγ' hb
  refine ⟨r,hr,fun ρ hp hp' => ?_⟩
  obtain ⟨a,h⟩ := h ρ hp hp'
  refine ⟨a,fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := h m hm
  refine ⟨N+N₀+N₁,?_⟩
  intro n hn h0 π t ht z hz hd
  obtain ⟨_,htn,hbₙ⟩ := hN₀ n (by omega) h0
  have hR := hN n (by omega) h0 π t ht.le z hz (by linarith only [hd,hp])
  obtain ⟨hu,hv⟩ := hN₁ n (by omega) h0 π t (ht.trans htn) (hbₙ t ht.le) z hz _
    (reconstruyeTC hR)
  exact pesosFila hu fun a ha => (hv a ha).trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))

/-- La realización depende sólo del germen. El logaritmo usado localmente
puede continuarse mediante otra determinación en el segmento. -/
theorem realizaGermen {f g : ℂ → ℂ} (he : g =ᶠ[𝓝 0] f)
    (h : Realiza U L w f r b K J n) : Realiza U L w g r b K J n := by
  obtain ⟨s,M,A,D,v,x,R,B,hs,hb,hn,H,ho,hv,hcal,hd,hc,hm⟩ := h
  refine ⟨s,M,A,D,v,x,R,B,hs,hb,hn,H,ho,hv,hcal,hd,hc,?_,hm.derivada,?_⟩
  · simpa only [he.eq_of_nhds] using hm.origen
  · intro a ha
    refine Eq.trans ?_ (hm.potencial a ha)
    apply congrArg ((2*r)^(a+1) • ·)
    apply jetCongr (k:=a+1)
    filter_upwards [he] with z hz
    simp only [relativo,hz,he.eq_of_nhds]

structure Escala (B K r : ℝ) (p : ℕ) : Prop where
  positiva : 0 < r
  pasos : 1 ≤ (p:ℝ)*r
  radio : 2*r/(1/64) ≤ 1/2
  baja : 2*(2*(2*r/(1/64))*(K*(2*(20*B)))) ≤ 1/2
  alta : 1 + 8*(2*(2*r/(1/64))*(K*(2*(20*B)))) ≤ K
  disco : 32*r*baseDisco (1/64) (K*(20*B + K*(2*(20*B)))) ≤ 1

theorem escalaComun (hB : 1 ≤ B) (hk : 2 ≤ K) (hd : 0 < δ) :
    ∃ (r : ℝ) (p : ℕ), Escala B K r p ∧ 4*r ≤ δ := by
  have hb := zero_le_one.trans hB
  have hK : 0 ≤ K := by linarith
  obtain ⟨a,_,ha,_,h₁,h₂,h₃,h₄⟩ := radioComun (by norm_num : (0:ℝ) < 1/64)
    (by positivity : 0 ≤ 20*B) hk
  let r := min a (δ/4)
  have hr : 0 < r := lt_min ha (by positivity)
  have hu : r ≤ a := min_le_left _ _
  obtain ⟨p,hp⟩ := exists_nat_ge (1/r)
  refine ⟨r,p,⟨hr,(div_le_iff₀ hr).mp hp,?_,?_,?_,?_⟩,?_⟩
  · exact le_trans (by gcongr) h₁
  · exact le_trans (by gcongr) h₂
  · exact le_trans (by gcongr) h₃
  · have hv : 0 ≤ baseDisco (1/64) (K*(20*B + K*(2*(20*B)))) := by
      unfold baseDisco
      positivity
    exact le_trans (by gcongr) h₄
  · linarith only [show r ≤ δ/4 from min_le_right _ _]

end
end ReinasRefina
