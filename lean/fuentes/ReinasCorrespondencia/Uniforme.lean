import ReinasCorrespondencia.Motor
import ReinasCorrespondencia.Tablero

namespace ReinasCorrespondencia
open ReinasRecorte ReinasExtraccion
open ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

def CampoLocal (n J p : ℕ) (b A B : ℝ) (U : Atomos) (L : Finset ℕ)
    (j : ℕ) (w F : Finset ℕ → ℂ → ℂ) : Prop :=
  ∃ M C r K : ℝ, A = baseDiagramas*K^18 ∧ 1 ≤ K ∧ 0 ≤ r ∧ M * Real.exp C ≤ B ∧
    CaminoMascara U L j w F M C r p ∧ (∀ e ∈ U, AnalyticAt ℂ (w e) 0) ∧
    (∀ e ∈ U, e.Nonempty) ∧ Realiza U L w (F L) r b K J n ∧
    ∀ e ∈ ramaFila U L j, Realiza U (L \ e) w (F (L \ e)) r b K J n

theorem abreCampo {n J p j : ℕ} {b A B : ℝ} {U : Atomos} {L : Finset ℕ}
    {w F : Finset ℕ → ℂ → ℂ} (h : CampoLocal n J p b A B U L j w F) :
    EntradaApertura n J p b A B U L j w F := by
  obtain ⟨M,C,r,K,rfl,hk,hr,hm,hc,hw,hv,h,h'⟩ := h
  exact entradaRealizada hk hr hm hc hw hv h h'

/-- Las tasas externas se piden antes de recorrer las máscaras.
    Los parámetros del disco admiten los distintos equilibrios de los hijos. -/
def ExteriorCampos : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ p : ℕ, ∀ J : ℕ, 3 ≤ J →
    ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ c A B : ℝ, 0 < c ∧ 0 ≤ A ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        ∃ (q : Finset ℕ → ℝ) (F : Finset ℕ → ℂ → ℂ) (u : ℕ → ℂ),
          let L := vivas π t z
          let j := (π ⟨t,h⟩).val
          CampoLocal n J p c A B (catalogo n L) L j
            (recorrido (atomos n L) (filas n L) (columnas n L) (n-t) q) F ∧
          F L 1 = (potencialMascara Λlazos J n L (n-t) : ℂ) + ∑ l ∈ L, u l ∧
          ∀ e ∈ ramaFila (catalogo n L) L j, e ∈ atomos n L →
            (q e:ℂ) = Complex.exp (∑ l ∈ e, u l) ∧
            F (L \ e) 1 = (potencialMascara Λlazos J n (L \ e) (n-(t+1)) : ℂ) +
              ∑ l ∈ L \ e, u l

theorem preparaExterior (h : ExteriorCampos) : ExteriorAbierto := by
  intro b hb hb'
  obtain ⟨p,hp⟩ := h b hb hb'
  refine ⟨p,?_⟩
  intro J hJ
  obtain ⟨r,hr,hρ⟩ := hp J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ₀ hρ'
  obtain ⟨m₀,hm⟩ := hρ ρ hρ₀ hρ'
  refine ⟨m₀,?_⟩
  intro m hm₀
  obtain ⟨c,A,B,hc,hA,N,hN⟩ := hm m hm₀
  refine ⟨c,A,B,hc,hA,N,?_⟩
  intro n hn hn₀ π t ht hs z hz hx hdev
  obtain ⟨q,F,u,hQ⟩ := hN n hn hn₀ π t ht hs z hz hx hdev
  dsimp only at hQ
  refine ⟨_,_,_,abreCampo hQ.1,fun _ he => enCatalogo.mpr (Or.inl he),u,hQ.2.1,?_⟩
  intro e he
  constructor
  · intro ha
    have ho := hQ.2.2 e he ha
    exact ⟨by simpa only [recorrido,sub_self,zero_mul,zero_add,one_mul,if_pos ha] using ho.1,
      ho.2⟩
  · intro ha
    simp [recorrido,ha]

/-- La misma reducción se aplica a todas las filas del bosque,
    manteniendo la obligación de llegada en las hojas de torres. -/
def FilasCampos (n J p : ℕ) (b A B l : ℝ) (U : Finset (Finset ℕ)) (w P : Finset ℕ → ℝ)
    (L : Finset ℕ) (h : ℕ) : Prop :=
  ∃ Y : Finset (Fin n), Y.card ≤ h ∧ Tipos Y U w L ∧
    ∀ D T, Alcance U w L Y D T →
      (SoloTorres U w D → ControlHoja U w D (P D) l) ∧
      (¬SoloTorres U w D → ∃ j ∈ T, ∃ W F,
        CampoLocal n J p b A B U D j.val W F ∧
        ∀ e ∈ ramaFila U D j.val, pesoMascara D W F e 1 =
          ((w e * Real.exp (P (D \ e) - P D) : ℝ) : ℂ))

theorem preparaFilas {n J p h : ℕ} {b A B l : ℝ} {U : Atomos}
    {w P : Finset ℕ → ℝ} {L : Finset ℕ} (hf : FilasCampos n J p b A B l U w P L h) :
    FilasAbiertas n J p b A B l U w P L h := by
  obtain ⟨Y,hY,ht,hr⟩ := hf
  refine ⟨Y,hY,ht,?_⟩
  intro D T hD
  obtain ⟨h₁,h₂⟩ := hr D T hD
  refine ⟨h₁,?_⟩
  intro hs
  obtain ⟨j,hj,W,F,he,hw⟩ := h₂ hs
  exact ⟨j,hj,W,F,abreCampo he,hw⟩

def MasasCampos (n m J p : ℕ) (b A₀ : ℝ) (B lam η R Z V : ℝ) : Prop :=
  ∃ (κ : Type) (A : Finset κ) (r : κ → Fin m) (Zs : Finset κ → ℝ)
    (F : Finset (Fin m) → ℂ → ℂ) (c U C : ℝ),
    Z = Real.exp c * Zs A ∧ V = c + (F univ 1).re ∧
    R^2 ≤ 4/3 ∧ 0 ≤ C ∧ U + 24*C ≤ caja B*(n:ℝ)^2 ∧ Carga A Zs m U ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (Metric.closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ C) ∧
    GermenComun F ∧
    ∀ Y : Finset (Fin m), (Y.card:ℝ) ≤ η*m →
      ∃ (D : Finset (Finset ℕ)) (w T : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva D w L = Real.exp c * porFilas A r Zs Y ∧ T L = c + (F Y 1).re ∧
      FilasCampos n J p b A₀ B (caja B*pesoOrden n J lam) D w T L Y.card

theorem preparaMasas {n m J p : ℕ} {b A₀ B lam η R Z V : ℝ}
    (h : MasasCampos n m J p b A₀ B lam η R Z V) :
    MasasDeEntrada n m J p b A₀ B lam η R Z V := by
  obtain ⟨κ,A,r,Zs,F,c,U,C,hz,hv,hr,hc,hu,ht,ha,hf,hg,hY⟩ := h
  refine ⟨κ,A,r,Zs,F,c,U,C,hz,hv,hr,hc,hu,ht,ha,hf,hg,?_⟩
  intro Y h
  obtain ⟨D,w,T,L,hm,he,hF⟩ := hY Y h
  exact ⟨D,w,T,L,hm,he,preparaFilas hF⟩

def InteriorCampos : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ c A₀ B : ℝ, 0 < c ∧ 0 ≤ A₀ ∧ 
      constanteRecorte c (baseCoste A₀) J ≤ B ∧ ∃ N : ℕ,
      ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m J n).masas π (parada b n) z) (M*α) →
        MasasCampos n (n-parada b n) J p c A₀ B lam η R (terminan (filasRuta π (parada b n)) z)
          (P J m b ρ π (parada b n) z)

theorem preparaInterior (h : InteriorCampos) : InteriorAbierto := by
  intro M hM
  obtain ⟨a,ha,h₀⟩ := h M hM
  refine ⟨a,ha,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨p,lam,η,R,hl,he,he',hr,hr',h₁⟩ := h₀ α hα hα' b hb hb'
  refine ⟨p,lam,η,R,hl,he,he',hr,hr',?_⟩
  intro J hJ
  obtain ⟨r,hr,h₂⟩ := h₁ J hJ
  refine ⟨r,hr,?_⟩
  intro ρ hρ hρ' hs
  obtain ⟨m₀,h₃⟩ := h₂ ρ hρ hρ' hs
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨c,A₀,B,hc,hA,hB,N,hN⟩ := h₃ m hm
  refine ⟨c,A₀,B,hc,hA,hB,N,?_⟩
  exact fun n hn hp π z hz hd hc' ha => preparaMasas (hN n hn hp π z hz hd hc' ha)

end
end ReinasCorrespondencia
