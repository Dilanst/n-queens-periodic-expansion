import ReinasRecorte.Empalme
import ReinasRecorte.Hoja
import ReinasRecorte.Retorno

namespace ReinasRecorte
open ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

def FilasAbiertas (n J p : ℕ) (b A B l : ℝ) (U : Finset (Finset ℕ)) (w P : Finset ℕ → ℝ)
    (L : Finset ℕ) (h : ℕ) : Prop :=
  ∃ Y : Finset (Fin n), Y.card ≤ h ∧ Tipos Y U w L ∧
    ∀ D T, Alcance U w L Y D T →
      (SoloTorres U w D → ControlHoja U w D (P D) l) ∧
      (¬SoloTorres U w D → ∃ j ∈ T, ∃ W F,
        EntradaApertura n J p b A B U D j.val W F ∧
        ∀ e ∈ ramaFila U D j.val, pesoMascara D W F e 1 =
          ((w e * Real.exp (P (D \ e) - P D) : ℝ) : ℂ))

theorem pasaFilas {n J p h : ℕ} {b A B l : ℝ} {U : Finset (Finset ℕ)}
    {w P : Finset ℕ → ℝ} {L : Finset ℕ} (ha : 0 ≤ A)
    (hf : FilasAbiertas n J p b A B l U w P L h) :
    ConFilas n J p b (baseCoste A) B l U w P L h := by
  obtain ⟨Y,hY,ht,hr⟩ := hf
  refine ⟨Y,hY,ht,?_⟩
  intro D T hD
  obtain ⟨h₁,h₂⟩ := hr D T hD
  refine ⟨fun hs => hojaDeGamma (h₁ hs),?_⟩
  intro hs
  obtain ⟨j,hj,W,F,he,hw⟩ := h₂ hs
  exact ⟨j,hj,W,F,mascaraComun ha he,hw⟩

/-- Prescripciones físicas con soporte π. El gasto de la normalización
    y el de las familias de soportes comparten la reserva exponencial. -/
def Carga {κ : Type} (A : Finset κ) (Z : Finset κ → ℝ) (m : ℕ) (U : ℝ) : Prop :=
  ∃ (G R Zp : Finset κ → ℝ) (B r c P : ℝ)
    (J : Finset ℕ) (π : ℕ → Finset κ) (E : ℕ → Finset κ → ℝ) (w : ℕ → ℝ),
    0 < c ∧ normaSitios A G ≤ B ∧ normaSitios A R ≤ r ∧
    (∀ D ⊆ A, Zp D = Real.exp (G D) * (1 + R D)) ∧
    (∀ D ⊆ A, Z D - Zp D = ∑ i ∈ J, if π i ⊆ D then E i D else 0) ∧
    (∀ i ∈ J, normaSitios A (E i) ≤ Real.exp (-c*m) * w i) ∧
    (∑ i ∈ J, (2:ℝ)^(π i).card * w i) ≤ Real.exp P ∧
    B + P ≤ c*m/2 ∧ r + Real.exp (-c*m/2) ≤ 1/2 ∧ B + 2*(r + Real.exp (-c*m/2)) ≤ U

theorem cargaConjunta {κ : Type} {A : Finset κ} {Z : Finset κ → ℝ} {m : ℕ} {U : ℝ}
    (h : Carga A Z m U) :
    (∀ D ⊆ A, 0 < Z D ∧ Z D = Real.exp (Real.log (Z D))) ∧
    normaSitios A (fun D => Real.log (Z D)) ≤ U := by
  obtain ⟨G,R,Zp,B,r,c,P,J,π,E,w,_,hg,hr,hp,hf,he,hP,hs,hd,hu⟩ := h
  obtain ⟨hz,hb⟩ := retornoPrescripciones J π E w hg hr hp hf he hP hs hd
  exact ⟨hz,hb.trans hu⟩

def MasasDeEntrada (n m J p : ℕ) (b A₀ : ℝ) (B lam η R Z V : ℝ) : Prop :=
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
      FilasAbiertas n J p b A₀ B (caja B*pesoOrden n J lam) D w T L Y.card

theorem datosDeMasas {n m J p : ℕ} {b A₀ B lam η R Z V : ℝ} (ha : 0 ≤ A₀)
    (h : MasasDeEntrada n m J p b A₀ B lam η R Z V) :
    DatosFisicos n m J p b (baseCoste A₀) B lam η R Z V := by
  obtain ⟨κ,A,r,Zs,F,c,U,C,hZ,hV,hR,hC,hc,hg,hd,hf,hu,hch⟩ := h
  obtain ⟨hz,hb⟩ := cargaConjunta hg
  refine ⟨κ,A,r,fun D => Real.log (Zs D),F,c,U,C,?_,hV,hR,hC,hc,hb,hd,hf,hu,?_⟩
  · rw [hZ,Real.exp_add]
    exact congrArg (Real.exp c * ·) (hz A (Subset.refl _)).2
  · intro Y hY
    obtain ⟨D,w,T,L,h₁,h₂,h₃⟩ := hch Y hY
    refine ⟨D,w,T,L,?_,h₂,pasaFilas ha h₃⟩
    rw [h₁,Real.exp_add]
    apply congrArg (Real.exp c * ·)
    have cara (ι : Type) (f : κ → ι) (G : Finset ι) :
        porFilas A f Zs G = Real.exp (porFilas A f (fun D => Real.log (Zs D)) G) :=
      (hz _ (filter_subset (fun i => f i ∈ G) A)).2
    exact cara _ r Y

def ExteriorAbierto : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ p : ℕ, ∀ J : ℕ, 3 ≤ J →
    ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ c A B : ℝ, 0 < c ∧ 0 ≤ A ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m J n) b ρ).F π) t z →
        (procesoFisico Λlazos m J n).desvio π t z < ρ →
        ∃ (U : Finset (Finset ℕ)) (w F : Finset ℕ → ℂ → ℂ),
          EntradaApertura n J p c A B U (vivas π t z) (π ⟨t,h⟩).val w F ∧
          ExtremoMascara n t J U (vivas π t z) (π ⟨t,h⟩).val w F

theorem exteriorListo (h : ExteriorAbierto) : ExteriorMascaras := by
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
  refine ⟨c,baseCoste A,B,hc,baseCoste_nn hA,N,?_⟩
  intro n hn hn₀ π t ht hs z hz hx hdev
  obtain ⟨U,w,F,he,hf⟩ := hN n hn hn₀ π t ht hs z hz hx hdev
  exact ⟨U,w,F,mascaraComun hA he,hf⟩

def InteriorAbierto : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ c A₀ B : ℝ, 0 < c ∧ 0 ≤ A₀ ∧ 
      constanteRecorte c (baseCoste A₀) J ≤ B ∧ ∃ N : ℕ,
      ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m J n).masas π (parada b n) z) (M*α) →
        MasasDeEntrada n (n-parada b n) J p c A₀ B lam η R (terminan (filasRuta π (parada b n)) z)
          (P J m b ρ π (parada b n) z)


theorem interiorListo (h : InteriorAbierto) : InterioresBosque := by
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
  refine ⟨c,baseCoste A₀,B,hc,baseCoste_nn hA,hB,N,?_⟩
  exact fun n hn hp π z hz hd hc' ha => datosDeMasas hA (hN n hn hp π z hz hd hc' ha)

end
end ReinasRecorte
