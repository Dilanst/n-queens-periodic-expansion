import ReinasInserta.Bosque

namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000


variable {n J p : ℕ} {b A B l : ℝ} {L D : Finset ℕ}
    {Y T : Finset (Fin n)} {U : Finset (Finset ℕ)} {w P : Finset ℕ → ℝ}

/-- Sólo se exige el control de hoja si no sobrevive ningún átomo
de más de dos líneas con masa positiva. -/
def SoloTorres (U : Finset (Finset ℕ)) (w : Finset ℕ → ℝ) (D : Finset ℕ) : Prop :=
  ∀ e ∈ fibrasFila U D, 0 < w e → e.card ≤ 2

/-- Los átomos positivos son vacantes oblicuas, torres o reinas
de las filas activas. Los de peso cero se conservan en el camino. -/
def Tipos (Y : Finset (Fin n)) (U : Finset (Finset ℕ)) (w : Finset ℕ → ℝ)
    (L : Finset ℕ) : Prop :=
  (∀ i ∈ Y, i.val ∈ L) ∧ ∀ e ∈ fibrasFila U L, 0 ≤ w e ∧
    (0 < w e → (∃ a, n ≤ a ∧ e = {a}) ∨
      (∃ i j : Fin n, e = {i.val,n+j.val}) ∨
      (∃ i ∈ Y, ∃ j : Fin n, e = cuatro i j))

inductive Alcance (U : Finset (Finset ℕ)) (w : Finset ℕ → ℝ)
    (L : Finset ℕ) (Y : Finset (Fin n)) : Finset ℕ → Finset (Fin n) → Prop where
  | inicio : Alcance U w L Y L Y
  | hijo {D T} {j : Fin n} {e} (h : Alcance U w L Y D T) (hj : j ∈ T)
      (he : e ∈ ramaFila U D j.val) (hw : 0 < w e) :
      Alcance U w L Y (D \ e) (T.erase j)

theorem conservaFilas (ht : Tipos Y U w L) (ha : Alcance U w L Y D T) :
    D ⊆ L ∧ T ⊆ Y ∧ ∀ i ∈ Y, i ∈ T ↔ i.val ∈ D := by
  induction ha with
  | inicio => exact ⟨Subset.rfl,Subset.rfl,fun i hi => iff_of_true hi (ht.1 i hi)⟩
  | @hijo D T j e _ hj he hw ih =>
    obtain ⟨hd,hs,hh⟩ := ih
    obtain ⟨he,hj'⟩ := mem_filter.mp he
    obtain ⟨he,he'⟩ := mem_filter.mp he
    have hu := (ht.2 e (mem_filter.mpr ⟨he,he'.trans hd⟩)).2 hw
    have unico (i : Fin n) : i.val ∈ e ↔ i = j := by
      refine ⟨fun hi => ?_, fun hij => hij.symm ▸ hj'⟩
      rcases hu with ⟨a,ha,rfl⟩|⟨u,v,rfl⟩|⟨u,_,v,rfl⟩
      · simp only [mem_singleton] at hi; omega
      · simp only [mem_insert,mem_singleton] at hi hj'; omega
      · exact ((filasOriginales _ _ _).mp hi).trans ((filasOriginales _ _ _).mp hj').symm
    refine ⟨(show D \ e ⊆ D from sdiff_subset).trans hd,(erase_subset _ _).trans hs,?_⟩
    intro i hi
    rw [mem_erase,mem_sdiff,hh i hi,unico,and_comm]

theorem vaciaDeTorres (ht : Tipos Y U w L) (ha : Alcance U w L Y D ∅) :
    SoloTorres U w D := by
  obtain ⟨hd,_,hh⟩ := conservaFilas ht ha
  intro e he hw
  obtain ⟨he,he'⟩ := mem_filter.mp he
  rcases (ht.2 e (mem_filter.mpr ⟨he,he'.trans hd⟩)).2 hw with
      ⟨a,_,rfl⟩|⟨i,j,rfl⟩|⟨i,hi,j,rfl⟩
  · simp
  · exact (card_insert_le _ _).trans (by simp)
  · have impossible := (hh i hi).mpr (he' ((filasOriginales _ _ _).mpr rfl))
    simp at impossible

def ConFilas (n J p : ℕ) (b A B l : ℝ) (U : Finset (Finset ℕ)) (w P : Finset ℕ → ℝ)
    (L : Finset ℕ) (h : ℕ) : Prop :=
  ∃ Y : Finset (Fin n), Y.card ≤ h ∧ Tipos Y U w L ∧
    ∀ D T, Alcance U w L Y D T →
      (SoloTorres U w D → Encierra (masaActiva U w D) (P D) l) ∧
      (¬SoloTorres U w D → ∃ j ∈ T, ∃ W F,
        EntradaMascara n J p b A B U D j.val W F ∧
        ∀ e ∈ ramaFila U D j.val, pesoMascara D W F e 1 =
          ((w e * Real.exp (P (D \ e) - P D) : ℝ) : ℂ))

theorem bosqueDeFilas {h : ℕ} (hh : ConFilas n J p b A B l U w P L h) :
    Bosque n J p b A B l U w P L h := by
  obtain ⟨Y,hY,ht,ha⟩ := hh
  suffices ∀ k : ℕ, ∀ D T, Alcance U w L Y D T → T.card ≤ k →
      Bosque n J p b A B l U w P D k from this h L Y .inicio hY
  intro k
  induction k with
  | zero =>
    intro D T hd hT
    have : T = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hT)
    subst T
    exact .hoja ((ha _ _ hd).1 (vaciaDeTorres ht hd))
  | succ k ih =>
    intro D T hd hT
    by_cases hs : SoloTorres U w D
    · exact .hoja ((ha _ _ hd).1 hs)
    obtain ⟨j,hj,hj'⟩ := (ha _ _ hd).2 hs
    obtain ⟨hL,hy,hf⟩ := conservaFilas ht hd
    refine Bosque.paso ((hf j (hy hj)).mp hj) ?_ hj' ?_
    · intro e he
      obtain ⟨he,hsub⟩ := mem_filter.mp (mem_filter.mp he).1
      exact (ht.2 e (mem_filter.mpr ⟨he,hsub.trans hL⟩)).1
    · intro e he hw
      exact ih _ _ (.hijo hd hj he hw) (by rw [card_erase_of_mem hj]; omega)

end
end ReinasInserta


namespace ReinasInserta
open ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

def DatosFisicos (n m J p : ℕ) (b A₀ : ℝ) (B lam η R Z V : ℝ) : Prop :=
  ∃ (κ : Type) (A : Finset κ) (r : κ → Fin m) (G : Finset κ → ℝ)
    (F : Finset (Fin m) → ℂ → ℂ) (c U C : ℝ),
    Z = Real.exp (c + G A) ∧ V = c + (F univ 1).re ∧
    R^2 ≤ 4/3 ∧ 0 ≤ C ∧ U + 24*C ≤ caja B*(n:ℝ)^2 ∧
    (∑ W ∈ A.powerset, (2:ℝ)^W.card * |diferenciaActiva G W|) ≤ U ∧
    (∀ Y, DifferentiableOn ℂ (F Y) (Metric.closedBall 0 4)) ∧
    (∀ Y, ∀ z : ℂ, ‖z‖ = 4 → ‖F Y z‖ ≤ C) ∧
    GermenComun F ∧
    ∀ Y : Finset (Fin m), (Y.card:ℝ) ≤ η*m →
      ∃ (U : Finset (Finset ℕ)) (w P : Finset ℕ → ℝ) (L : Finset ℕ),
      masaActiva U w L = Real.exp (c + porFilas A r G Y) ∧ P L = c + (F Y 1).re ∧
      ConFilas n J p b A₀ B (caja B*pesoOrden n J lam) U w P L Y.card

theorem sitiosFisicos {b A₀ : ℝ} (hb : 0 < b) (hA : 0 ≤ A₀) (J : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {m p : ℕ} {B lam η R Z V : ℝ}, constanteRecorte b A₀ J ≤ B →
    DatosFisicos n m J p b A₀ B lam η R Z V → DatosSitios n m J p B lam η R Z V := by
  filter_upwards [caraDelBosque hb hA J] with n hn
  rintro m p B lam η R Z V hB ⟨κ,A,r,G,F,c,U,C,hZ,hV,hR,hC,hc,hg,hd,hf,hu,hch⟩
  refine ⟨κ,A,r,G,F,c,U,C,hZ,hV,hR,hC,hc,hg,hd,hf,gradoDeGermen hd hu,?_⟩
  intro Y hY
  obtain ⟨D,w,P,L,h₁,h₂,h₃⟩ := hch Y hY
  rw [← h₁,← h₂]
  exact hn p B _ hB D w P L _ (bosqueDeFilas h₃)

def InterioresBosque : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ c A₀ B : ℝ, 0 < c ∧ 0 ≤ A₀ ∧ 
      constanteRecorte c A₀ J ≤ B ∧ ∃ N : ℕ,
      ∀ n ≥ N, 0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Baja π (parada b n) z ((procesoFisico Λlazos m J n).masas π (parada b n) z) (M*α) →
        DatosFisicos n (n-parada b n) J p c A₀ B lam η R (terminan (filasRuta π (parada b n)) z)
          (P J m b ρ π (parada b n) z)


theorem sitiosDelBosque (h : InterioresBosque) : InterioresSitios := by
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
  obtain ⟨N',hN'⟩ := eventually_atTop.1 (sitiosFisicos hc hA J)
  have hB₀ : 0 ≤ B := zero_le_one.trans ((le_max_left _ _).trans hB)
  refine ⟨B,hB₀,max N N',?_⟩
  intro n hn hp π z hz hd hc' ha
  exact hN' n (by omega) hB (hN n (by omega) hp π z hz hd hc' ha)

theorem llegadaDelBosque (h : InterioresBosque) : LlegaTres 2 :=
  llegaDeDatos (interioresDeSitios (sitiosDelBosque h))

end
end ReinasInserta
