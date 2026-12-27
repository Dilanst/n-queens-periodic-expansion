import ReinasDiscos

namespace ReinasMetas.Hojas
open Finset Filter Topology Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000

variable {n s J : ℕ} {U : Finset (Finset ℕ)} {w : Finset ℕ → ℝ} {L : Finset ℕ}
  (H : PlanoTorres s U L w) (D : Fin s → Fin s → ℝ)

/-- El plano físico fija ambas numeraciones. Se incluyen en el catálogo
    de deformación también los pares ausentes del catálogo físico. -/
def filasDe := univ.image H.fila
def colsDe := univ.image H.col
def auxiliar : Finset (Finset ℕ) :=
  (univ.image (fun p : Fin s × Fin s => H.par p.1 p.2)) ∪
    H.V.image (fun v => {v})

def inicial := precioOrigen (filasDe H) (colsDe H) s

theorem enAuxiliar {e : Finset ℕ} : e ∈ auxiliar H ↔
    (∃ i j, e = H.par i j) ∨ ∃ v ∈ H.V, e = {v} := by
  simp only [auxiliar,mem_union,mem_image,mem_univ,true_and,Prod.exists]
  simp only [eq_comm]

theorem cadaPar (i j : Fin s) : H.par i j ∈ fibrasFila (auxiliar H) L := by
  refine mem_filter.mpr ⟨(enAuxiliar H).mpr (Or.inl ⟨i,j,rfl⟩),?_⟩
  exact insert_subset ((H.particion _).mpr (Or.inl ⟨i,rfl⟩))
    (singleton_subset_iff.mpr ((H.particion _).mpr (Or.inr (Or.inl ⟨j,rfl⟩))))

theorem cadaVacante {v : ℕ} (hv : v ∈ H.V) : {v} ∈ fibrasFila (auxiliar H) L := by
  refine mem_filter.mpr ⟨(enAuxiliar H).mpr (Or.inr ⟨v,hv,rfl⟩),?_⟩
  exact singleton_subset_iff.mpr ((H.particion v).mpr (Or.inr (Or.inr hv)))

theorem auxiliarNoVacio (e : Finset ℕ) (he : e ∈ auxiliar H) : e.Nonempty := by
  rcases (enAuxiliar H).mp he with ⟨i,j,rfl⟩|⟨v,_,rfl⟩
  · exact ⟨_,mem_insert_self _ _⟩
  · exact ⟨_,mem_singleton_self _⟩

theorem enFilas (k : ℕ) : k ∈ filasDe H ↔ ∃ i, k = H.fila i := by
  simp [filasDe,eq_comm]

theorem enCols (k : ℕ) : k ∈ colsDe H ↔ ∃ j, k = H.col j := by
  simp [colsDe,eq_comm]

theorem fueraEjes {v : ℕ} (hv : v ∈ H.V) : v ∉ filasDe H ∧ v ∉ colsDe H := by
  rw [enFilas,enCols]
  constructor
  · rintro ⟨i,rfl⟩
    exact H.hfv i hv
  · rintro ⟨j,rfl⟩
    exact H.hcv j hv

theorem parUnico (i j a b : Fin s) :
    H.par i j = H.par a b ↔ i = a ∧ j = b := by
  refine ⟨fun h => ⟨?_,?_⟩,?_⟩
  · apply (H.enParFila i a b).mp
    rw [← h]
    exact (H.enParFila _ _ _).mpr rfl
  · apply (H.enParCol j a b).mp
    rw [← h]
    exact (H.enParCol _ _ _).mpr rfl
  · rintro ⟨rfl,rfl⟩
    rfl

theorem inicialPar (i j : Fin s) : inicial H (H.par i j) = (s:ℝ)⁻¹ := by
  have hh : parOrigen (filasDe H) (colsDe H) (H.par i j) :=
    ⟨_,(enFilas H _).mpr ⟨i,rfl⟩,_,(enCols H _).mpr ⟨j,rfl⟩,rfl⟩
  rw [inicial,precioOrigen,if_pos hh]

theorem inicialVacante {v : ℕ} (hv : v ∈ H.V) : inicial H {v} = 1 := by
  obtain ⟨hf,hc⟩ := fueraEjes H hv
  have hn : ¬parOrigen (filasDe H) (colsDe H) {v} := by
    rintro ⟨a,ha,b,_,he⟩
    have hh : a ∈ ({v} : Finset ℕ) := he.symm ▸ mem_insert_self _ _
    exact hf ((mem_singleton.mp hh) ▸ ha)
  have hh : vacOrigen (filasDe H) (colsDe H) {v} := ⟨v,hf,hc,rfl⟩
  rw [inicial,precioOrigen,if_neg hn,if_pos hh]

theorem inicialPositivo (hs : 0 < s) (e : Finset ℕ) (he : e ∈ auxiliar H) :
    0 < inicial H e := by
  rcases (enAuxiliar H).mp he with ⟨i,j,rfl⟩|⟨v,hv,rfl⟩
  · rw [inicialPar]
    positivity
  · rw [inicialVacante H hv]
    exact zero_lt_one

/-- Se copian las etiquetas, incluidas las vacantes. No se escoge una
    nueva equivalencia para ninguno de los dos ejes. -/
def planoInicial : PlanoTorres s (auxiliar H) L (inicial H) where
  fila := H.fila
  col := H.col
  V := H.V
  hf := H.hf
  hc := H.hc
  hfc := H.hfc
  hfv := H.hfv
  hcv := H.hcv
  particion := H.particion
  vacantes := fun _ h => cadaVacante H h
  noVacio := fun e he _ => auxiliarNoVacio H e (mem_filter.mp he).1
  enFila := by
    intro e he _ i hi
    rcases (enAuxiliar H).mp (mem_filter.mp he).1 with ⟨a,b,rfl⟩|⟨v,hv,rfl⟩
    · exact ⟨b,by rw [(H.enParFila _ _ _).mp hi]; rfl⟩
    · exact (H.hfv i ((mem_singleton.mp hi).symm ▸ hv)).elim
  enV := by
    intro e he _ v hv he'
    rcases (enAuxiliar H).mp (mem_filter.mp he).1 with ⟨a,b,rfl⟩|⟨u,_,rfl⟩
    · exact (H.fueraPar _ hv _ _ he').elim
    · rw [mem_singleton.mp he']

theorem mismosEjes :
    (planoInicial H).fila = H.fila ∧ (planoInicial H).col = H.col ∧
    (planoInicial H).V = H.V ∧ (planoInicial H).par = H.par ∧
    (planoInicial H).cub = H.cub := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem admiteTodas (σ : Equiv.Perm (Fin s)) : (planoInicial H).admite σ :=
  fun i => cadaPar H i (σ i)

theorem entradaInicial (i j : Fin s) : (planoInicial H).entrada i j = (s:ℝ)⁻¹ := by
  change (if H.par i j ∈ fibrasFila (auxiliar H) L then inicial H (H.par i j) else 0) = _
  rw [if_pos (cadaPar H i j),inicialPar]

theorem fondo : FondoAxial (auxiliar H) L (filasDe H) (colsDe H) s := by
  refine ⟨fun k h => (H.particion _).mpr (Or.inl ((enFilas H k).mp h)),
    fun k h => (H.particion _).mpr (Or.inr (Or.inl ((enCols H k).mp h))),?_,?_,?_,?_,?_,?_⟩
  · apply disjoint_left.mpr
    intro k hk hk'
    obtain ⟨i,hi⟩ := (enFilas H k).mp hk
    obtain ⟨j,hj⟩ := (enCols H k).mp hk'
    exact H.hfc i j (hi.symm.trans hj)
  · rw [filasDe,card_image_of_injective _ H.hf,card_univ,Fintype.card_fin]
  · rw [colsDe,card_image_of_injective _ H.hc,card_univ,Fintype.card_fin]
  · intro a ha b hb
    obtain ⟨i,rfl⟩ := (enFilas H _).mp ha
    obtain ⟨j,rfl⟩ := (enCols H _).mp hb
    exact (mem_filter.mp (cadaPar H i j)).1
  · intro v hv hf hc
    rcases (H.particion v).mp hv with h|h|h
    · exact (hf ((enFilas H v).mpr h)).elim
    · exact (hc ((enCols H v).mpr h)).elim
    · exact (mem_filter.mp (cadaVacante H h)).1
  · intro e he
    rcases (enAuxiliar H).mp (mem_filter.mp he).1 with ⟨i,j,rfl⟩|⟨v,hv,rfl⟩
    · have hf : H.par i j ∩ filasDe H = {H.fila i} := by
        ext k
        rw [mem_inter,mem_singleton]
        constructor
        · rintro ⟨hk,hk'⟩
          obtain ⟨a,rfl⟩ := (enFilas H k).mp hk'
          rw [(H.enParFila _ _ _).mp hk]
        · rintro rfl
          exact ⟨(H.enParFila _ _ _).mpr rfl,(enFilas H _).mpr ⟨i,rfl⟩⟩
      have hc : H.par i j ∩ colsDe H = {H.col j} := by
        ext k
        rw [mem_inter,mem_singleton]
        constructor
        · rintro ⟨hk,hk'⟩
          obtain ⟨b,rfl⟩ := (enCols H k).mp hk'
          rw [(H.enParCol _ _ _).mp hk]
        · rintro rfl
          exact ⟨(H.enParCol _ _ _).mpr rfl,(enCols H _).mpr ⟨j,rfl⟩⟩
      simp [hf,hc]
    · obtain ⟨hf,hc⟩ := fueraEjes H hv
      simp [hf,hc]

/-- El camino nace en precioOrigen y termina en D. Su pendiente se
    calcula sólo sobre los pares y se anula exactamente en las vacantes. -/
def pendiente (e : Finset ℕ) : ℂ :=
  ∑ i, ∑ j, if e = H.par i j then (centrada D (i,j):ℂ) else 0

def curva (e : Finset ℕ) (z : ℂ) : ℂ := (inicial H e:ℂ) + z * pendiente H D e

theorem curvaAnalitica (e : Finset ℕ) : AnalyticAt ℂ (curva H D e) 0 := by
  unfold curva
  exact analyticAt_const.add (analyticAt_id.mul analyticAt_const)

theorem curvaPar (i j : Fin s) (z : ℂ) :
    curva H D (H.par i j) z = (s:ℂ)⁻¹ + z * (centrada D (i,j):ℂ) := by
  have hp : pendiente H D (H.par i j) = (centrada D (i,j):ℂ) := by
    unfold pendiente
    rw [sum_eq_single_of_mem i (mem_univ _)]
    · rw [sum_eq_single_of_mem j (mem_univ _),if_pos rfl]
      intro b _ hb
      exact if_neg (fun he => hb ((parUnico H _ _ _ _).mp he).2.symm)
    · intro a _ ha
      exact sum_eq_zero fun b _ => if_neg (fun he => ha ((parUnico H _ _ _ _).mp he).1.symm)
  rw [curva,inicialPar,hp,Complex.ofReal_inv,Complex.ofReal_natCast]

theorem curvaVacante {v : ℕ} (hv : v ∈ H.V) (z : ℂ) : curva H D {v} z = 1 := by
  have hp : pendiente H D {v} = 0 := by
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => if_neg ?_
    intro he
    exact H.fueraPar v hv i j (he ▸ mem_singleton_self v)
  rw [curva,inicialVacante H hv,hp,mul_zero,add_zero,Complex.ofReal_one]

theorem extremoPar (i j : Fin s) : curva H D (H.par i j) 1 = (D i j:ℂ) := by
  rw [curvaPar,one_mul,centrada,Complex.ofReal_sub,Complex.ofReal_inv,Complex.ofReal_natCast]
  simp

theorem admiteCeros (hs : 0 < s) (i j : Fin s) (h : D i j = 0) :
    0 < (planoInicial H).entrada i j ∧ curva H D (H.par i j) 1 = 0 := by
  rw [entradaInicial,extremoPar,h,Complex.ofReal_zero]
  exact ⟨by positivity,rfl⟩

theorem origen : OrigenPlano (auxiliar H) L (filasDe H) (colsDe H) s (curva H D) := by
  intro e _
  rw [curva,zero_mul,add_zero]
  rfl

theorem particion (hs : 0 < s) :
    particionMascara (auxiliar H) (curva H D) L = perDisco D :=
  particionAxial (planoInicial H) (admiteTodas H)
    (fun e he hz => ((inicialPositivo H hs e (mem_filter.mp he).1).ne' hz).elim)
    (fun _ hv => curvaVacante H D hv) (curvaPar H D)

variable {K r b R B A lam V : ℝ} {P : ℂ → ℂ}

theorem apertura (hs : 0 < s) (hk : 1 ≤ K) (hr : 0 ≤ r)
    (h : Realiza (auxiliar H) L (curva H D) P r b K J n) :
    Apertura (perDisco D) P r b (baseDiagramas*K^18) J n :=
  aperturaAxial (planoInicial H) (admiteTodas H)
    (fun e he hz => ((inicialPositivo H hs e (mem_filter.mp he).1).ne' hz).elim)
    (fun _ hv => curvaVacante H D hv) (curvaPar H D) hk hr
    (fun e _ => curvaAnalitica H D e) (auxiliarNoVacio H) h

end
end ReinasMetas.Hojas
