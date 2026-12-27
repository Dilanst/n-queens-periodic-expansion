import ExistenciaC2
import ReinasC2Articulo.Datos

/-! Las tasas de la fila y de la llegada, a todo orden fijo K. Generaliza `FilaCuarta 3` y `LlegaTres 2`. -/
namespace ReinasOrdenK
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico ReinasTasas ReinasInserta
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

/-- Como `FilaCuarta K`, con la tasa n^(-(K+1)). -/
def FilaOrden (K : ℕ) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ C : ℝ, 0 ≤ C ∧ ∃ N : ℕ, ∀ n ≥ N, 0 < n →
      ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n → ∀ z, ParcialLegal π t z →
        sinSalida π ((para (procesoFisico Λlazos m K n) b ρ).F π) t z →
        (procesoFisico Λlazos m K n).desvio π t z < ρ →
        |ReinasTasas.fila K m b ρ π t h z - 1| ≤ C / (n:ℝ)^(K+1)

def CorteK (k i : ℕ) (M α b : ℝ) : Prop :=
  ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r → b + ρ/b < α →
    ∃ a : ℕ, ∀ m ≥ a, ∃ C : ℝ, 0 ≤ C ∧
      LlegadaFisica Λlazos i m b ρ α M (fun n => C / (n:ℝ)^k)

/-- Como `LlegaTres K`, con la tasa n^(-(K+1)). -/
def LlegaOrden (K : ℕ) : Prop :=
  ∀ M : ℝ, 0 < M → ∃ α₀ : ℝ, 0 < α₀ ∧ ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → CorteK (K+1) K M α b

theorem cambiaCorteK {i j k : ℕ} {M α b : ℝ}
    (hc : Cerca i j k b) (hf : CorteK k i M α b) : CorteK k j M α b := by
  obtain ⟨A,r,hA,hr,h⟩ := hc
  obtain ⟨r',hr',h'⟩ := hf
  refine ⟨min r r',lt_min hr hr',fun ρ hρ hρ' hs => ?_⟩
  obtain ⟨a,ha⟩ := h ρ hρ (le_min_iff.mp hρ').1
  obtain ⟨a',ha'⟩ := h' ρ hρ (le_min_iff.mp hρ').2 hs
  refine ⟨max a a',fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := ha m (by omega)
  obtain ⟨C,hC,N',hN'⟩ := ha' m (by omega)
  refine ⟨A+C,by positivity,max N N',?_⟩
  intro n hn hp π z hz hd hco hba
  have hd' : totalTC (Dfis m n) π (parada b n) z < ρ := hd
  have hq := hN n (by omega) hp π (parada b n) le_rfl z hz (by linarith only [hd',hρ])
  refine ampliar (hN' n (by omega) hp π z hz hd hco hba) ?_
  dsimp only
  rw [add_div]
  exact add_le_add hq le_rfl


theorem filaK (ho : Exterior) {K : ℕ} (hK : 3 ≤ K) : FilaOrden K := by
  intro b hb hb1
  obtain ⟨p,hp'⟩ := ho b hb hb1
  obtain ⟨J,hJ⟩ := escogeJ K 0 one_pos one_pos (tasa_pos p)
  obtain ⟨A,r,hA,hr,h⟩ := cola hb hb1 hJ.1
  obtain ⟨r',hr',h'⟩ := hp' J (hK.trans hJ.1)
  refine ⟨min r r',lt_min hr hr',fun ρ hρ hρ' => ?_⟩
  obtain ⟨a,ha⟩ := h ρ hρ (le_min_iff.mp hρ').1
  obtain ⟨a',ha'⟩ := h' ρ hρ (le_min_iff.mp hρ').2
  refine ⟨max a a',fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := ha m (by omega)
  obtain ⟨B,hB,N',hN'⟩ := ha' m (by omega)
  let C := caja B
  have hC : 0 ≤ C := caja_pos hB
  obtain ⟨L,hL⟩ := saltoPequeno hρ
  refine ⟨Real.exp (2*A) * (2*A) * (1+C) + C,by positivity,N+N'+L,?_⟩
  intro n hn hp π t ht htb z hz hs hd
  have hd' : totalTC (Dfis m n) π t z < ρ := hd
  have hh := hN n (by omega) hp π
  have hx : |ReinasTasas.fila J m b ρ π t ht z - 1| ≤ C/(n:ℝ)^(K+1) := by
    obtain ⟨ι,s,V,hV,he⟩ := hN' n (by omega) hp π t ht htb z hz hs hd
    rw [← he]
    refine (continua hp hB hV).trans ?_
    have u := hJ.2.2.2.2
    unfold ReinasInserta.pesoOrden
    refine (mul_le_mul_of_nonneg_left (bajaPotencia n (K+1) hp ?_) hC).trans_eq (by ring)
    push_cast
    linarith only [u]
  have hy := hh t htb.le z hz (by linarith only [hd',hρ])
  have h1 : 1 ≤ (n:ℝ)^(K+1) := one_le_pow₀ (by exact_mod_cast hp)
  let d := 2*A/(n:ℝ)^(K+1)
  unfold ReinasTasas.fila at hx ⊢
  refine (perturba _ _ _ (by positivity) (show 0 ≤ d by unfold d; positivity) hx ?_).trans ?_
  · intro k hk
    obtain ⟨hlegal,hdc⟩ := hija ht hz hd' (hL n (by omega) hp) hk
    have hv := hh (t+1) htb _ hlegal hdc
    rw [abs_sub_comm,sub_sub_sub_comm]
    exact (abs_sub _ _).trans ((add_le_add hv hy).trans_eq (by unfold d;ring))
  · have he := Real.exp_le_exp.mpr (show d ≤ 2*A from div_le_self (by positivity) h1)
    have hl := div_le_self hC h1
    calc
      _ ≤ Real.exp (2*A) * d * (1+C) + C/(n:ℝ)^(K+1) := by
        unfold d at *
        gcongr
      _ = _ := by unfold d; ring


theorem llegaK (ho : Interiores) {K : ℕ} (hK : 2 ≤ K) : LlegaOrden K := by
  intro M hM
  obtain ⟨α₀,hα₀,hh⟩ := ho M hM
  refine ⟨α₀,hα₀,?_⟩
  intro α hα hα' b hb hb'
  obtain ⟨p,lam,η,R,hl,he,he',hr,hr',h⟩ := hh α hα hα' b hb hb'
  obtain ⟨J,hJ⟩ := escogeJ K (potencia K η R) hl (tasa_pos p) one_pos
  apply cambiaCorteK (i:=J) (j:=K) (cola hb hb' hJ.1)
  obtain ⟨r,h0,hh0⟩ := h J (hK.trans hJ.1)
  refine ⟨r,h0,fun ρ hρ hρ' hs => ?_⟩
  obtain ⟨m₀,hh1⟩ := hh0 ρ hρ hρ' hs
  refine ⟨m₀, fun m hm => ?_⟩
  obtain ⟨B,hB,N,hN⟩ := hh1 m hm
  obtain ⟨L,N',hL,hN'⟩ := cotaCosteLlegada hJ (decae_pos hb he)
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb'
  obtain ⟨T,hT⟩ := exists_nat_gt (2*caja B)
  have hC := caja_pos hB
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  refine ⟨(2*(8/η)+1)*caja B*L, by positivity, N+N'+N₀+T, ?_⟩
  intro n hn hp π z hz hd hc ha
  have hu : b*(n:ℝ) ≤ ((n-parada b n:ℕ):ℝ) :=
    (hN₀ n (by omega) hp).2.2 (parada b n) le_rfl
  have hsmall : caja B * pesoOrden n J (tasa p) ≤ 1/2 := by
    have hσ := potencia_nn he he' hr K
    have hv := hJ.2.2.2.1
    have hKn : 2*caja B ≤ n := hT.le.trans (by exact_mod_cast (show T ≤ n by omega))
    unfold ReinasInserta.pesoOrden
    refine (mul_le_mul_of_nonneg_left (bajaPotencia n 1 hp ?_) hC).trans ?_
    · push_cast; have : (0:ℝ) ≤ K := Nat.cast_nonneg K; linarith only [hv,hσ,this]
    rw [pow_one, ← mul_div_assoc,mul_one,div_le_iff₀ (by positivity : 0 < (n:ℝ))]
    linarith only [hKn]
  have hi := encierraLlegada hp (Nat.sub_le n (parada b n)) hb hu he he' hr hr' hB hsmall
    (hN n (by omega) hp π z hz hd hc ha) K
  obtain ⟨hz',hE⟩ := encierraIff.mp hi
  apply encierraIff.mpr
  refine ⟨hz',hE.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left (hN' n (by omega) hp)
    (by positivity : 0 ≤ (2*(8/η)+1)*caja B)).trans_eq (by rw [← mul_div_assoc])


theorem filas (K : ℕ) (hK : 3 ≤ K) : FilaOrden K :=
  filaK (ReinasC2Articulo.Datos.exterior (ReinasC2Filas.condicionIff.mp
    (ReinasC2Cierre.Inserciones.condicionIff.mpr (by
      rw [ReinasC2Fisica.condicionIff]
      exact ReinasC2Restos.insercionesIff.mpr (ReinasC2Pesos.inserciones.mp
        (ReinasC2Absorcion.filasIff.mp FilasR6.filasCerrada)))))) hK

theorem llegadas (K : ℕ) (hK : 2 ≤ K) : LlegaOrden K :=
  llegaK (interioresDeSitios (ReinasC2Articulo.Datos.sitios
    (ReinasC2Cierre.caras ReinasExistenciaC2.llegada))) hK

end
end ReinasOrdenK
#print axioms ReinasOrdenK.filas
#print axioms ReinasOrdenK.llegadas
