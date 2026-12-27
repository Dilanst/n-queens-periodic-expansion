import ReinasTasas.Escalas

namespace ReinasTasas
open Filter Topology Finset ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasMascara ReinasEnergia ReinasEstabilidad ReinasExistencia
open ReinasPaso ReinasGanancia ReinasOperador ReinasAnaliticas ReinasPuente ReinasMomentos
open ReinasDiscrepancia ReinasTramo
noncomputable section
open scoped Classical
set_option maxHeartbeats 3200000

variable {n : ℕ} {L : Finset ℕ}

/-- El peso de Poisson DESPUÉS de insertar, puesto en las coordenadas
del padre. El transporte de la acción escalar no identifica estos pesos. -/
theorem pesoHijo {e : Ind n L} {v : Fin L.card → ℝ} {p : Ind n L → ℝ}
    {ε : ℝ} (he : ∃ w, ∀ i, p i = Real.exp (lectura (inc n L) w i))
    (hv : Equilibra (inc n L) e v p ε) :
    let T := L \ enumera (atomos n L) e
    ∃ f : Ind n T → Ind n L, Function.Injective f ∧
      univ.image f = (retirados (inc n L) e)ᶜ ∧
      (∀ i, enumera (atomos n L) (f i) = enumera (atomos n T) i) ∧
      (∀ i, (inc n L (f i)).card = (inc n T i).card) ∧
      ∀ i, puntoEscala n T 0 i = p (f i) * Real.exp (salto (inc n L) e v (f i)) := by
  intro T
  obtain ⟨w,hw⟩ := he
  have hT : T ⊆ L := sdiff_subset
  obtain ⟨g,hg,eg⟩ := subenum hT
  obtain ⟨f,hf,ef⟩ := subenum (conservaSub (n:=n) hT)
  have hI : univ.image f = (retirados (inc n L) e)ᶜ := by
    ext i
    rw [conservadas]
    constructor
    · rintro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      rw [ef]
      exact enum_mem _ _
    · intro hi
      obtain ⟨j,hj⟩ := enum_ex hi
      exact mem_image.mpr ⟨j,mem_univ _,enum_iny _ ((ef j).trans hj)⟩
  have hsub (j) : g j ∈ (inc n L e)ᶜ := by
    rw [mem_compl,reduce_mem,eg]
    exact (mem_sdiff.mp (enum_mem T j)).2
  have him (i) : (inc n T i).image g = inc n L (f i) := by
    apply igualPorImagen (enum_iny L)
    have ec : enumera L ∘ g = enumera T := funext eg
    rw [image_image,ec,original,original,ef]
  refine ⟨f,hf,hI,ef,fun i => by rw [← him,card_image_of_injective _ hg],?_⟩
  let u (i : Ind n T) := p (f i) * Real.exp (salto (inc n L) e v (f i))
  have hu : EsPunto n T 0 u := by
    refine ⟨fun i => ?_,?_,fun i _ => by simp,⟨fun j => w (g j) + v (g j),fun i => ?_⟩⟩
    · unfold u
      rw [hw]
      positivity
    · intro j _
      have hfil : (retirados (inc n L) e)ᶜ.filter (fun i => g j ∈ inc n L i) =
          (univ.filter (fun i => j ∈ inc n T i)).image f := by
        rw [← hI,filter_image]
        apply congrArg (Finset.image f)
        ext i
        rw [mem_filter,mem_filter,← him i,hg.mem_finset_image]
      have h := hv.2.2.2.2.2.1 (g j) (hsub j)
      rw [hfil,sum_image hf.injOn] at h
      exact h
    · have hi : f i ∈ (retirados (inc n L) e)ᶜ := by rw [← hI]; exact mem_image_of_mem _ (mem_univ _)
      have hh : u i = Real.exp (lectura (inc n T) (fun j => w (g j) + v (g j)) i) := by
        unfold u
        rw [hw,enVivos hi,← Real.exp_add]
        unfold ReinasMascara.lectura
        rw [← him i,sum_image hg.injOn,sum_image hg.injOn,sum_add_distrib]
      simpa using hh
  exact fun i => congrFun (puntoUnico (puntoElegido ⟨u,hu⟩) hu) i

/-- Las ecuaciones de equilibrio mayoran la masa por el número de líneas.
La desigualdad sigue siendo válida si no existen terminaciones. -/
theorem masaLineas {p : Ind n L → ℝ}
    (hp : ∀ i, 0 ≤ p i) (he : equilibrioEn (inc n L) univ p univ) :
    ∑ i, p i ≤ (L.card:ℝ) := by
  calc
    _ ≤ ∑ i, ∑ j, if j ∈ inc n L i then p i else 0 := by
      apply sum_le_sum
      intro i _
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul]
      apply le_mul_of_one_le_left (hp i)
      exact_mod_cast (show 1 ≤ (inc n L i).card by rcases (soporte n L i).2.1 with h|h <;> omega)
    _ = _ := by
      rw [sum_comm]
      have hs (j : Fin L.card) : (∑ i, if j ∈ inc n L i then p i else 0) = 1 := by
        rw [←sum_filter]; exact he j (mem_univ _)
      simp [hs]

def constanteTV (B : ℝ) := 4 + (Real.exp 2 * 4) * 6 * B

/-- La distancia ℓ¹ se toma con cero en las posiciones retiradas. -/
def totalVar (n : ℕ) (L T : Finset ℕ) :=
  ∑ a : Ind n L, |masaPoisson n T (enumera (atomos n L) a) - puntoEscala n L 0 a|

theorem variacionMasas {e : Ind n L} {ε B : ℝ}
    (hn : 0 < n) (hr : L.card ≤ 6*n) (h0 : 0 ≤ ε) (hs : ε ≤ 1/2)
    (hB : ε ≤ B / (n:ℝ))
    (hp : EsPunto n L 0 (puntoEscala n L 0))
    (hc : ∀ i, (inc n L i).card = 4 → puntoEscala n L 0 i ≤ ε)
    {v : Fin L.card → ℝ} (hv : Equilibra (inc n L) e v (puntoEscala n L 0) ε) :
    let T := L \ enumera (atomos n L) e
    totalVar n L T ≤ constanteTV B ∧
    |casillasDos (inc n T) (puntoEscala n T 0) - casillasDos (inc n L) (puntoEscala n L 0)| ≤
      ((Real.exp 2 + 1)*B*constanteTV B)/(n:ℝ) := by
  intro T
  let p := puntoEscala n L 0
  let q (a : Ind n L) := masaPoisson n T (enumera (atomos n L) a)
  have hex : ∃ w, ∀ i, p i = Real.exp (lectura (inc n L) w i) := by
    obtain ⟨w,hw⟩ := hp.estacion
    exact ⟨w,fun i => by simpa [p] using hw i⟩
  obtain ⟨f,hf,hI,ef,hcard,hm⟩ := pesoHijo hex hv
  let R := retirados (inc n L) e
  have hn' : 0 < (n:ℝ) := by positivity
  have hz (i : Ind n L) (hi : i ∈ R) : q i = 0 := by
    have hnot : enumera (atomos n L) i ∉ atomos n T :=
      fun h => (mem_compl.mp ((conservadas i e).mpr h)) hi
    exact dif_neg hnot
  have hfq (i : Ind n T) : q (f i) = puntoEscala n T 0 i := by
    unfold q masaPoisson
    rw [ef,fp_pesoEnumera]
  have he (i : Ind n L) (hi : i ∈ Rᶜ) :
      q i = p i * Real.exp (salto (inc n L) e v i) ∧ |salto (inc n L) e v i| ≤ 4*ε := by
    constructor
    · change i ∈ (retirados (inc n L) e)ᶜ at hi
      rw [← hI] at hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact (hfq j).trans (hm j)
    · rw [enVivos hi]; unfold ReinasMascara.lectura
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _j ∈ inc n L i, ε := sum_le_sum fun j hj =>
          hv.2.2.2.2.2.2 j (sobrevive hi hj)
        _ ≤ _ := by
          rw [sum_const,nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast (hv.2.1 i)) h0
  have hmass : ∑ a, p a ≤ 6*(n:ℝ) :=
    (masaLineas hv.1 hv.2.2.2.2.1).trans (by exact_mod_cast hr)
  have hcut : ∑ a ∈ R, p a ≤ 4 := by
    have hq := (quita hv.1 hv.2.1 hv.2.2.1 hv.2.2.2.1
      (fun j _ => hv.2.2.2.2.1 j (mem_univ _))).1
    exact hq.trans_le (sub_le_self _ (by have := hv.1 e; positivity))
  have htot : ∑ a, |q a - p a| ≤ constanteTV B := by
    rw [← sum_add_sum_compl R]
    have hdead : ∑ i ∈ R, |q i - p i| ≤ 4 := by
      refine le_trans (le_of_eq (sum_congr rfl ?_)) hcut
      intro i hi
      rw [hz i hi,zero_sub,abs_neg,abs_of_nonneg (show 0 ≤ p i from hv.1 i)]
    have hsurv : ∑ i ∈ Rᶜ, |q i - p i| ≤ (Real.exp 2 * 4) * 6 * B := by
      calc
        _ ≤ ∑ i ∈ Rᶜ, p i * (Real.exp 2 * (4*ε)) := by
          refine sum_le_sum ?_
          intro i hi
          obtain ⟨h1,h2⟩ := he i hi
          have hpi : 0 ≤ p i := hv.1 i
          rw [h1,← mul_sub_one,abs_mul,abs_of_nonneg hpi]
          exact mul_le_mul_of_nonneg_left ((expLineal (h2.trans (by linarith only [hs] : 4*ε ≤ 2))).trans
            (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le)) hpi
        _ ≤ (6*(n:ℝ)) * (Real.exp 2 * (4*ε)) := by
          rw [←sum_mul]
          refine mul_le_mul_of_nonneg_right (le_trans ?_ hmass) (by positivity)
          exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun i _ _ => hv.1 i
        _ = Real.exp 2 * 4 * 6 * (ε * n) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left ((le_div_iff₀ hn').mp hB) (by positivity)
    exact add_le_add hdead hsurv
  refine ⟨htot,?_⟩
  have heq : casillasDos (inc n T) (puntoEscala n T 0) = casillasDos (inc n L) q := by
    unfold casillasDos
    conv_rhs => rw [←sum_add_sum_compl R]
    have hzero : ∑ i ∈ R, (if (inc n L i).card = 4 then q i ^ 2 else 0) = 0 :=
      sum_eq_zero fun i hi => by simp [hz i hi]
    rw [hzero,zero_add,show Rᶜ = univ.image f from hI.symm,sum_image hf.injOn]
    exact sum_congr rfl fun i _ => by rw [hcard,hfq]
  rw [heq]
  unfold casillasDos
  rw [←sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hb : 0 ≤ B := nonneg_of_mul_nonneg_left
     (show 0 ≤ B * (n:ℝ)⁻¹ from by rw [← div_eq_mul_inv]; exact h0.trans hB) (by positivity)
  have hfac : 0 ≤ (Real.exp 2 + 1)*ε := by positivity
  calc
    _ ≤ ∑ i, |q i - p i| * ((Real.exp 2 + 1)*ε) := by
      refine sum_le_sum fun i _ => ?_
      change |(if (inc n L i).card = 4 then q i ^ 2 else 0) -
        (if (inc n L i).card = 4 then p i ^ 2 else 0)| ≤ _
      by_cases ha : (inc n L i).card = 4
      · have hpi : 0 ≤ p i := hv.1 i
        have hpi' : p i ≤ ε := hc i ha
        have hqi : 0 ≤ q i ∧ q i ≤ ε * Real.exp 2 := by
          by_cases hi : i ∈ R
          · rw [hz i hi]; exact ⟨le_rfl,by positivity⟩
          obtain ⟨he1,he2⟩ := he i (mem_compl.mpr hi)
          rw [he1]
          exact ⟨by positivity,mul_le_mul hpi' (Real.exp_le_exp.mpr
            (by linarith [le_abs_self (salto (inc n L) e v i)])) (Real.exp_pos _).le h0⟩
        rw [if_pos ha,if_pos ha,show q i ^ 2 - p i ^ 2 = (q i-p i)*(q i+p i) by ring,abs_mul,abs_of_nonneg (add_nonneg hqi.1 hpi)]
        exact mul_le_mul_of_nonneg_left (by linarith only [hqi.2,hpi']) (abs_nonneg _)
      · rw [if_neg ha,if_neg ha,sub_self,abs_zero]
        positivity
    _ ≤ constanteTV B * ((Real.exp 2 + 1)*ε) := by
      rw [←sum_mul]; exact mul_le_mul_of_nonneg_right htot hfac
    _ ≤ constanteTV B * ((Real.exp 2 + 1)*(B/(n:ℝ))) := by
      have hx : 0 ≤ constanteTV B := by unfold constanteTV;positivity
      gcongr
    _ = _ := by ring

theorem conEtiquetas (n : ℕ) (L T : Finset ℕ) :
    (∑ S ∈ atomos n L, |masaPoisson n L S - masaPoisson n T S|) = totalVar n L T := by
  have him : univ.image (enumera (atomos n L)) = atomos n L := by
    ext S
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact enum_mem _ _
    · intro h
      obtain ⟨i,hi⟩ := enum_ex h
      exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  conv_lhs => arg 1; rw [←him]
  rw [sum_image (enum_iny _).injOn]
  refine sum_congr rfl fun i _ => ?_
  unfold masaPoisson
  rw [abs_sub_comm,fp_pesoEnumera]

/-- La constante B sale del control a priori de las máscaras físicas.
Se aplica también al hijo que cruza por primera vez la frontera. -/
theorem variacionFija {b : ℝ} (hb : 0 < b) (hb' : b < 1) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ 0 < ρ₀ ∧ ∀ ρ, 0 < ρ → ρ ≤ ρ₀ →
    ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ N : ℕ, ∀ n ≥ N, 0 < n →
    ∀ (π : OrdenFila n) (t : ℕ) (h : t < n), t < parada b n →
    ∀ z, ParcialLegal π t z → totalTC (Dfis m n) π t z < ρ →
      ∀ k ∈ columnas π t h z,
        let L := vivas π t z
        let T := vivas π (t+1) (coloca π t h z k)
        (∑ S ∈ atomos n L, |masaPoisson n L S - masaPoisson n T S|) ≤ C ∧
        |casillasDos (inc n T) (puntoEscala n T 0) - casillasDos (inc n L) (puntoEscala n L 0)| ≤
          C/(n:ℝ) := by
  obtain ⟨M,ι,γ,hM,hι,hγ,hγ',h⟩ := reconstruccionFisica
  obtain ⟨r,hr,h⟩ := h b hb hb'
  obtain ⟨N₀,hN₀⟩ := ReinasTrayecto.corte hb hb'
  obtain ⟨ε,N₁,⟨B,N₂,hB,hN₂⟩,hN₁⟩ := ReinasMascara.epsilonUniforme hM hb hι hγ hγ'
  let C := max (constanteTV B) ((Real.exp 2+1)*B*constanteTV B)
  refine ⟨C,r,le_trans (show 0 ≤ constanteTV B by unfold constanteTV;positivity)
    (le_max_left _ _),hr,fun ρ hp hp' => ?_⟩
  obtain ⟨a,h⟩ := h ρ hp hp'
  refine ⟨a,fun m hm => ?_⟩
  obtain ⟨N,hN⟩ := h m hm
  refine ⟨N+N₀+N₁+N₂,?_⟩
  intro n hn h0 π t ht htb z hz hd k hk L T
  obtain ⟨_,_,hbn⟩ := hN₀ n (by omega) h0
  have hR := hN n (by omega) h0 π t htb.le z hz (by linarith only [hd,hp])
  have hP := reconstruyeTC hR
  have hpre := padreReal ht.le hz (hbn t htb.le) hP
  obtain ⟨hnn,he,hc⟩ := hN₁ n (by omega) h0
  obtain ⟨p,w,hw,heq,_,hest⟩ := (hc (seis π t z) hpre).1
  have hpp : EsPunto n L 0 p := by
    refine ⟨fun i => (hw i).symm ▸ Real.exp_pos _,heq,fun i _ => by simp,⟨w,fun i => ?_⟩⟩
    simp [hw]; try rfl
  obtain ⟨j,e,_,_,hu⟩ := rama π ht z (existeAtomo ht hP)
  obtain ⟨he4,_,heT⟩ := hu k hk
  obtain ⟨_,v,_,hv⟩ := hest (e k) he4
  have hh := puntoUnico (puntoElegido ⟨p,hpp⟩) hpp
  have hi : EsPunto n L 0 (puntoEscala n L 0) := puntoElegido ⟨p,hpp⟩
  have hsmall : ∀ i, (inc n L i).card = 4 → puntoEscala n L 0 i ≤ ε n := by
    rw [hh]
    exact fun i h4 => (hest i h4).1
  have hv' : Equilibra (inc n L) (e k) v (puntoEscala n L 0) (ε n) := by rw [hh]; exact hv
  have hvb := variacionMasas h0 (seis π t z) hnn he
    (show ε n ≤ B/(n:ℝ) by simpa only [pow_one] using (le_abs_self _).trans (hN₂ n (by omega) h0)) hi hsmall hv'
  change T = L \ enumera (atomos n L) (e k) at heT
  rw [conEtiquetas,heT]
  exact ⟨hvb.1.trans (le_max_left _ _), hvb.2.trans
    (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))⟩

end
end ReinasTasas
