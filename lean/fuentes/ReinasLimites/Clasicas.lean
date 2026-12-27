import ReinasLimites.SieteMeta
import ReinasLimites.TramosCubo
import ReinasLimites.Cerca
namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

open ReinasRedes

theorem axialUna (P : Perfil) :
    redUna (valores P) = fun n => 8 * Celdas (fun z u _ => pesoR P z u ^ 3) n := by
  funext n
  by_cases hn : n = 0
  · simp [hn,redUna,normalizada,Celdas,centroS]
  have hh : (n:ℝ) ≠ 0 := by exact_mod_cast hn
  simp only [redUna, normalizada, red, indicesUna, casillaUna, Fintype.sum_prod_type,
    prod_const, card_univ, Fintype.card_fin, Celdas, cuadradoS, centroS, sum_const, nsmul_eq_mul,
    ← mul_sum, ← sum_div]
  simp only [valores,peso,pesoR,mul_div_cancel_left₀ _ hh, ← mul_div_assoc, ←mul_sum,←sum_div]
  field_simp
  <;> ring
  <;> simp

theorem axialFila (P : Perfil) :
    redDoble 0 (valores P) = fun n => (-9/2:ℝ) *
      Celdas (fun z u v => pesoR P z u ^ 2 * pesoR P z v ^ 2) n := by
  funext n
  have hd : indicesDoble 0 n = univ := by ext; simp [indicesDoble,admisible]
  have e (z u v : Fin n) :
      (∏ k : Fin 4, valores P n (casillaDoble 0 n (z,u,v) k).1
        (casillaDoble 0 n (z,u,v) k).2) =
        peso P z u ^ 2 * peso P z v ^ 2 := by
    rw [Fin.prod_univ_four]
    change peso P z u * peso P z u * peso P z v * peso P z v = _
    ring
  rw [ReinasRedes.redDoble,normalizada,hd]
  simp only [Fintype.sum_prod_type,red,e,Celdas,cuadradoS,centroS,←sum_div,←mul_sum,
    peso,pesoR]
  ring

theorem axialCol (P : Perfil) :
    redDoble 1 (valores P) = fun n => (-9/2:ℝ) *
      Celdas (fun z u v => pesoR P z u ^ 2 * pesoR P v u ^ 2) n := by
  funext n
  have hd : indicesDoble 1 n = univ := by ext; simp [indicesDoble,admisible]
  have e (z u v : Fin n) :
      (∏ k : Fin 4, valores P n (casillaDoble 1 n (z,u,v) k).1
        (casillaDoble 1 n (z,u,v) k).2) =
        peso P z u ^ 2 * peso P v u ^ 2 := by
    rw [Fin.prod_univ_four]
    change peso P z u * peso P z u * peso P v u * peso P v u = _
    ring
  rw [ReinasRedes.redDoble,normalizada,hd]
  simp only [Fintype.sum_prod_type,red,e,Celdas,cuadradoS,centroS,←sum_div,←mul_sum,
    peso,pesoR]
  ring

theorem puntoMuestra (P : Perfil) {n h l : ℕ} (hl : 0 < l) (hm : l*h < n)
    (a x : Fin (n-l*h)) {i j : ℕ} (hi : i ≤ l) (hj : j ≤ l) :
    muestra (valores P) n (a.val+i*h) (x.val+j*h) =
      punto P ((i:ℝ)/l) ((j:ℝ)/l) (((l*h:ℕ):ℝ)/n) (medio a) (medio x) := by
  have ha : a.val+i*h < n := by have := Nat.mul_le_mul_right h hi; omega
  have hx : x.val+j*h < n := by have := Nat.mul_le_mul_right h hj; omega
  have hp : (0:ℝ) < n := by exact_mod_cast (by omega : 0<n)
  have hq : (0:ℝ) < l := by exact_mod_cast hl
  have hq' : (0:ℝ) < (n:ℝ) - l*h := sub_pos.mpr (by exact_mod_cast hm)
  have he (y : Fin (n-l*h)) (k : ℕ) (hh : y.val+k*h < n) :
      medio (⟨y.val+k*h,hh⟩ : Fin n) =
        (1-((l*h:ℕ):ℝ)/n)*medio y + ((k:ℝ)/l)*(((l*h:ℕ):ℝ)/n) := by
    simp only [medio,Nat.cast_sub hm.le,Nat.cast_mul,Nat.cast_add]
    field_simp
    <;> ring
  rw [muestra,dif_pos ⟨ha,hx⟩]
  change pesoR P (medio (⟨_,ha⟩:Fin n)) (medio (⟨_,hx⟩:Fin n)) = _
  rw [he a i ha,he x j hx]
  rfl

end
end ReinasLimites

namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

open ReinasRedes
variable {P : Perfil}

theorem celdasDe (ht : LeyTensor) {f : ℝ → ℝ → ℝ → ℝ} (h : regular f) :
    plano2 (Celdas f) := by
  obtain ⟨B,hb,hf⟩ := h
  exact (ht hb hf).1

theorem cubicaDe (ht : LeyTensor) (hp : Fisico P) : plano2 (redUna (valores P)) := by
  rw [axialUna]
  apply escalaPlano
  apply celdasDe ht
  have h := (axialRegular hp).1
  simpa only [pow_succ,pow_zero,one_mul] using regularMul (regularMul h h) h

theorem dobleDe (ht : LeyTensor) (hp : Fisico P) :
    plano2 (ReinasRedes.redDoble 0 (valores P)) ∧ plano2 (ReinasRedes.redDoble 1 (valores P)) := by
  rw [axialFila,axialCol]
  obtain ⟨a,b,c⟩ := axialRegular hp
  constructor
  · apply escalaPlano
    apply celdasDe ht
    simpa only [pow_two] using regularMul (regularMul a a) (regularMul b b)
  · apply escalaPlano
    apply celdasDe ht
    simpa only [pow_two] using regularMul (regularMul a a) (regularMul c c)

theorem bloqueDe (ht : LeyTensor) {l : ℕ} {f : ℝ → ℝ → ℝ → ℝ}
    {F : ℕ → ℕ → ℕ → ℕ → ℝ} (hl : l=1 ∨ l=2) (hf : regular f)
    (he : ∀ n h : ℕ, l*h < n → ∀ a x : Fin (n-l*h),
      F n h a.val x.val = f (((l*h:ℕ):ℝ)/n) (medio a) (medio x)) :
    plano2 (fun n => bloque l (F n) n) := by
  obtain ⟨B,hb,hu⟩ := hf
  rw [transporte he]
  exact (ht hb hu).2 l hl

theorem bloqueCuadrado (ht : LeyTensor) (hp : Fisico P) :
    plano2 (fun n => bloque 1 (factorCuadrado (valores P) n) n) := by
  have r00 := puntoRegular hp (a:=(0:ℝ)/1) (b:=(0:ℝ)/1)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have r01 := puntoRegular hp (a:=(0:ℝ)/1) (b:=(1:ℝ)/1)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have r10 := puntoRegular hp (a:=(1:ℝ)/1) (b:=(0:ℝ)/1)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have r11 := puntoRegular hp (a:=(1:ℝ)/1) (b:=(1:ℝ)/1)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  refine bloqueDe ht (F:=factorCuadrado (valores P)) (l:=1) (by decide)
    (regularMul (regularMul (regularMul r00 r01) r10) r11) ?_
  intro n h hm a x
  have h00 := puntoMuestra P (l:=1) (i:=0) (j:=0) (by decide) hm a x (by decide) (by decide)
  have h01 := puntoMuestra P (l:=1) (i:=0) (j:=1) (by decide) hm a x (by decide) (by decide)
  have h10 := puntoMuestra P (l:=1) (i:=1) (j:=0) (by decide) hm a x (by decide) (by decide)
  have h11 := puntoMuestra P (l:=1) (i:=1) (j:=1) (by decide) hm a x (by decide) (by decide)
  try simp only [zero_mul,one_mul,add_zero] at h00 h01 h10 h11
  unfold factorCuadrado
  simp only [h00,h01,h10,h11]
  norm_num

theorem bloqueRombo (ht : LeyTensor) (hp : Fisico P) :
    plano2 (fun n => bloque 2 (factorRombo (valores P) n) n) := by
  have r01 := puntoRegular hp (a:=(0:ℝ)/2) (b:=(1:ℝ)/2)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have r21 := puntoRegular hp (a:=(2:ℝ)/2) (b:=(1:ℝ)/2)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have r10 := puntoRegular hp (a:=(1:ℝ)/2) (b:=(0:ℝ)/2)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have r12 := puntoRegular hp (a:=(1:ℝ)/2) (b:=(2:ℝ)/2)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  refine bloqueDe ht (F:=factorRombo (valores P)) (l:=2) (by decide)
    (regularMul (regularMul (regularMul r01 r21) r10) r12) ?_
  intro n h hm a x
  have h01 := puntoMuestra P (l:=2) (i:=0) (j:=1) (by decide) hm a x (by decide) (by decide)
  have h21 := puntoMuestra P (l:=2) (i:=2) (j:=1) (by decide) hm a x (by decide) (by decide)
  have h10 := puntoMuestra P (l:=2) (i:=1) (j:=0) (by decide) hm a x (by decide) (by decide)
  have h12 := puntoMuestra P (l:=2) (i:=1) (j:=2) (by decide) hm a x (by decide) (by decide)
  try simp only [zero_mul,one_mul,add_zero] at h01 h21 h10 h12
  unfold factorRombo
  simp only [h01,h21,h10,h12]
  norm_num

theorem bloqueSuma (ht : LeyTensor) (hp : Fisico P) :
    plano2 (fun n => bloque 1 (factorSuma (valores P) n) n) := by
  have r01 := puntoRegular hp (a:=(0:ℝ)/1) (b:=(1:ℝ)/1)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have r10 := puntoRegular hp (a:=(1:ℝ)/1) (b:=(0:ℝ)/1)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  refine bloqueDe ht (F:=factorSuma (valores P)) (l:=1) (by decide)
    (regularMul (regularMul r01 r01) (regularMul r10 r10)) ?_
  intro n h hm a x
  have h01 := puntoMuestra P (l:=1) (i:=0) (j:=1) (by decide) hm a x (by decide) (by decide)
  have h10 := puntoMuestra P (l:=1) (i:=1) (j:=0) (by decide) hm a x (by decide) (by decide)
  try simp only [zero_mul,one_mul,add_zero] at h01 h10
  unfold factorSuma
  simp only [pow_two,h01,h10]
  norm_num

theorem bloqueDiferencia (ht : LeyTensor) (hp : Fisico P) :
    plano2 (fun n => bloque 1 (factorDiferencia (valores P) n) n) := by
  have r00 := puntoRegular hp (a:=(0:ℝ)/1) (b:=(0:ℝ)/1)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  have r11 := puntoRegular hp (a:=(1:ℝ)/1) (b:=(1:ℝ)/1)
    (by norm_num [Set.mem_Icc]) (by norm_num [Set.mem_Icc])
  refine bloqueDe ht (F:=factorDiferencia (valores P)) (l:=1) (by decide)
    (regularMul (regularMul r00 r00) (regularMul r11 r11)) ?_
  intro n h hm a x
  have h00 := puntoMuestra P (l:=1) (i:=0) (j:=0) (by decide) hm a x (by decide) (by decide)
  have h11 := puntoMuestra P (l:=1) (i:=1) (j:=1) (by decide) hm a x (by decide) (by decide)
  try simp only [zero_mul,one_mul,add_zero] at h00 h11
  unfold factorDiferencia
  simp only [pow_two,h00,h11]
  norm_num

theorem continuoDe (ht : LeyTensor)
    (hu : LeyIndicesCuadrado) (hv : LeyIndicesRombo)
    (hd : LeyIndicesDiferencia) (hs : LeyIndicesSuma) : LeyContinuo := by
  intro P hp
  refine ⟨cubicaDe ht hp,?_,?_,?_⟩
  · intro i
    obtain ⟨i,hi⟩ := i
    have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 := by omega
    rcases e with h|h|h|h <;> subst i
    · exact (dobleDe ht hp).1
    · exact (dobleDe ht hp).2
    · change plano2 (ReinasRedes.redDoble 2 (valores P))
      rw [funext (hd (valores P))]
      exact escalaPlano _ (bloqueDiferencia ht hp)
    · change plano2 (ReinasRedes.redDoble 3 (valores P))
      rw [funext (hs (valores P))]
      exact escalaPlano _ (bloqueSuma ht hp)
  · rw [funext (hu (valores P))]
    exact escalaPlano _ (bloqueCuadrado ht hp)
  · rw [funext (hv (valores P))]
    exact escalaPlano _ (bloqueRombo ht hp)

end
end ReinasLimites

namespace ReinasLimites
open ReinasMomentos ReinasNewton ReinasOperador ReinasEstabilidad ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

open ReinasRedes

theorem actualiza {P : Perfil} {X : ∀ n, Tabla n} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ n ≥ 128, Exacta (X n) ∧ ∀ i j, |p (X n) i j - peso P i j| ≤ C/(n:ℝ)^2)
    {ι : ℕ → Type} {β : Type} (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
    (S : ∀ n, Finset (ι n)) (d : ℕ) (w : ℝ) (ht : ∀ n, ((S n).card:ℝ) ≤ 1*(n:ℝ)^d)
    (hg : plano2 (normalizada S d (red s (fun _ _ => w) (leeCasillas e (valores P))))) :
    plano2 (normalizada S d (red s (fun _ _ => w) (leeCasillas e (fun n => p (X n))))) := by
  have hr : RedAcotada S s (fun _ _ => w) (leeCasillas e (fun n => p (X n)))
      (leeCasillas e (valores P)) d 1 128 1 |w| (max 1 (alto+C)) C := by
    refine ⟨by norm_num,abs_nonneg _,le_max_left _ _,hC,fun n _ _ => ht n,?_⟩
    intro n hn hp a _
    refine ⟨le_rfl,?_⟩
    intro b _
    let u := (e n a b).1
    let v := (e n a b).2
    obtain ⟨hx,he⟩ := h n hn
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n from hp)
    have hf : |p (X n) u v| ≤ alto := by
      rw [abs_of_pos (show 0 < p (X n) u v from Real.exp_pos _)]
      exact ((bandaExacta hx).celda u v).2
    have h₀ := (he u v).trans (div_le_self hC (one_le_pow₀ h1))
    have ho : |peso P u v| ≤ alto+C := by
      rw [abs_sub_comm] at h₀
      rw [← sub_add_cancel (peso P u v) (p (X n) u v),add_comm]
      exact (abs_add_le _ _).trans (add_le_add hf h₀)
    exact ⟨hf.trans ((le_add_of_nonneg_right hC).trans (le_max_right _ _)),
      ho.trans (le_max_right _ _), he u v⟩
  exact transportaPlano (redEquivalente P hr).1 hg

theorem puenteDe (hc : LeyContinuo) : LeyPuente := by
  intro P X C hf hC h
  obtain ⟨a,b,c,d⟩ := hc hf
  exact ⟨actualiza hC h univ casillaUna indicesUna 2 8 (fun n => (cotas n).1) a,
    fun i => actualiza hC h univ (casillaDoble i) (indicesDoble i) 3 (-9/2)
      (fun n => (cotas n).2.1 i) (b i),
    actualiza hC h univ casillaCuadrado indicesCuadrado 3 (1/2) (fun n => (cotas n).2.2.1) c,
    actualiza hC h univ casillaRombo indicesRombo 3 (1/2) (fun n => (cotas n).2.2.2) d⟩

theorem limitesDe (hu : LeyPuente) : LeyLimites := by
  obtain ⟨P,X,Y,C,hp,hn,hc,he,hx,_⟩ := ReinasEstabilidad.entrega
  refine ⟨P,X,C,hp,hn,hc,he,fun n h => ?_, hu hp hc (fun n h => ?_)⟩
  · obtain ⟨a,b,_,_,e⟩ := hx n h
    exact ⟨a,b,e⟩
  · obtain ⟨a,_,_,_,e⟩ := hx n h
    exact ⟨a,e⟩

theorem cortePlano {f : ℕ → ℝ} (h : plano2 f) :
    ∃ t, Plano f t ∧ Corte f (coefS t 0) 1 := by
  obtain ⟨t,he,hp⟩ := h
  refine ⟨t,hp,fun i _ => ⟨1,by decide,?_⟩,?_⟩
  · simp [Periodo,coefS]
  · simpa [sumaMalla,Finset.sum_range_succ,coefS] using he

theorem ramaPlana (P : Perfil) {f : ℕ → ℝ} (h : plano2 f) :
    ReinasOperador.Rama P 1 f := by
  obtain ⟨t,_,hc⟩ := cortePlano h
  exact ramaConstante hc (c:=t) (fun _ => rfl)

end
end ReinasLimites
