import ReinasExtraccion.Etiquetas
import ReinasTasas.Variacion

namespace ReinasExtraccion
open Finset Filter Topology ReinasConjunto ReinasFila ReinasFila.Fisico
open ReinasTrayecto ReinasEnergia ReinasOperador ReinasGanancia ReinasRecorte
open ReinasTasas ReinasPuente ReinasInserta ReinasEstabilidad ReinasMascara ReinasTramo
open scoped Classical
noncomputable section
set_option maxHeartbeats 3300000
variable {n : ℕ}

/-- Se deja el multiplicador w hasta sumar sobre los átomos. Pedir una
cota uniforme de w aquí sería más fuerte de lo que necesita la traza. -/
theorem energiaDeAtomo {q v f l : ℝ} (hq : 0 ≤ q) (hv : v = q*(f-l)) :
    |v| ≤ (1+f^2)*q - 2*(v*l) := by
  rw [hv]
  apply abs_le.mpr
  constructor
  · linarith only [mul_nonneg hq (add_nonneg (add_nonneg (sq_nonneg (f-l+1/2))
      (sq_nonneg l)) (show (0:ℝ) ≤ 3/4 by norm_num))]
  · linarith only [mul_nonneg hq (add_nonneg (add_nonneg (sq_nonneg (f-l-1/2))
      (sq_nonneg l)) (show (0:ℝ) ≤ 3/4 by norm_num))]

def campoJota (n : ℕ) : VectorR n := fun a =>
  if (inc n (raiz n) a).card = 4 then 3*((n:ℝ)*familiaRaiz n 0 a) else 0

theorem fuenteJota (a : Ind n (raiz n)) :
    fuenteUno n a = familiaRaiz n 0 a * campoJota n a ∧
    aporte1 n a = familiaRaiz n 0 a * campoJota n a := by
  unfold fuenteUno campoJota aporte1 factorM eUno
  by_cases h : (inc n (raiz n) a).card = 4 <;> simp [h] <;> ring

theorem cotaCampoJota : ∃ L : ℝ, 0 ≤ L ∧
    ∀ᶠ n : ℕ in atTop, ∀ a, |campoJota n a| ≤ L := by
  obtain ⟨a₀,M,u₀,_,_,N,h⟩ := cotasPoisson
  refine ⟨3*|M|,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,eventually_ge_atTop 128] with n hn hm
  have kn : 0 < n := by omega
  intro a
  unfold campoJota
  split
  · rename_i h4
    obtain ⟨i,j,e⟩ := (soporte n (raiz n) a).2.2.mp h4
    have ht : (n:ℝ) * familiaRaiz n 0 a = tablaRaiz n i j := by
      rw [tablaRaiz,masaPoisson,← e,fp_pesoEnumera,familiaRaiz,mul_zero]
    have hpos : 0 ≤ (n:ℝ) * familiaRaiz n 0 a :=
      mul_nonneg (by positivity) ((perfilOrigen hm).pos a).le
    rw [abs_of_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) hpos),ht]
    exact mul_le_mul_of_nonneg_left (((h n hn kn).2.1 i j).2.trans (le_abs_self M)) (by norm_num)
  · rw [abs_zero]; positivity

theorem sumaMasaJota (hn : 128 ≤ n) :
    ∑ a, familiaRaiz n 0 a ≤ 6*(n:ℝ) := by
  apply (masaLineas (fun i => ((perfilOrigen hn).pos i).le) (perfilOrigen hn).eq).trans
  exact_mod_cast (show (raiz n).card ≤ 6*n by rw [cuentaRaiz (by omega)];omega)

theorem cargaV (hn : 128 ≤ n) (hd : 0 < detFis n)
    {L : ℝ} (hL : ∀ a, |campoJota n a| ≤ L) :
    (∑ a, |vM n a|) ≤ (1+L^2)*(6*n) := by
  let q := familiaRaiz n 0
  obtain ⟨P,hP⟩ := proyectorRaiz (by omega : 0 < n) (perfilOrigen hn) hd rfl
  rw [← unicaProyeccion hn hd hP] at hP
  obtain ⟨ht,w,hw⟩ := hP (fuenteUno n)
  let l := ReinasMascara.lectura (inc n (raiz n)) w
  have hzero : ∑ a, vM n a * l a = 0 := parNulo (y:=vM n) ht w
  calc
    _ ≤ ∑ a, ((1+L^2)*q a - 2*(vM n a*l a)) := by
      refine Finset.sum_le_sum ?_
      intro a _
      have hq : 0 ≤ q a := ((perfilOrigen hn).pos a).le
      have hv : vM n a = q a * (campoJota n a - l a) := by
        have h := hw a
        rw [(fuenteJota a).1] at h
        change q a * campoJota n a - vM n a = q a * l a at h
        rw [mul_sub];linarith only [h]
      refine (energiaDeAtomo hq hv).trans ?_
      have h2 : campoJota n a ^ 2 ≤ L^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hL a) _
      exact sub_le_sub (mul_le_mul_of_nonneg_right (add_le_add le_rfl h2) hq) le_rfl
    _ ≤ _ := by
      rw [Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.mul_sum,hzero,mul_zero,sub_zero]
      exact mul_le_mul_of_nonneg_left (sumaMasaJota hn) (by positivity)

/-- Cobro L¹ de un cruce. Cada átomo se paga por los pares ordenados de
líneas de su soporte, aunque el vector tenga signo. -/
theorem sumaCruceJ (x : VectorR n) :
    (∑ i, ∑ j, |ReinasMascara.cruce (inc n (raiz n)) univ x j i|) ≤
      16 * ∑ a, |x a| := by
  let S := inc n (raiz n)
  let f := fun (i j : LineasD n) (a : Ind n (raiz n)) =>
    if j ∈ S a ∧ i ∈ S a then |x a| else 0
  calc
    _ ≤ ∑ i, ∑ j, ∑ a, f i j a := by
      refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
      unfold f S ReinasMascara.cruce
      rw [← sum_filter]
      exact Finset.abs_sum_le_sum_abs _ _
    _ = ∑ a, ∑ i, ∑ j, f i j a := by
      rw [show (∑ i, ∑ j, ∑ a, f i j a) = ∑ i, ∑ a, ∑ j, f i j a from
        sum_congr rfl fun _ _ => sum_comm, sum_comm]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      refine sum_le_sum (fun a _ => ?_)
      have hrow (i : LineasD n) : (∑ j, f i j a) =
          if i ∈ S a then ((S a).card : ℝ) * |x a| else 0 := by
        by_cases hi : i ∈ S a
        · simp only [f,hi,and_true,if_true,← sum_filter,filter_mem_eq_inter,univ_inter,
            sum_const,nsmul_eq_mul]
        · simp [f,hi]
      simp_rw [hrow]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,nsmul_eq_mul,←mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
      unfold S
      rcases (soporte n (raiz n) a).2.1 with h|h <;> norm_num [h]

theorem sumaGramJ (hn : 128 ≤ n) :
    (∑ i, ∑ j, |gramCero n j i|) ≤ 114*(n:ℝ) := by
  have h0 : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hcard : ((raiz n).card:ℝ) ≤ 6*n := by
    exact_mod_cast (show (raiz n).card ≤ 6*n by rw [cuentaRaiz (by omega)];omega)
  have hp (i : LineasD n) : |polar n (raiz n) i| ≤ 1 := by
    unfold polar
    split <;> norm_num
    split <;> norm_num
  calc
    _ ≤ ∑ i, ∑ j, (|ReinasMascara.cruce (inc n (raiz n)) univ (familiaRaiz n 0) j i| +
        1/(2*(n:ℝ))) := by
      refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
      rw [gramCero,Matrix.of_apply,corregida,polarRaiz]
      apply (abs_add_le _ _).trans
      apply add_le_add le_rfl
      rw [abs_div, abs_of_pos (show 0 < 2*(n:ℝ) by positivity),abs_mul]
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact (mul_le_mul (hp j) (hp i) (abs_nonneg _) (by norm_num)).trans_eq (one_mul _)
    _ ≤ 16 * (6*(n:ℝ)) + 18*n := by
      simp_rw [Finset.sum_add_distrib]
      apply add_le_add
      · apply (sumaCruceJ _).trans
        have he : (∑ a, |familiaRaiz n 0 a|) = ∑ a, familiaRaiz n 0 a :=
          sum_congr rfl fun a _ => abs_of_pos ((perfilOrigen hn).pos a)
        rw [he]
        exact mul_le_mul_of_nonneg_left (sumaMasaJota hn) (by norm_num)
      · simp only [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin,← mul_assoc]
        refine (mul_le_mul_of_nonneg_right
          (mul_le_mul hcard hcard (by positivity) (by positivity))
          (show 0 ≤ 1/(2*(n:ℝ)) by positivity)).trans_eq ?_
        field_simp;ring
    _ = _ := by ring

theorem precioDeKUno (hn : 128 ≤ n) (hd : 0 < detFis n)
    {L : ℝ} (hL : ∀ a, |campoJota n a| ≤ L) (hl : 0 ≤ L) :
    (∑ i, ∑ j, |kUno n j i|) ≤ (96*(1+L^2+L) + 114*L)*(n:ℝ) := by
  have ha (a : Ind n (raiz n)) : |aporte1 n a| ≤ L * familiaRaiz n 0 a := by
    rw [(fuenteJota a).2,abs_mul,abs_of_pos ((perfilOrigen hn).pos a),mul_comm L]
    exact mul_le_mul_of_nonneg_left (hL a) ((perfilOrigen hn).pos a).le
  have he (i : LineasD n) : |(datoLinea n (vM n) (wM n) i).base| ≤ L := by
    change |∑ a ∈ vecinosM n i, aporte1 n a| ≤ L
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun a _ => ha a)).trans_eq ?_)
    rw [← Finset.mul_sum]
    have hq : ∑ a ∈ vecinosM n i, familiaRaiz n 0 a = 1 := (perfilOrigen hn).eq i (mem_univ _)
    rw [hq,mul_one]
  calc
    _ ≤ ∑ i, ∑ j, (|cruceUno n (vM n) j i| + |gramCero n j i| * L) := by
      refine sum_le_sum (fun i _ => sum_le_sum (fun j _ => ?_))
      rw [kUno,Matrix.sub_apply,diagonalUno,Matrix.mul_diagonal]
      apply (abs_sub _ _).trans
      rw [abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (he i) (abs_nonneg _))
    _ ≤ 16 * ((1+L^2)*(6*n)+L*(6*n)) + 114*n*L := by
      simp_rw [Finset.sum_add_distrib]
      apply add_le_add
      · apply (sumaCruceJ (vM n + aporte1 n)).trans
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        refine (sum_le_sum (fun a _ => (abs_add_le (vM n a) (aporte1 n a)).trans
          (add_le_add le_rfl (ha a)))).trans ?_
        rw [Finset.sum_add_distrib,← Finset.mul_sum]
        exact add_le_add (cargaV hn hd hL) (mul_le_mul_of_nonneg_left (sumaMasaJota hn) hl)
      · simp_rw [← Finset.sum_mul]
        exact mul_le_mul_of_nonneg_right (sumaGramJ hn) hl
    _ = _ := by ring

theorem cargaFisicaDeKUno :
    ∃ K : ℝ, ∀ᶠ n : ℕ in atTop, (∑ i, ∑ j, |kUno n j i|) ≤ K*n := by
  obtain ⟨L,hl,hL⟩ := cotaCampoJota
  refine ⟨96*(1+L^2+L) + 114*L,?_⟩
  filter_upwards [eventually_ge_atTop 128,detFisPos,hL] with n hn hd h
  exact precioDeKUno hn hd h hl

end
end ReinasExtraccion
