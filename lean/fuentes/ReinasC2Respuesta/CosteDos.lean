import ReinasC2Respuesta.Coste

/-! La segunda evaluación del campo ajusta las vacantes de manera
exacta. La pérdida que queda en las casillas empieza en orden cúbico
en las cargas de las líneas oblicuas. -/
namespace ReinasC2Respuesta.Coste
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja ReinasTasas ReinasC2Gamma ReinasC2Conjunto
open scoped Classical
noncomputable section
set_option maxHeartbeats 5200000
set_option maxRecDepth 3600

variable {n t s : ℕ} {π : OrdenFila n} {z : Posicion n}
  {R G : Fin (n-t) → Fin n} {M : Fin (n-t) → Fin (n-t) → ℝ}
  {u v : Fin (n-t) → ℝ} {C σ ζ χ δ α : ℝ} {L : Finset ℕ}
  {w : ℕ → ℝ}

theorem logCorto {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    0 ≤ -Real.log (1-x) ∧ -Real.log (1-x) ≤ 2*x := by
  have hp : 0 < 1-x := by linarith only [hh]
  refine ⟨neg_nonneg.mpr (Real.log_nonpos hp.le (by linarith only [hx])),?_⟩
  rw [← Real.log_inv]
  refine (Real.log_le_sub_one_of_pos (inv_pos.mpr hp)).trans ?_
  rw [sub_le_iff_le_add,← one_div,div_le_iff₀ hp]
  linarith only [mul_le_mul_of_nonneg_left hh hx]

theorem exceso {x : ℝ} (hx : 0 ≤ x) (a : ℝ) :
    Accion.termino (Real.exp a) (a-x) ≤ Real.exp a * x^2 := by
  have hp : 0 < x+1 := by positivity
  have he : Real.exp (-x) ≤ x^2+1-x := by
    rw [Real.exp_neg,← one_div]
    refine (one_div_le_one_div_of_le hp (Real.add_one_le_exp x)).trans ?_
    rw [div_le_iff₀ hp]
    linarith only [pow_nonneg hx 3]
  rw [Accion.termino,Real.log_exp,sub_eq_add_neg a x,Real.exp_add]
  linarith only [mul_le_mul_of_nonneg_left he (Real.exp_pos a).le]

def giro (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) (k : ℕ) :=
  w k + Real.log (1-carga n L w k)

theorem porCelda {S : Finset ℕ} (hS : S.card = 4)
    (hc : ∀ k, 0 ≤ carga n L w k ∧ carga n L w k ≤ 1/2) :
    Accion.termino (prueba n L w S) (∑ j ∈ S, giro n L w j) ≤
      16 * (peso w S * ∑ j ∈ S, (carga n L w j)^2) := by
  let T := ∑ j ∈ S, -Real.log (1-carga n L w j)
  have hT : 0 ≤ T := sum_nonneg fun j _ => (logCorto (hc j).1 (hc j).2).1
  have hb : T ≤ 2 * ∑ j ∈ S, carga n L w j := by
    rw [mul_sum]
    exact sum_le_sum fun j _ => (logCorto (hc j).1 (hc j).2).2
  have hs := Finset.sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (carga n L w)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,hS,Nat.cast_ofNat] at hs
  have hu : T^2 ≤ 16 * ∑ j ∈ S, (carga n L w j)^2 := by
    linarith only [pow_le_pow_left₀ hT hb 2,hs]
  have hg : (∑ j ∈ S, giro n L w j) = (∑ j ∈ S, w j) - T := by
    simp only [giro,T,sum_add_distrib,sum_neg_distrib,sub_neg_eq_add]
  rw [prueba,if_pos hS,peso,hg]
  refine (exceso hT _).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hu (Real.exp_pos (∑ j ∈ S, w j)).le]

theorem reparto (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) :
    (∑ S ∈ celdas n L, peso w S * ∑ k ∈ S, (carga n L w k)^2) =
      ∑ k ∈ diag n L, (carga n L w k)^3 := by
  have hl (S : Finset ℕ) :
      (∑ k ∈ S, (carga n L w k)^2) =
      ∑ k ∈ diag n L, if k ∈ S then (carga n L w k)^2 else 0 := by
    rw [← sum_filter]
    symm
    refine sum_subset (fun _ h => (mem_filter.mp h).2) fun k hk hn => ?_
    have ha : k ∉ diag n L := fun hu => hn (mem_filter.mpr ⟨hu,hk⟩)
    simp [carga,ha]
  simp_rw [hl,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← sum_filter,← sum_mul,show (∑ S ∈ (celdas n L).filter (fun S => k ∈ S), peso w S) =
    carga n L w k by rw [carga,if_pos hk]]
  ring

theorem cubico (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2) :
    let L := vivas π t z
    let w := Accion.campo R G u v
    0 ≤ distancia n L (prueba n L w) ∧
    distancia n L (prueba n L w) ≤ 16 * ∑ k ∈ diag n L, (carga n L w k)^3 := by
  let L := vivas π t z
  let w := Accion.campo R G u v
  have hq (k) : 0 ≤ carga n L w k ∧ carga n L w k ≤ 1/2 :=
    ⟨(cargaCorta h he hc hα k).1,(cargaCorta h he hc hα k).2.trans hs⟩
  refine ⟨sum_nonneg (fun i _ => Accion.noNeg (positiva h he hc hα hs _ (enum_mem _ i)) _),?_⟩
  have hu := pitagoras hp (viable h he) (giro n L w)
  rw [partir π t z] at hu
  have hz : (∑ k ∈ diag n L, Accion.termino (prueba n L w {k})
      (∑ j ∈ ({k} : Finset ℕ), giro n L w j)) = 0 := by
    refine sum_eq_zero fun k hk => ?_
    have hw : w k = 0 := Accion.oblicuo u v (mem_filter.mp hk).2
    have hh : 0 < 1 - carga n L w k := by linarith only [(hq k).2]
    simp only [prueba,card_singleton,show ¬ (1:ℕ) = 4 by decide,if_false,sum_singleton,
      giro,hw,zero_add,Accion.termino,Real.exp_log hh]
    ring
  rw [hz,add_zero] at hu
  have ha := (Accion.accionReal hp (giro n L w)).1
  refine ((le_add_of_nonneg_left ha).trans_eq hu).trans ?_
  rw [← reparto,mul_sum]
  exact sum_le_sum fun S hS => porCelda (mem_filter.mp hS).2 hq

theorem primera {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) :
    |hueco x - x^2/2| ≤ 3*x^3 := by
  have hl := Log.resto (z:=-x) (r:=x) (by rw [abs_neg,abs_of_nonneg hx]) hh 3
  have hp : 0 ≤ 1-x := by linarith only [hh]
  have h₁ := mul_le_mul_of_nonneg_left (abs_le.mp hl).1 hp
  have h₂ := mul_le_mul_of_nonneg_left (abs_le.mp hl).2 hp
  norm_num [Log.logPol,sum_range_succ,← sub_eq_add_neg] at h₁ h₂
  unfold hueco
  rw [abs_le]
  constructor <;> linarith only [h₁,h₂,pow_nonneg hx 3,pow_nonneg hx 4]

theorem cuadratica (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2) :
    let L := vivas π t z
    let w := Accion.campo R G u v
    |Accion.costo n L w - ∑ k ∈ diag n L, (carga n L w k)^2 / 2| ≤
      19 * ∑ k ∈ diag n L, (carga n L w k)^3 := by
  let L := vivas π t z
  let w := Accion.campo R G u v
  have ht := cubico h he hp hc hα hs
  have hb := balance h he hp
  have hu : |(∑ k ∈ diag n L, hueco (carga n L w k)) -
      ∑ k ∈ diag n L, (carga n L w k)^2/2| ≤ 3 * ∑ k ∈ diag n L, (carga n L w k)^3 := by
    rw [← sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ =>
      primera (cargaCorta h he hc hα k).1 ((cargaCorta h he hc hα k).2.trans hs))
  change |Accion.costo n L w - ∑ k ∈ diag n L, (carga n L w k)^2 / 2| ≤
    19 * ∑ k ∈ diag n L, (carga n L w k)^3
  rw [abs_le]
  constructor <;> linarith only [hb,ht.1,ht.2,(abs_le.mp hu).1,(abs_le.mp hu).2]

/-- Polinomio para el coste de las vacantes. El sumando lineal se
cancela con el de la expansión del logaritmo. -/
def localPol (d : ℕ) (x : ℝ) := (1-x) * Log.logPol d (-x) + x

def lectura (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) :=
  (∑ k ∈ diag n L, localPol (5*Nat.clog 2 n) (carga n L w k)) -
  distancia n L (prueba n L w)

theorem truncada (hn : 0 < n) (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2) :
    |Accion.costo n (vivas π t z) (Accion.campo R G u v) -
      lectura n (vivas π t z) (Accion.campo R G u v)| ≤ 12/(n:ℝ)^4 := by
  let L := vivas π t z
  let w := Accion.campo R G u v
  let d := 5*Nat.clog 2 n
  have hf {x : ℝ} (hx : 0 ≤ x) (hh : x ≤ 1/2) :
      |hueco x - localPol d x| ≤ 2/(n:ℝ)^5 := by
    have hu := Log.resto (z:=-x) (r:=1/2) (by rwa [abs_neg,abs_of_nonneg hx]) le_rfl d
    rw [← sub_eq_add_neg] at hu
    rw [hueco,localPol,add_sub_add_right_eq_sub,← mul_sub,abs_mul,
      abs_of_nonneg (show 0 ≤ 1-x by linarith only [hh])]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [hx] : 1-x ≤ 1)).trans
      (hu.trans (Log.tasa hn))
  have hb : Accion.costo n L w + distancia n L (prueba n L w) =
      ∑ k ∈ diag n L, hueco (carga n L w k) := balance h he hp
  rw [lectura,show ∀ a b c : ℝ, a-(b-c) = a+c-b by intros; ring,hb,← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hl : ((diag n L).card:ℝ) ≤ 6*(n:ℝ) := by
    have hd₀ : (diag n L).card ≤ 6*n := (card_le_card (filter_subset _ L)).trans (seis π t z)
    exact_mod_cast hd₀
  calc
    _ ≤ ∑ _k ∈ diag n L, 2/(n:ℝ)^5 :=
      sum_le_sum fun k _ => hf (cargaCorta h he hc hα k).1 ((cargaCorta h he hc hα k).2.trans hs)
    _ ≤ 6*(n:ℝ)*(2/(n:ℝ)^5) := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hl (by positivity)
    _ = _ := by field_simp; ring

def saldo (π : OrdenFila n) (t : ℕ) (z : Posicion n)
    (R G : Fin (n-t) → Fin n) (u v : Fin (n-t) → ℝ)
    {M : Fin (n-t) → Fin (n-t) → ℝ} (p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ) : ℝ :=
  Accion.correccion n (n-t) (vivas π t z) -
    lectura n (vivas π t z) (Accion.campo R G u v) -
    (ReinasFisica.Gamma.campo p.H p.W 0).re -
    Listas.peso (Precios.mascara π t z R G) M (Precios.original R G)
      (Carta.valor p) (5*Nat.clog 2 n)

theorem predictor (hn : 0 < n) (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2)
    (p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ)
    (m : ℕ) (b ρ : ℝ) :
    |P 2 m b ρ π t z - Log.valor u v (Precios.original R G) p (5*Nat.clog 2 n) -
        saldo π t z R G u v p| ≤ 12/(n:ℝ)^4 := by
  have hd : Symmetric (Precios.original R G) :=
    Precios.simetria (fun i => (R i).val) (fun j => (G j).val)
  have hw : ReinasC2Soportes.Conteo.corte (Precios.mascara π t z R G) (Precios.original R G)
      (Log.pol M (Precios.original R G) (Carta.valor p) (5*Nat.clog 2 n)) (5*Nat.clog 2 n) =
      Listas.peso (Precios.mascara π t z R G) M (Precios.original R G)
        (Carta.valor p) (5*Nat.clog 2 n) :=
    Listas.equivalencia (M:=M) (f:=Carta.valor p) (A:=Precios.mascara π t z R G) hd _
  rw [Accion.cancela h he hp p m _ b ρ,hw,saldo,
    sub_sub_sub_cancel_right,sub_sub_sub_cancel_right,sub_sub_sub_cancel_left,abs_sub_comm]
  exact truncada hn h he hp hc hα hs

theorem suficiente {B : ℝ} (hn : 0 < n) (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2)
    (p : Carta.Datos (Precios.mascara π t z R G) M ζ χ δ)
    (hb : |saldo π t z R G u v p| ≤ B/(n:ℝ)^3) :
    Entrada.prueba C σ ζ χ δ (B+12) π t z := by
  refine ⟨R,G,h,M,u,v,he,p,?_⟩
  have ht := truncada hn h he hp hc hα hs
  rw [add_div,add_comm (B/(n:ℝ)^3)]
  have h₁ : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
  have hr : (12:ℝ)/(n:ℝ)^4 ≤ 12/(n:ℝ)^3 := div_le_div_of_nonneg_left
    (by norm_num) (by positivity) (pow_le_pow_right₀ h₁ (by norm_num : 3 ≤ 4))
  unfold saldo at hb
  have h₁ := abs_le.mp (ht.trans hr)
  have h₂ := abs_le.mp hb
  rw [abs_le]
  constructor <;> linarith only [h₁.1,h₁.2,h₂.1,h₂.2]

theorem dos {S : Finset ℕ} (hS : S ∈ celdas n L) :
    ((diag n L).filter (fun k => k ∈ S)).card = 2 := by
  obtain ⟨ha,h₄⟩ := mem_filter.mp hS
  obtain ⟨hs,hu⟩ := memAtomo.mp ha
  rcases hu with ⟨i,j,rfl⟩|⟨k,_,_,rfl⟩
  · have hd : (diag n L).filter (fun k => k ∈ cuatro i j) =
        {2*n+(ReinasEnergia.idD i j).val,4*n+(ReinasEnergia.idA i j).val} := by
      ext k
      simp only [diag,mem_filter,mem_insert,mem_singleton]
      constructor
      · rintro ⟨⟨_,hge⟩,hk⟩
        simp only [cuatro,mem_insert,mem_singleton] at hk
        omega
      · intro hk
        have hc : k ∈ cuatro i j := by simp only [cuatro,mem_insert,mem_singleton]; omega
        exact ⟨⟨hs hc,by omega⟩,hc⟩
    rw [hd,card_pair (by omega)]
  · simp at h₄

def pares (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) :=
  ∑ k ∈ diag n L, ∑ S ∈ (celdas n L).filter (fun S => k ∈ S),
    ∑ T ∈ ((celdas n L).filter (fun S => k ∈ S)).erase S, peso w S * peso w T

theorem separa (n : ℕ) (L : Finset ℕ) (w : ℕ → ℝ) :
    (∑ k ∈ diag n L, (carga n L w k)^2/2) =
      (∑ S ∈ celdas n L, (peso w S)^2) + pares n L w / 2 := by
  have hm : (∑ k ∈ diag n L, ∑ S ∈ (celdas n L).filter (fun S => k ∈ S),
      (peso w S)^2) = 2 * ∑ S ∈ celdas n L, (peso w S)^2 := by
    simp_rw [sum_filter]
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun S hS => ?_
    rw [← sum_filter,sum_const,dos hS,nsmul_eq_mul,Nat.cast_ofNat]
  have ha (A : Finset (Finset ℕ)) :
      (∑ S ∈ A, peso w S)^2 = (∑ S ∈ A, (peso w S)^2) +
      ∑ S ∈ A, ∑ T ∈ A.erase S, peso w S * peso w T := by
    rw [sq,sum_mul,← sum_add_distrib]
    refine sum_congr rfl fun S hS => ?_
    rw [mul_sum,sum_erase_eq_sub hS]
    ring
  rw [← sum_div,show (∑ S ∈ celdas n L, (peso w S)^2) + pares n L w/2 =
    (2*(∑ S ∈ celdas n L, (peso w S)^2) + pares n L w)/2 by ring,← hm,pares,← sum_add_distrib]
  refine congrArg (· / (2:ℝ)) (sum_congr rfl fun k hk => ?_)
  rw [carga,if_pos hk,ha]

theorem contacto (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v) :
    (∑ S ∈ celdas n (vivas π t z), (peso (Accion.campo R G u v) S)^2) =
      ∑ i, ∑ j, (M i j)^2 := by
  let w := Accion.campo R G u v
  simp_rw [sq]
  rw [tablero h he (peso w)]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases hij : (i,j) ∈ Precios.mascara π t z R G
  · exact congrArg (M i j * ·) (Accion.casilla h he i j hij)
  have hl := he.2.2.2.1 i j
  rw [if_neg hij] at hl
  obtain ⟨hu,hv⟩ := mul_ne_zero_iff.mp he.2.2.2.2.ne'
  have hz := (mul_eq_zero.mp hl.symm).resolve_left
    (mul_ne_zero (prod_ne_zero_iff.mp hu i (mem_univ _))
      (prod_ne_zero_iff.mp hv j (mem_univ _)))
  rw [hz,zero_mul,zero_mul]

theorem parejas (h : numerados π t z R G)
    (he : ReinasNexos.Escala.Equilibrio (Precios.mascara π t z R G) C σ M u v)
    (hp : EsPunto n (vivas π t z) 0 (puntoEscala n (vivas π t z) 0))
    (hc : Corto π t z α) (hα : 0 ≤ α) (hs : α*C ≤ 1/2) :
    |Accion.costo n (vivas π t z) (Accion.campo R G u v) -
      ((∑ i, ∑ j, (M i j)^2) + pares n (vivas π t z) (Accion.campo R G u v) / 2)| ≤
      19 * ∑ k ∈ diag n (vivas π t z), (carga n (vivas π t z) (Accion.campo R G u v) k)^3 := by
  rw [← contacto h he,← separa]
  exact cuadratica h he hp hc hα hs

end
end ReinasC2Respuesta.Coste
