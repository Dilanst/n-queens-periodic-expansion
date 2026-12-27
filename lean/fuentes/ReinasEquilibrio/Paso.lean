import ReinasEquilibrio.PasoMeta
namespace ReinasEquilibrio
open ReinasEnergia ReinasGanancia ReinasTaylor Filter Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1200000
variable {n m : ℕ}

theorem pasoLogIntervalo {v : Fin m → ℝ} {b : ℝ} (hv : Saltos v b) (i : Fin m)
    (k : ℕ) (hk : i.val ≤ k) :
    ∀ h : k < m, |v ⟨k,h⟩ - v i| ≤ b * ((k:ℝ) - i.val) := by
  induction k, hk using Nat.le_induction with
  | base => intro h; simp
  | succ k hk ih =>
    intro h
    have h' : k < m := by omega
    have hb := hv ⟨k,h'⟩ ⟨k+1,h⟩ rfl
    refine (abs_sub_le _ (v ⟨k,h'⟩) _).trans ((add_le_add hb (ih h')).trans ?_)
    push_cast
    exact le_of_eq (by ring)

theorem pasoLog {v : Fin m → ℝ} {b : ℝ} (hv : Saltos v b) (i j : Fin m) :
    |v j - v i| ≤ b * |(j.val:ℝ) - i.val| := by
  rcases le_total i.val j.val with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr (show (i.val:ℝ) ≤ j.val by exact_mod_cast h))]
    exact pasoLogIntervalo hv i j.val h j.isLt
  · rw [abs_sub_comm,abs_sub_comm (j.val:ℝ),abs_of_nonneg
      (sub_nonneg.mpr (show (j.val:ℝ) ≤ i.val by exact_mod_cast h))]
    exact pasoLogIntervalo hv j i.val h i.isLt

theorem pasoExpUnLado {a b : ℝ} (hb : b ≤ 4000) :
    Real.exp b - Real.exp a ≤ Real.exp 4000 * |b-a| := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (a-b)) (Real.exp_pos b).le
  rw [← Real.exp_add,sub_add_cancel] at h
  calc
    _ ≤ Real.exp b * |b-a| := by
      have h₁ := mul_le_mul_of_nonneg_left (le_abs_self (b-a)) (Real.exp_pos b).le
      linarith only [h,h₁]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hb) (abs_nonneg _)

theorem pasoExp {a b : ℝ} (ha : a ≤ 4000) (hb : b ≤ 4000) :
    |Real.exp b - Real.exp a| ≤ Real.exp 4000 * |b-a| := by
  refine abs_le.mpr ⟨?_,pasoExpUnLado hb⟩
  have h := pasoExpUnLado (a:=b) ha
  rw [abs_sub_comm] at h
  linarith only [h]

def mallaPaso (n : ℕ) (X : Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, X j - X i = ((j.val:ℝ) - i.val) / n

theorem pasoMedio : mallaPaso n (@medio n) := by
  intro i j
  unfold medio
  ring

theorem pasoNd : mallaPaso n (nd n) := by
  intro i j
  unfold nd
  ring

theorem pasoNa : mallaPaso n (na n) := by
  intro i j
  unfold na
  ring

theorem pasoLee {X : Fin m → ℝ} (hn : 0 < n) (hx : mallaPaso n X)
    (v : Fin m → ℝ) (i : Fin m) :
    Function.extend X (fun k => Real.exp (v k)) (fun _ => 0) (X i) = Real.exp (v i) := by
  have hi : Function.Injective X := by
    intro j k he
    have h := hx j k
    rw [he,sub_self,eq_comm,div_eq_zero_iff] at h
    have eq := sub_eq_zero.mp (h.resolve_right (by positivity))
    exact Fin.ext (by exact_mod_cast eq.symm)
  exact hi.extend_apply _ _ _

theorem pasoCampo {X : Fin m → ℝ} {C : ℝ} (hn : 0 < n) (hc : 0 ≤ C)
    (hx : mallaPaso n X) {v : Fin m → ℝ} (hv : Saltos v (C/n))
    (hb : ∀ i, v i ≤ 4000) :
    CotaNodos (limiteNodos C) X
      (Function.extend X (fun k => Real.exp (v k)) (fun _ => 0)) := by
  constructor
  · intro i
    rw [pasoLee hn hx v]
    exact ⟨(Real.exp_pos _).le,(Real.exp_le_exp.mpr (hb i)).trans
       (le_mul_of_one_le_right (Real.exp_pos _).le (by linarith))⟩
  · intro i j
    rw [pasoLee hn hx v, pasoLee hn hx v, hx, abs_div,abs_of_pos (by positivity : 0 < (n:ℝ))]
    refine (pasoExp (hb i) (hb j)).trans ?_
    have he := (pasoLog hv i j).trans (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (show C ≤ 1+C by linarith)
        (by positivity : (0:ℝ) ≤ n)) (abs_nonneg _))
    exact (mul_le_mul_of_nonneg_left he (Real.exp_pos _).le).trans
      (le_of_eq (by unfold limiteNodos; ring))

theorem pasoPeso {x : Tabla n} (hn : 0 < n) (i j : Fin n) :
    peso (tablaPerfil x) i j = p x i j := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd : nd n (idD i j) = medio i - medio j := by
    simp only [nd,idD, Nat.cast_sub (show j.val ≤ n + i.val by omega), Nat.cast_add, medio]
    field_simp
    ring
  have ha : na n (idA i j) = medio i + medio j := by
    simp only [na,idA,Nat.cast_add,Nat.cast_one,medio]
    ring
  simp only [peso,tablaPerfil,← hd,← ha,pasoLee hn pasoMedio x.r,pasoLee hn pasoMedio x.c,
    pasoLee hn pasoNd x.d,pasoLee hn pasoNa x.a,p,z,Real.exp_add]
  ring

theorem pasoMargenes {x : Tabla n} (hn : 0 < n) (h : Exacta x) :
    Margenes n (tablaPerfil x) 0 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hd (k : Fin (2*n)) : (tablaPerfil x).resta ((k.val:ℝ)/n-1) = Real.exp (x.d k) :=
    pasoLee hn pasoNd x.d k
  have ha (k : Fin (2*n)) : (tablaPerfil x).suma ((k.val:ℝ)/n) = Real.exp (x.a k) :=
    pasoLee hn pasoNa x.a k
  have he (a b : ℝ) (h : a + (n:ℝ)*b = n) : |1/(n:ℝ)*a - (1-b)| ≤ 0 := by
    apply abs_nonpos_iff.mpr
    field_simp
    linarith
  simp only [ReinasEnergia.Margenes,pasoPeso (x:=x) hn,h.r,h.c,hd,ha]
  refine ⟨fun _ => ?_,fun _ => ?_,fun k => he _ _ (h.d k),fun k => he _ _ (h.a k)⟩
  all_goals simp [hn'.ne']

theorem nodosExactos : LeyNodosExactos := by
  intro n x C hn hc he hr ht hd ha
  obtain ⟨r,c,d,a⟩ := he.caja
  exact ⟨⟨pasoCampo hn hc pasoMedio hr (fun i => (r i).2),
    pasoCampo hn hc pasoMedio ht (fun j => (c j).2),
    pasoCampo hn hc pasoNd hd (fun k => (d k).2.trans (by norm_num)),
    pasoCampo hn hc pasoNa ha (fun k => (a k).2.trans (by norm_num))⟩, pasoMargenes hn he⟩

theorem paso : LeyPaso := by
  rintro hm hi ⟨C,hc,hs⟩
  have h : ∀ n, ∃ x : Tabla n, 128 ≤ n → Minimo x := by
    intro n
    by_cases hn : 128 ≤ n
    · obtain ⟨x,hx⟩ := hm n hn
      exact ⟨x, fun _ => hx⟩
    · exact ⟨⟨fun _ => 0,fun _ => 0,fun _ => 0,fun _ => 0⟩, fun h => (hn h).elim⟩
  choose X hX using h
  have ht : ∀ᶠ n in atTop, NodosPerfil n (limiteNodos C) (tablaPerfil (X n)) ∧
      Margenes n (tablaPerfil (X n)) 0 := by
    filter_upwards [eventually_ge_atTop 128] with n hn
    have he := hi hn (hX n hn)
    obtain ⟨hr,ht,hd,ha⟩ := hs hn he
    exact nodosExactos (by omega) hc he hr ht hd ha
  exact ⟨fun n => tablaPerfil (X n),limiteNodos C,ht.mono (fun _ hn => hn.1),
    fun _ hε => ht.mono (fun _ hn => monoMargenes hn.2 hε.le)⟩

end
end ReinasEquilibrio
