import ReinasNewton.FirmeEnergia

namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia Finset
noncomputable section
set_option maxHeartbeats 1800000
variable {n : ℕ} {w b u : Indice n → ℝ} {L U R : ℝ}

/-- El residuo con signo suma cero sobre cada línea. Para las oblicuas
se incluye el residuo de la vacante, con multiplicidad n. -/
structure SumasCero (g : Indice n → ℝ) : Prop where
  r : ∀ i, (∑ j, g (.inl (i,j))) = 0
  c : ∀ j, (∑ i, g (.inl (i,j))) = 0
  d : ∀ k, (∑ q ∈ sitio idD k, g (.inl q)) + (n:ℝ)*g (.inr (.inl k)) = 0
  a : ∀ k, (∑ q ∈ sitio idA k, g (.inl q)) + (n:ℝ)*g (.inr (.inr k)) = 0

theorem sumasFirme (h : GramFirme w b u) :
    SumasCero (fun i => w i * u i - b i) := by
  let g := fun i => w i * u i - b i
  have e (t : Tabla n) :
      (∑ i, ∑ j, g (.inl (i,j)) * z t i j) +
        ((∑ k, (n:ℝ)*g (.inr (.inl k)) * t.d k) +
        ∑ k, (n:ℝ)*g (.inr (.inr k)) * t.a k) = 0 := by
    have eq : (∑ i, masas n i * g i * levanta t i) = 0 := by
      simp only [g,mul_sub,sub_mul,← mul_assoc,sum_sub_distrib]
      exact sub_eq_zero.mpr (h.2 _ ((memEspacioNewton _).mpr ⟨t,rfl⟩))
    simpa only [Fintype.sum_sum_type,Fintype.sum_prod_type,masas,levanta,
      Sum.elim_inl,Sum.elim_inr,one_mul] using eq
  change SumasCero g
  constructor
  · intro i
    have h₁ := e ⟨fun a => if a = i then 1 else 0,0,0,0⟩
    simp only [z,Pi.zero_apply,add_zero,← sum_mul,mul_zero,sum_const_zero] at h₁
    simpa [mul_ite] using h₁
  · intro j
    simpa [z,mul_ite] using e ⟨0,fun a => if a = j then 1 else 0,0,0⟩
  · intro k
    simpa [z,mul_ite,sitio,sum_filter,Fintype.sum_prod_type] using
      e ⟨0,0,fun a => if a = k then 1 else 0,0⟩
  · intro k
    simpa [z,mul_ite,sitio,sum_filter,Fintype.sum_prod_type] using
      e ⟨0,0,0,fun a => if a = k then 1 else 0⟩

theorem rectaFirme {α : Type} (S : Finset α) (f : α → Indice n)
    (hn : 0 < n) (hl : 0 < L) (hu : 0 < U) (hr : 0 ≤ R)
    (hw : ∀ i, w i ∈ Set.Icc L U) (hb : ∀ i, |b i| ≤ R)
    {t : Tabla n} (hs : norma t ≤ 1000*(n:ℝ)*((R+R)/L))
    (v B D : ℝ) (hS : S.card ≤ n)
    (hc : (n:ℝ)*L ≤ (∑ i ∈ S, w (f i)) + B)
    (hd : |D| ≤ (n:ℝ)*R)
    (hm : (∑ i ∈ S, |levanta t (f i) - v|) ≤ norma t)
    (he : (∑ i ∈ S, (w (f i) * levanta t (f i) - b (f i))) + (B*v-D) = 0) :
    |v| ≤ tasa L U * (R+R) := by
  refine recta (ε:=R) (η:=R) S (fun i => w (f i)) (fun i => levanta t (f i) - v)
    B v _ hn hl hu (fun i => hw _) hc hm hs ?_
  have left : |∑ i ∈ S, b (f i)| ≤ (n:ℝ)*R := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum fun i _ => hb (f i)).trans ?_)
    rw [sum_const,nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hS) hr
  rw [sum_sub_distrib] at he
  simp only [add_sub_cancel]
  rw [show (∑ i ∈ S, w (f i) * levanta t (f i)) + B*v =
    (∑ i ∈ S, b (f i)) + D by linarith only [he],mul_add]
  exact (abs_add_le _ _).trans (add_le_add left hd)

theorem maxFirme (hn : 0 < n) (hl : 0 < L) (hu : 0 < U) (hr : 0 ≤ R)
    (hw : ∀ i, w i ∈ Set.Icc L U) (hb : ∀ i, |b i| ≤ R)
    {t : Tabla n} (h : GramFirme w b (levanta t)) (hc : (∑ i, t.r i) = 0) :
    Maximo t (tasa L U * (R+R)) := by
  have hs := sumaFirme hn hl hr hw hb h hc
  have he := sumasFirme h
  have eje (f : Fin n → Indice n) (v : ℝ)
      (hm : (∑ i, |levanta t (f i) - v|) ≤ norma t)
      (hz : (∑ i, (w (f i) * levanta t (f i) - b (f i))) = 0) :
      |v| ≤ tasa L U * (R+R) := by
    refine rectaFirme univ f hn hl hu hr hw hb hs v 0 0 (by simp) ?_ ?_ hm ?_
    · rw [add_zero]
      simpa using sum_le_sum (s:=univ) (fun i => fun _ => (hw (f i)).1)
    · rw [abs_zero]
      exact mul_nonneg (Nat.cast_nonneg _) hr
    · rw [hz,zero_mul,sub_zero,add_zero]
  have ob (F : Eti n) (hF : F = idD ∨ F = idA) (k : Fin (2*n)) (q : Indice n)
      (hm : (∑ i ∈ sitio F k, |z t i.1 i.2 - levanta t q|) ≤ norma t)
      (hz : (∑ i ∈ sitio F k, (w (.inl i) * levanta t (.inl i) - b (.inl i))) +
        (n:ℝ)*(w q * levanta t q - b q) = 0) :
      |levanta t q| ≤ tasa L U * (R+R) := by
    refine rectaFirme (sitio F k) Sum.inl hn hl hu hr hw hb hs (levanta t q)
      ((n:ℝ)*w q) ((n:ℝ)*b q) ((cardSitio F hF k).trans (Nat.sub_le _ _)) ?_ ?_ hm ?_
    · exact (mul_le_mul_of_nonneg_left (hw q).1 (Nat.cast_nonneg _)).trans
        (le_add_of_nonneg_left (sum_nonneg fun i _ => hl.le.trans (hw (.inl i)).1))
    · rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
      exact mul_le_mul_of_nonneg_left (hb q) (Nat.cast_nonneg _)
    · rwa [mul_sub,← mul_assoc] at hz
  exact ⟨fun i => eje (fun j => .inl (i,j)) (t.r i) (fueraFila t i) (he.r i),
    fun j => eje (fun i => .inl (i,j)) (t.c j) (fueraColumna t j) (he.c j),
    fun k => ob idD (.inl rfl) k (.inr (.inl k))
      (fueraOblicua t idD idA t.d t.a (.inl ⟨rfl,rfl,rfl,rfl⟩) k) (he.d k),
    fun k => ob idA (.inr rfl) k (.inr (.inr k))
      (fueraOblicua t idA idD t.a t.d (.inr ⟨rfl,rfl,rfl,rfl⟩) k) (he.a k)⟩

theorem firme : LeyFirme := by
  intro n L U R w b u hn hl hu hr hw hb h
  obtain ⟨t,rfl,hc⟩ := centraFirme hn h.1
  obtain ⟨r,c,d,a⟩ := maxFirme hn hl hu hr hw hb h hc
  have hp : 0 ≤ tasa L U * R := by unfold tasa; positivity
  rintro (⟨i,j⟩| (k|k))
  · change |z t i j| ≤ _
    have he := (abs_add_le (t.r i + t.c j + t.d (idD i j)) (t.a (idA i j))).trans
      (add_le_add ((abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (r i) (c j))) (d _))) (a _))
    unfold z
    linarith only [he]
  · change |t.d k| ≤ _
    linarith only [d k,hp]
  · change |t.a k| ≤ _
    linarith only [a k,hp]

/-- El resto de Taylor es el dato de la proyección. Se controlan ambos
extremos de la banda en y para usar la estimación uniforme. -/
theorem newtonFirme : LeyNewtonFirme := by
  intro L U hl hu
  let A := L / Real.exp 1
  let B := U * Real.exp 1
  have ha : 0 < A := div_pos hl (Real.exp_pos _)
  have hb : 0 < B := mul_pos hu (Real.exp_pos _)
  refine ⟨8*tasa A B*B,by unfold tasa; positivity,?_⟩
  intro n b x y s ε hn hx hx' hε he hy hs i
  let r := fun j => Real.exp (x j) - Real.exp (y j) - Real.exp (y j)*(x j-y j)
  have h (j) : A ≤ Real.exp (y j) ∧ r j ∈ Set.Icc (0:ℝ) (B*ε^2) :=
    restoNewtonExp (hx' j) hε he (hy j)
  have hw (j) : Real.exp (y j) ∈ Set.Icc A B := by
    refine ⟨(h j).1,?_⟩
    apply le_trans _ (mul_le_mul_of_nonneg_right (hx' j).2 (Real.exp_pos 1).le)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hy j)).2,he])
  have hr (j) : |r j| ≤ B*ε^2 := by
    rw [abs_of_nonneg (h j).2.1]
    exact (h j).2.2
  have eq : GramFirme (fun j => Real.exp (y j)) r (s-x) := by
    refine ⟨(espacioNewton n).sub_mem hs.1 hx.1,?_⟩
    intro t ht
    have e := (hs.2 t ht).trans (hx.2 t ht).symm
    apply sub_eq_zero.mp
    refine Eq.trans ?_ (sub_eq_zero.mpr e)
    rw [←sum_sub_distrib,←sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply,r]
    ring
  rw [mul_assoc (8 * tasa A B)]
  exact firme hn ha hb (by positivity) hw hr eq i

end
end ReinasNewton
