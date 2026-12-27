import ReinasNewton.Franja
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

theorem vistaResta (v w : Indice n → ℝ) (k : Fin (2*n)) :
    vista k (fun i => v i-w i) = vista k v - vista k w := by
  unfold vista
  have idem (i j : Fin n) :
      (if idD i j = k then v (.inl (i,j)) - w (.inl (i,j)) else 0) =
      (if idD i j = k then v (.inl (i,j)) else 0) -
      (if idD i j = k then w (.inl (i,j)) else 0) := by split <;> simp
  simp only [idem,sum_sub_distrib,sub_div]
  ring

theorem vistaMas (v w : Indice n → ℝ) (k : Fin (2*n)) :
    vista k (fun i => v i + w i) = vista k v + vista k w := by
  have eq := vistaResta (fun i => v i+w i) v k
  simp only [add_sub_cancel_left] at eq
  exact (sub_eq_iff_eq_add.mp eq.symm).trans (add_comm _ _)

theorem vistaLineal {F : Perfil} {Y : ℕ → Indice n → ℝ} (hn : 0 < n)
    (hY : Trayecto F n Y) (j : ℕ) (k : Fin (2*n)) :
    vista k (fun i => Real.exp (Y j i) * (Y (j+1) i - Y j i)) =
      1 - vista k (fun i => Real.exp (Y j i)) := by
  obtain ⟨⟨y,hy⟩,_,h⟩ := lineas hY j
  have hh := (h y hy).d k
  have hreal : (0:ℝ)<n := by exact_mod_cast hn
  rw [eq_sub_iff_add_eq,add_comm,← vistaMas]
  rw [vista,div_add' _ _ _ hreal.ne',div_eq_iff hreal.ne',one_mul]
  rw [← hy] at hh ⊢
  simpa only [fibraLineal,lineal,p,vacanteD,levanta,Sum.elim_inl,Sum.elim_inr,
    Pi.sub_apply,mul_add,mul_one,mul_comm (n:ℝ)] using hh

theorem fotoInicial {F : Perfil} (hf : Fisico F) (hn : Normal F)
    {Y : ℕ → Indice n → ℝ} (hp : 0 < n) (hy : Trayecto F n Y) :
    (∀ i j, Real.exp (Y 0 (.inl (i,j))) = peso F i j) ∧
    (∀ k, Real.exp (Y 0 (.inr (.inl k))) = F.resta (nd n k)) := by
  obtain ⟨_,_,_,_,_,_,h⟩ := muestreo hf hn
  obtain ⟨y,_,_,_,hr,hc,hd,ha,hw⟩ := h n hp
  rw [hy.1,logInicio hr hc hd ha]
  exact ⟨hw,hd⟩

theorem vistaInicial {F : Perfil} (hf : Fisico F) (hn : Normal F)
    {Y : Caminos} (hy : valida F Y) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, 0 < n → ∀ k : Fin (2*n),
      |vista k (fun i => Real.exp (Y n 0 i))-1| ≤ A/(n:ℝ)^2 := by
  obtain ⟨_,_,A,_,_,ha,h⟩ := muestreo hf hn
  refine ⟨A,ha,?_⟩
  intro n hp k
  obtain ⟨y,_,_,herr,hr,hc,hd,ha',_⟩ := h n hp
  have hreal : (0:ℝ)<n := by exact_mod_cast hp
  rw [(hy n hp).1,logInicio hr hc hd ha']
  change |ReinasEquilibrio.fibra y idD k/(n:ℝ) + Real.exp (y.d k)-1| ≤ _
  rw [show ReinasEquilibrio.fibra y idD k/(n:ℝ) + Real.exp (y.d k)-1 =
    (ReinasEquilibrio.fibra y idD k + (n:ℝ)*Real.exp (y.d k) - n)/n by field_simp; ring,
    abs_div,abs_of_pos hreal,div_le_iff₀ hreal,mul_comm (A/(n:ℝ)^2)]
  exact herr.d k

theorem vistaCota {a : ℝ} (ha : 0 ≤ a) (hp : 0 < n) (k : Fin (2*n))
    (v : Indice n → ℝ) (hv : ∀ i, v i ∈ Set.Icc 0 a) : vista k v ∈ Set.Icc 0 (2*a) := by
  have hreal : (0:ℝ)<n := by exact_mod_cast hp
  have fila (i : Fin n) : (∑ j, if idD i j = k then v (.inl (i,j)) else 0) ≤ a := by
    by_cases hex : ∃ j, idD i j = k
    · obtain ⟨j,hj⟩ := hex
      rw [sum_eq_single j]
      · rw [if_pos hj];exact (hv _).2
      · intro l _ hn
        rw [if_neg (by intro he; apply hn; rw [← hj] at he
                       have := congrArg Fin.val he; simp only [idD] at this; exact Fin.ext (by omega))]
      · simp
    simp only [not_exists] at hex
    simp [hex,ha]
  constructor
  · exact add_nonneg (div_nonneg (sum_nonneg (fun i _ => sum_nonneg (fun j _ => by
      split; exact (hv _).1; exact le_rfl))) hreal.le) (hv _).1
  have hs := sum_le_sum (s:=univ) (fun i _ => fila i)
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at hs
  rw [two_mul]
  exact add_le_add ((div_le_iff₀ hreal).mpr (by rw [mul_comm a]; exact hs)) (hv _).2

end
end ReinasNewton
