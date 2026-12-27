import ReinasFormulas.Comun
import ReinasCoste.Malla

/-! # Redes de casillas en las que cada casilla lee su propia tabla

`ReinasCoste.mallaCasillas` lee la misma tabla en todas las casillas de una red. Aquí la casilla α lee la tabla
P α, que muestrea su propio perfil p α. La parte dura (`fc_nucleo`, `mc_triadico`, `mc_plano_triadico`,
`mc_base_existe`) vale para cualquier función lipschitziana y se usa tal cual. De la red sólo cuentan aquí las
casillas, las igualdades y el exponente: sus lecturas y su peso no intervienen. -/
namespace ReinasTercero
open Finset Filter Topology ReinasCoste
open ReinasExistencia (Plano)
noncomputable section
open scoped Classical

/-! ## 1. El producto de los perfiles -/

/-- El centro de la fila o de la columna i, dividido por n. -/
abbrev pb_cen (n : ℕ) (i : Fin n) : ℝ := (((i:ℕ):ℝ)+1/2)/n

/-- El producto de los perfiles, uno por casilla, con las coordenadas truncadas a [0, 1]. -/
def pb_G {c a : ℕ} (p : Fin c → ℝ → ℝ → ℝ) (x : (Fin c × Fin 2) ⊕ Fin a → ℝ) : ℝ :=
  ∏ α, p α (mc_cl (x (.inl (α,0)))) (mc_cl (x (.inl (α,1))))

theorem pb_G_cota {c a : ℕ} {p : Fin c → ℝ → ℝ → ℝ} {B : ℝ}
    (hp : ∀ α x y, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → |p α x y| ≤ B)
    (x : (Fin c × Fin 2) ⊕ Fin a → ℝ) : |pb_G p x| ≤ B^c := by
  have := fc_abs_prod_le (univ : Finset (Fin c))
    (fun α => p α (mc_cl (x (.inl (α,0)))) (mc_cl (x (.inl (α,1))))) B
    fun α _ => hp α _ _ (mc_cl_mem _) (mc_cl_mem _)
  rwa [card_univ,Fintype.card_fin] at this

theorem pb_G_lip {c a : ℕ} {p : Fin c → ℝ → ℝ → ℝ} {B L : ℝ} (hB : 1 ≤ B) (hL0 : 0 ≤ L)
    (hp : ∀ α x y, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → |p α x y| ≤ B) (hL : ∀ α, cm_Lip2 (p α) L)
    (x x' : (Fin c × Fin 2) ⊕ Fin a → ℝ) : |pb_G p x - pb_G p x'| ≤ B^c*L * ∑ κ, |x κ - x' κ| := by
  have h := fc_prod_dif (univ : Finset (Fin c))
    (fun α => p α (mc_cl (x (.inl (α,0)))) (mc_cl (x (.inl (α,1)))))
    (fun α => p α (mc_cl (x' (.inl (α,0)))) (mc_cl (x' (.inl (α,1))))) B hB
    (fun α _ => hp α _ _ (mc_cl_mem _) (mc_cl_mem _)) (fun α _ => hp α _ _ (mc_cl_mem _) (mc_cl_mem _))
  rw [card_univ,Fintype.card_fin] at h
  refine h.trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (zero_le_one.trans hB) _)
  calc ∑ α : Fin c, |p α (mc_cl (x (.inl (α,0)))) (mc_cl (x (.inl (α,1)))) -
        p α (mc_cl (x' (.inl (α,0)))) (mc_cl (x' (.inl (α,1))))|
      ≤ ∑ α : Fin c, L * (|x (.inl (α,0)) - x' (.inl (α,0))| + |x (.inl (α,1)) - x' (.inl (α,1))|) := by
        refine sum_le_sum fun α _ => ?_
        refine (hL α _ _ _ _ (mc_cl_mem _) (mc_cl_mem _) (mc_cl_mem _) (mc_cl_mem _)).trans ?_
        exact mul_le_mul_of_nonneg_left (add_le_add (mc_cl_lip _ _) (mc_cl_lip _ _)) hL0
    _ = L * ∑ v : Fin c × Fin 2, |x (.inl v) - x' (.inl v)| := by
        rw [← mul_sum,Fintype.sum_prod_type]
        simp only [Fin.sum_univ_two]
    _ ≤ L * ∑ κ, |x κ - x' κ| := by
        refine mul_le_mul_of_nonneg_left ?_ hL0
        rw [Fintype.sum_sum_type]
        exact le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

/-! ## 2. Cotas comunes a todos los perfiles -/

/-- Constantes de Lipschitz y de tamaño comunes a una familia finita de perfiles. -/
theorem pb_comunes {c : ℕ} {p : Fin c → ℝ → ℝ → ℝ} (h : ∀ α, ∃ L, cm_Lip2 (p α) L) :
    ∃ L B : ℝ, 0 ≤ L ∧ 1 ≤ B ∧ (∀ α, cm_Lip2 (p α) L) ∧
      ∀ α x y, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → |p α x y| + 1 ≤ B := by
  choose L hL using h
  have h0 : 0 ≤ ∑ β, |L β| := sum_nonneg fun _ _ => abs_nonneg _
  have hl (α : Fin c) : cm_Lip2 (p α) (∑ β, |L β|) := (hL α).sube ((le_abs_self _).trans
    (single_le_sum (f := fun β => |L β|) (fun β _ => abs_nonneg _) (mem_univ α)))
  refine ⟨∑ β, |L β|,∑ β, (|p β 0 0| + 2 * ∑ γ, |L γ|) + 1,h0,?_,hl,fun α x y hx hy => ?_⟩
  · linarith [sum_nonneg fun (β : Fin c) (_ : β ∈ univ) => (by positivity : 0 ≤ |p β 0 0| + 2 * ∑ γ, |L γ|)]
  · have k := single_le_sum (f := fun β => |p β 0 0| + 2 * ∑ γ, |L γ|) (fun β _ => by positivity) (mem_univ α)
    dsimp only at k
    linarith [(hl α).cota h0 x y hx hy]

/-! ## 3. La malla -/

/-- Cada red de casillas bien formada, con una tabla muestreada en cada casilla, tiene límite con error
o(1/n). -/
theorem pb_malla (ρ : RedCasillas) (hρ : ρ.Bien) (hc : 0 < ρ.c) (p : Fin ρ.c → ℝ → ℝ → ℝ)
    (P : Fin ρ.c → ∀ n, Fin n → Fin n → ℝ) (hP : ∀ α, MuestreaPerfil (p α) (P α)) :
    ∃ t, Plano (fun n => (∑ z ∈ ρ.indices n, ∏ α, P α n (z.1 α).1 (z.1 α).2)/(n:ℝ)^ρ.d) t := by
  let κ0 : (Fin ρ.c × Fin 2) ⊕ Fin ρ.a := .inl (⟨0,hc⟩,0)
  haveI : Nonempty ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a) := ⟨κ0⟩
  obtain ⟨q,b,hmem,hspan,huniq⟩ := mc_base_existe ρ hρ κ0
  set B := mc_base b with hBdef
  have hBsum : ∀ η : Fin (q+1) → ℤ, (fun κ => fc_B B η κ) = ∑ i, η i • B i := by
    intro η
    funext κ
    simp [fc_B,Finset.sum_apply,smul_eq_mul]
  have hind : LinearIndependent ℤ B := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h0 : (fun κ => fc_B B g κ) = (fun κ => fc_B B 0 κ) := by
      rw [hBsum,hBsum,hg]
      simp
    rw [huniq g 0 h0]
    rfl
  obtain ⟨M,hM1,hM⟩ := fc_caja_cota B (fc_indep_real B hind)
  have hBmem : ∀ i, B i ∈ fc_Gam ρ := by
    intro i
    have := hmem (Pi.single i 1)
    rw [hBsum] at this
    simpa [Pi.single_apply] using this
  have hd : ρ.d = q+1 := le_antisymm (mc_d_le ρ hρ B hspan) (fc_dim ρ hρ B hind hBmem)
  obtain ⟨L,Bp,hL0,hBp1,hL,hpB⟩ := pb_comunes fun α => (hP α).1
  have hBp0 : 0 ≤ Bp := zero_le_one.trans hBp1
  have hpB' : ∀ α x y, x ∈ Set.Icc (0:ℝ) 1 → y ∈ Set.Icc (0:ℝ) 1 → |p α x y| ≤ Bp :=
    fun α x y hx hy => by linarith [hpB α x y hx hy]
  set G : ((Fin ρ.c × Fin 2) ⊕ Fin ρ.a → ℝ) → ℝ := pb_G p with hGdef
  have hGA : ∀ x, |G x| ≤ Bp^ρ.c := pb_G_cota hpB'
  have hGL : ∀ x x', |G x - G x'| ≤ Bp^ρ.c*L * ∑ κ, |x κ - x' κ| := pb_G_lip hBp1 hL0 hpB' hL
  have hLG0 : 0 ≤ Bp^ρ.c*L := mul_nonneg (pow_nonneg hBp0 _) hL0
  have hrow : ∀ κ, ∃ i, B i κ ≠ 0 := fun κ => ⟨0,by simp [hBdef,mc_base]⟩
  obtain ⟨w,hw⟩ := fc_nucleo B G (Bp^ρ.c) (Bp^ρ.c*L) (pow_nonneg hBp0 _) hLG0 (fun x _ => hGA x)
    (fun x x' _ _ => hGL x x') M hM1 hM hrow
  have hpl : Plano (fun m : ℕ => fc_W B G M m/(m:ℝ)^(q+1)) w :=
    mc_plano_triadico _ w hw (mc_triadico b G (Bp^ρ.c) (Bp^ρ.c*L) hGA hLG0 hGL M hM1 hM)
  have hcen : ∀ (n : ℕ) (i : Fin n), pb_cen n i ∈ Set.Icc (0:ℝ) 1 := fun n i => cm_casillaEn (Fin.pos i) i
  -- la suma de la red con los perfiles en los centros
  have hW : ∀ n : ℕ, fc_W B G M n = ∑ z ∈ ρ.indices n, ∏ α,
      p α (pb_cen n (z.1 α).1) (pb_cen n (z.1 α).2) := by
    intro n
    have := fc_suma_indices ρ B M hM hmem (fun z hz => hspan z hz) (fun y y' h => huniq y y' h)
      (fun x => G fun κ => ((x κ:ℝ)+1/2)/n) n
    rw [fc_W]
    refine this.symm.trans (sum_congr rfl fun z _ => ?_)
    simp only [hGdef,pb_G,fc_coord,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.head_cons]
    refine prod_congr rfl fun α _ => ?_
    push_cast
    rw [mc_cl_id _ (hcen n _),mc_cl_id _ (hcen n _)]
  -- el error de muestreo
  have herr : Plano (fun n => (∑ z ∈ ρ.indices n, ∏ α, P α n (z.1 α).1 (z.1 α).2)/(n:ℝ)^ρ.d -
      fc_W B G M n/(n:ℝ)^(q+1)) 0 := by
    intro ε hε
    set C : ℝ := Bp^ρ.c*ρ.c + 1 with hC
    have hC0 : 0 < C := by positivity
    set δ : ℝ := min 1 (ε/C) with hδ
    have hδ0 : 0 < δ := lt_min one_pos (by positivity)
    choose N hN using fun α => (hP α).2 δ hδ0
    refine ⟨∑ α, N α,fun n hn hn0 => ?_⟩
    have hnr : (0:ℝ) < n := by exact_mod_cast hn0
    have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn0
    have hnd : (0:ℝ) < (n:ℝ)^ρ.d := by positivity
    have hdif : ∀ α, ∀ i j : Fin n, |P α n i j - p α (pb_cen n i) (pb_cen n j)| ≤ δ/n := by
      intro α i j
      rw [le_div_iff₀ hnr,mul_comm]
      exact hN α n ((single_le_sum (fun β _ => Nat.zero_le (N β)) (mem_univ α)).trans hn) i j
    have hδn : δ/n ≤ 1 := by
      rw [div_le_one hnr]
      exact (min_le_left _ _).trans hn1
    have hterm : ∀ z ∈ ρ.indices n, |∏ α, P α n (z.1 α).1 (z.1 α).2 -
        ∏ α, p α (pb_cen n (z.1 α).1) (pb_cen n (z.1 α).2)| ≤ Bp^ρ.c * (ρ.c * (δ/n)) := by
      intro z _
      have h1 := fc_prod_dif (univ : Finset (Fin ρ.c)) (fun α => P α n (z.1 α).1 (z.1 α).2)
        (fun α => p α (pb_cen n (z.1 α).1) (pb_cen n (z.1 α).2)) Bp hBp1
        (fun α _ => by
          have e1 := hdif α (z.1 α).1 (z.1 α).2
          have e2 := hpB α _ _ (hcen n (z.1 α).1) (hcen n (z.1 α).2)
          have e3 := abs_sub_abs_le_abs_sub (P α n (z.1 α).1 (z.1 α).2)
            (p α (pb_cen n (z.1 α).1) (pb_cen n (z.1 α).2))
          dsimp only
          linarith)
        (fun α _ => hpB' α _ _ (hcen n (z.1 α).1) (hcen n (z.1 α).2))
      rw [card_univ,Fintype.card_fin] at h1
      refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hBp0 _))
      calc ∑ α, |P α n (z.1 α).1 (z.1 α).2 - p α (pb_cen n (z.1 α).1) (pb_cen n (z.1 α).2)|
          ≤ ∑ _α : Fin ρ.c, δ/n := sum_le_sum fun α _ => hdif α _ _
        _ = ρ.c * (δ/n) := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have hsum : |∑ z ∈ ρ.indices n, (∏ α, P α n (z.1 α).1 (z.1 α).2 -
        ∏ α, p α (pb_cen n (z.1 α).1) (pb_cen n (z.1 α).2))| ≤
          (n:ℝ)^ρ.d * (Bp^ρ.c * (ρ.c * (δ/n))) := by
      refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum hterm).trans ?_)
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (tamCasillas ρ hρ n) (by positivity)
    have e : (∑ z ∈ ρ.indices n, ∏ α, P α n (z.1 α).1 (z.1 α).2)/(n:ℝ)^ρ.d - fc_W B G M n/(n:ℝ)^(q+1) =
        (∑ z ∈ ρ.indices n, (∏ α, P α n (z.1 α).1 (z.1 α).2 -
          ∏ α, p α (pb_cen n (z.1 α).1) (pb_cen n (z.1 α).2)))/(n:ℝ)^ρ.d := by
      rw [hW n,← hd,sum_sub_distrib,sub_div]
    dsimp only
    rw [sub_zero,e,abs_mul,abs_of_pos hnr,abs_div,abs_of_pos hnd]
    calc (n:ℝ) * (|∑ z ∈ ρ.indices n, (∏ α, P α n (z.1 α).1 (z.1 α).2 -
          ∏ α, p α (pb_cen n (z.1 α).1) (pb_cen n (z.1 α).2))|/(n:ℝ)^ρ.d)
        ≤ n * ((n:ℝ)^ρ.d * (Bp^ρ.c * (ρ.c * (δ/n)))/(n:ℝ)^ρ.d) := by gcongr
      _ = Bp^ρ.c*ρ.c * δ := by field_simp; ring
      _ ≤ C * δ := mul_le_mul_of_nonneg_right (by rw [hC]; linarith) hδ0.le
      _ ≤ C * (ε/C) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC0.le
      _ = ε := by field_simp
  have h3 := fc_plano_add herr hpl
  exact ⟨0+w,fc_plano_congr (fun n _ => by ring) h3⟩

end
end ReinasTercero
#print axioms ReinasTercero.pb_malla
