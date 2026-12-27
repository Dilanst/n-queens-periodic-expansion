import ReinasDiscrepancia.VacioMeta
import ReinasDiscrepancia.Congela
namespace ReinasDiscrepancia
open ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2800000
variable {n t : ℕ}

theorem sinChoque {x : Cuadro n} (h : ∀ e, ¬colision x e) : ordinario x := by
  have h1 := h (false,false)
  have h2 := h (false,true)
  have h3 := h (true,false)
  have h4 := h (true,true)
  simp only [colision,idD,Fin.ext_iff,Bool.not_true,Bool.not_false] at h1 h2 h3 h4
  refine ⟨?_,?_,?_,?_⟩
  · intro a b e
    cases a <;> cases b <;> simp only [Fin.ext_iff] at e <;> first | rfl | omega
  · intro a b e
    cases a <;> cases b <;> simp only [Fin.ext_iff] at e <;> first | rfl | omega
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [idD,Fin.ext_iff] at e <;> first | rfl | omega
  · rintro ⟨a,b⟩ ⟨c,d⟩ e
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp only [idA,Fin.ext_iff] at e <;> first | rfl | omega

theorem perdidaTC (n : ℕ) (e : Bool × Bool) :
    ((univ : Finset (Cuadro n)).filter (fun x => colision x e)).card ≤ n^3 := by
  have he (f : Cuadro n → Fin n × Fin n × Fin n)
      (h : ∀ x y : Cuadro n, colision x e → colision y e → f x = f y → x = y) :
      ((univ : Finset (Cuadro n)).filter (fun x => colision x e)).card ≤ n^3 := by
    calc
      _ ≤ (univ : Finset (Fin n × Fin n × Fin n)).card := by
        apply card_le_card_of_injOn f (fun _ _ => mem_univ _)
        exact fun x hx y hy => h x y (mem_filter.mp hx).2 (mem_filter.mp hy).2
      _ = _ := by simp [pow_succ,mul_assoc]
  rcases e with ⟨a,b⟩
  cases a
  · cases b
    · apply he (fun x => (x.1 true,x.2 false,x.2 true))
      intro x y hx hy hf
      simp only [colision,Prod.mk.injEq] at hx hy hf
      exact Prod.ext (extDos false (hx.trans (hf.1.trans hy.symm)) hf.1) (extDos false hf.2.1 hf.2.2)
    · apply he (fun x => (x.2 true,x.1 false,x.1 true))
      intro x y hx hy hf
      simp only [colision,Prod.mk.injEq] at hx hy hf
      exact Prod.ext (extDos false hf.2.1 hf.2.2) (extDos false (hx.trans (hf.1.trans hy.symm)) hf.1)
  · apply he (fun x => (x.1 true,x.2 b,x.2 (!b)))
    intro x y hx hy hf
    simp only [Prod.mk.injEq] at hf
    refine Prod.ext (extDos false ?_ hf.1) (extDos b hf.2.1 hf.2.2)
    simp only [colision,idD,Fin.ext_iff] at hx hy hf ⊢
    omega

theorem excepcionTC : LeyExcepcionTC := by
  intro n π z T
  let S := fun e => (univ : Finset (Cuadro n)).filter (fun x => colision x e)
  apply le_trans (b := (univ.biUnion S).card) (card_le_card ?_)
  · simpa using card_biUnion_le_card_mul univ S (n^3) (fun e _ => perdidaTC n e)
  intro x hx
  by_contra h
  have ho := sinChoque (x:=x) fun e he => h
    (mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨mem_univ _,he⟩⟩)
  apply (mem_sdiff.mp hx).2
  have hi (i j : Fin n) : cuatro i j ⊆ vivas π 0 z := by
    intro l hl
    simp [vivas,libres,filasRuta]
    simp only [cuatro,idD,idA,mem_insert,mem_singleton] at hl
    omega
  exact mem_filter.mpr ⟨mem_univ _,ho,
    fun a => hi (x.1 a) (x.2 false) (by simp [cuatro]),
    fun b => hi (x.1 false) (x.2 b) (by simp [cuatro]),
    fun p _ => hi (x.1 p.1) (x.2 p.2)⟩

theorem inicioVacio : LeyInicioVacio := by
  intro n D π z a r f hn hf hm hr hl
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h0 : fraccion n 0 = 1 := by simp [fraccion,hn.ne']
  have hu (T : Patron) : parcela D π 0 z T ≤ r + 4/n := by
    have hs : cuadros n (vivas π 0 z) T ⊆ univ := subset_univ _
    have hq := excepcionTC π z T
    rw [card_sdiff hs] at hq
    have hq' : (↑((univ : Finset (Cuadro n)).card - (cuadros n (vivas π 0 z) T).card):ℝ) ≤
        4*(n:ℝ)^3 := by exact_mod_cast hq
    have h := errorCuenta (caja D) (referencia (D.R T) 1)
      (referencia (D.R T) 1) (pow_pos hn 4) hs
    simp only [sub_self,abs_zero,sum_const_zero,add_zero] at h
    unfold parcela
    rw [h0]
    refine h.trans (add_le_add (hr T) ?_)
    rw [Nat.cast_pow]
    refine (div_le_div_of_nonneg_right hq' (by positivity : (0:ℝ) ≤ (n:ℝ)^4)).trans ?_
    apply le_of_eq
    field_simp
    ring
  have hp : pico (lineas n) (congelada D π 0 z) ≤ f :=
    picoLe.mpr ⟨hf,fun j hj => by simpa [congelada] using hl j hj⟩
  have hs := sum_le_sum (s:=univ) (fun T _ => hu T)
  rw [sum_const,nsmul_eq_mul,patrones] at hs
  unfold totalTC comun
  refine (add_le_add (add_le_add hm hs) hp).trans ?_
  apply le_of_eq
  push_cast
  ring
end
end ReinasDiscrepancia
