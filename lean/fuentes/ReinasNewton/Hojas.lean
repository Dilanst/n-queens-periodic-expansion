import ReinasNewton.Poda
namespace ReinasNewton
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}

open ReinasOperador

theorem ramaCercana {F : Perfil} {q : ℕ} {U V : ℕ → ℝ}
    (h : ErrorO (q+1) (fun n => V n - U n)) (hu : Rama F q U) : Rama F q V := by
  let g (i : ℕ) : ℕ → ℝ := if i=0 then U else 0
  refine Rama.paso g ?_ ?_
  · have hg (n : ℕ) : sumaMalla g q n = U n := by
      rw [sumaMalla,sum_eq_single 0]
      · simp [g]
      · intro i _ hi; simp [g,hi]
      · simp
    simp only [hg]
    exact h
  intro i _
  by_cases hi : i = 0
  · simpa [g,hi] using hu
  have hz : Rama F (q-i) (fun _ => 0) := by
    simpa using (Rama.suma (P:=F) (p:=q-i) ∅ (fun _ _ => 0) (by simp))
  simpa [g,hi] using hz

theorem hojas : LeyHojas := by
  intro F X Y hf hg hx ι l a S e w hd k q hq U V
  obtain ⟨M,L,A,hL,hA,h⟩ := hd
  obtain ⟨_,_,ht⟩ := redFirme hf hg
  obtain ⟨_,_,hr⟩ := ht k
  let S' (n : ℕ) := (S n) ×ˢ (univ : Finset (Fin l → Fin n))
  let w' (n : ℕ) (i : ι n × (Fin l → Fin n)) := w n i.1
  have htam : ∀ n ≥ max 128 M, 0 < n → ((S' n).card:ℝ) ≤ L*(n:ℝ)^(e+l) := by
    intro n hn hp
    simp only [S',card_product,card_univ,Fintype.card_fun,Fintype.card_fin,
      Nat.cast_mul,Nat.cast_pow,pow_add,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h n (le_of_max_le_right hn) hp).2.1 (by positivity)
  have hw : ∀ n ≥ max 128 M, 0 < n → ∀ i ∈ S' n, |w' n i| ≤ A := by
    intro n hn hp i hi
    exact (h n (le_of_max_le_right hn) hp).2.2 _ (mem_product.mp hi).1
  have hred := hr (ι:=fun n => ι n × (Fin l → Fin n)) (S:=S') (w:=w')
    (X:=X) (Y:=Y) (d:=e+l) (M:=max 128 M) univ (aristas a) hL hA
    (fun n hn _ => hx n (le_of_max_le_left hn)) htam hw q hq
  have he : ErrorO (q+1) (fun n => V n - U n) := by
    obtain ⟨C,N,hC,h₀⟩ := hred.2.1
    refine ⟨C,max 128 N,hC,?_⟩
    intro n hn hp
    change |V n - normalizada S e w n| ≤ _
    rw [abs_sub_comm,← poda a S e w (X:=X) hp (hx n (le_of_max_le_left hn)).1]
    exact h₀ n (le_of_max_le_right hn) hp
  have he' : ErrorO (q+1) (fun n => U n - V n) := by
    obtain ⟨C,N,hC,h₀⟩ := he
    refine ⟨C,N,hC,?_⟩
    intro n hn hp
    change |U n - V n| ≤ _
    rw [abs_sub_comm]
    exact h₀ n hn hp
  exact ⟨he,⟨ramaCercana he,ramaCercana he'⟩,fun c => ⟨pasaCorte he,pasaCorte he'⟩⟩

theorem hojasClase : LeyHojasClase := by
  intro F X Y hf hg hx l d a b k q hq V
  let w := fun (n : ℕ) (i : Fin n) => marcaClase b i.val
  let S := fun (n : ℕ) => (univ : Finset (Fin n))
  have hd : DatosProducto F Y S 1 w := by
    refine ⟨128,1,1,zero_le_one,zero_le_one,?_⟩
    intro n hn _
    refine ⟨(hx n hn).2.2,by simp [S],?_⟩
    intro i _
    simp only [w,marcaClase]
    split <;> norm_num
  let c := fun _ : Unit => b
  have hbase : Corte (normalizada S 1 w) (coefClases c) q := by
    have he : ErrorO (q+1)
        (fun n => normalizada S 1 w n - redClases c (fun m => p (X m)) n) := by
      refine ⟨0,128,le_rfl,?_⟩
      intro n hn hp
      have hp' : (0:ℝ) < n := by exact_mod_cast hp
      have hr : 0 < d := b.r.pos
      have hr' : (0:ℝ) < d := by exact_mod_cast hr
      have eq : normalizada S 1 w n = redClases c (fun m => p (X m)) n := by
        rw [valorRedClases c (hx n hn).1 hp]
        simp only [S,normalizada,w,c,pow_one,Fintype.prod_unique]
        rw [Fin.sum_univ_eq_sum_range (marcaClase b),cuentaClase]
        field_simp
      simp only [eq,sub_self,abs_zero,zero_div,le_refl]
    exact pasaCorte he (corteExactoClases b.r.pos c (X:=X) (fun m hm => (hx m hm).1) q)
  have h := hojas hf hg hx a S 1 w hd k q hq
  exact ⟨(h.2.2 _).mp hbase,h.2.1.mp (ramaConstante hbase (iniciaCoefClases c))⟩

end
end ReinasNewton
