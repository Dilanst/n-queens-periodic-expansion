import ReinasMomentos.AdjuntaMeta
namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}


theorem gramAdjunta (hn : 0 < n) (Y : Caminos) (c : Indice n → ℝ) :
    GramFirme (inicial Y n) c (adjunta Y n c) := by
  have h := gramResolvente hn (Y n 0) (fun i => c i / inicial Y n i)
  simpa only [inicial,mul_div_cancel₀ _ (Real.exp_pos _).ne'] using h

theorem reciprocidad {w f c u v : Indice n → ℝ}
    (hu : GramFirme w f u) (hv : GramFirme w c v) :
    parFisico c u = parFisico f v := by
  unfold parFisico
  rw [← hv.2 _ hu.1, ← hu.2 _ hv.1]
  exact sum_congr rfl fun i _ => mul_right_comm _ _ _

theorem observaCarga {ι : ℕ → Type} {β : Type} (S : ∀ n, Finset (ι n))
    (d : ℕ) (s : Finset β) (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : Caminos) (u : Indice n → ℝ) :
    parFisico (carga S d s w e Y n) u =
      (∑ a ∈ S n, w n a * (productoRed s e Y 0 n a *
        ((n:ℝ)^2 * ∑ b ∈ s, u (.inl (e n a b))))) / (n:ℝ)^d := by
  classical
  unfold parFisico carga
  simp only [← mul_div_assoc, div_mul_eq_mul_div, ← sum_div, mul_sum, sum_mul]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [sum_eq_single (Sum.inl (e n a b))]
  · simp [masas, mul_assoc]
  · intro i _ hi
    simp [hi]
  · simp

theorem leePrimerMomento {ι : ℕ → Type} {β : Type} (S : ∀ n, Finset (ι n))
    (d : ℕ) (s : Finset β) (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : Caminos) (n : ℕ) :
    momentoProducto S d s w e Y (fun _ => 1) 1 n =
      parFisico (carga S d s w e Y n) (Y n 1 - Y n 0) := by
  rw [observaCarga]
  simp [momentoProducto,normalizada,incrementoRed]

theorem dual : LeyDual := by
  intro F Y n hn hy ι β S d s w e
  rw [leePrimerMomento]
  exact reciprocidad (fuenteInicial hn hy) (gramAdjunta hn Y _)

theorem margenesDual : LeyMargenesDual := by
  intro n hn w x
  have ht := (memEspacioNewton (levanta x)).mpr ⟨x,rfl⟩
  have h := pruebaFuente hn w (levanta x) ht
  rw [pruebaBlancoNewton] at h
  simp only [mul_add,add_mul,sum_add_distrib] at h
  have he : parFisico (fuente w) (levanta x) = blanco x - parFisico w (levanta x) :=
    eq_sub_of_add_eq (add_comm _ _ |>.trans h)
  let g := fun z : Fin n × Fin n => w (.inl z)
  have hc : (∑ i, ∑ j, g (i,j) * x.c j) = ∑ j, (∑ i, w (.inl (i,j))) * x.c j := by
    rw [sum_comm]
    simp only [sum_mul,g]
  rw [he]
  simp only [parFisico, Fintype.sum_sum_type,Fintype.sum_prod_type,masas,levanta,
    Sum.elim_inl,Sum.elim_inr,one_mul,z,mul_add,sum_add_distrib]
  rw [hc,agrupaFuente g idD,agrupaFuente g idA]
  simp only [lecturaMargenes,blanco,g,mul_sub,mul_one,sub_mul,sum_sub_distrib,← sum_mul]
  ring

end
end ReinasMomentos
