import ReinasTerna.Vuelta
import ReinasDiscos.Fondo

/-! Cierre axial del término de retorno. El peso F puede ser complejo
y arbitrario. La segunda suma usa el mismo puente en ambos sentidos. -/
namespace ReinasRetorno.Axial
open Finset ReinasExtraccion ReinasMetas.Exterior ReinasDiscos ReinasRamas
open ReinasCoste (Fam Tablero)
open ReinasInserta ReinasRecorte ReinasCorrespondencia ReinasRefina
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 2400
variable {S A B : Finset Linea} {s : ℝ}

theorem ejes (ha : A ⊆ S) (hb : B ⊆ S) (hd : Disjoint A B)
    (hs : 0 < s) (hA : (A.card:ℝ) = s) (hB : (B.card:ℝ) = s)
    (F : Linea → ℂ) :
    let d := fun i j => (dTorres A B s i j : ℂ)
    (s:ℂ) * ((-3/2:ℂ) * (∑ i ∈ S, F i * d i i) +
      (1/2:ℂ) * (∑ i ∈ S, ∑ j ∈ S, d i j * (F i * d j j + F j * d i i))) =
      (-3/4:ℂ) * ∑ i ∈ A ∪ B, F i := by
  intro d
  let U := A ∪ B
  let c : ℂ := 3/(4*(s:ℂ))
  have hu : U ⊆ S := union_subset ha hb
  have hz (i) (h : i ∉ U) (j) : d i j = 0 := by
    simp only [U,mem_union,not_or] at h
    simp [d,dTorres,h.1,h.2]
  have he (i j) : d i j = d j i := congrArg Complex.ofReal (simetriaTorres hd s i j)
  have hf (i) (hi : i ∈ U) : d i i = c ∧ ∑ j ∈ U, d i j = 1/2 := by
    obtain ⟨h₁,h₂⟩ := filaTorresExacta hd hs hA hB hi
    dsimp [d,U,c]
    rw [h₁,← Complex.ofReal_sum,h₂]
    push_cast
    exact ⟨rfl,rfl⟩
  have diag : (∑ i ∈ S, F i * d i i) = (∑ i ∈ U, F i) * c := by
    rw [← sum_subset hu (fun i _ h => by rw [hz i h,mul_zero]),sum_mul]
    exact sum_congr rfl fun i hi => by rw [(hf i hi).1]
  have uno : (∑ i ∈ S, ∑ j ∈ S, d i j * (F i * d j j)) =
      (1/2:ℂ) * ((∑ i ∈ U, F i) * c) := by
    rw [← sum_subset hu (fun i _ h => by simp [hz i h]),sum_mul,mul_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [← sum_subset hu (fun j _ h => by rw [he i j,hz j h,zero_mul]),
        ← (hf i hi).2,sum_mul]
    exact sum_congr rfl fun j hj => by rw [(hf j hj).1]
  have dos : (∑ i ∈ S, ∑ j ∈ S, d i j * (F j * d i i)) =
      (1/2:ℂ) * ((∑ i ∈ U, F i) * c) := by
    rw [sum_comm]
    refine Eq.trans ?_ uno
    exact sum_congr rfl fun j _ => sum_congr rfl fun i _ => by rw [he i j]
  simp only [mul_add (d _ _),sum_add_distrib]
  rw [diag,uno,dos]
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  change _ = (-3/4:ℂ) * ∑ i ∈ U, F i
  unfold c
  field_simp
  ring

theorem suma (n t : ℕ) (L : Finset ℕ) (f : Linea → ℂ) :
    (∑ F : Fam, ∑ a ∈ (tablero n t L).lineas F, f (F,a)) =
       ∑ i ∈ soporte n L, f i := by
  refine Eq.trans ?_ (sum_fiberwise_of_maps_to (g:=Prod.fst) (t:=univ)
      (fun _ _ => mem_univ _) f)
  refine sum_congr rfl fun F _ => ?_
  change (∑ a ∈ ((soporte n L).filter (fun i => i.1=F)).image Prod.snd, f (F,a)) = _
  rw [sum_image]
  · refine sum_congr rfl fun i hi => ?_
    exact congrArg f (Prod.ext (mem_filter.mp hi).2.symm rfl)
  · intro i hi j hj h
    exact Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) h

theorem sumaDos (n t : ℕ) (L : Finset ℕ) (f : Linea → Linea → ℂ) :
    (∑ F : Fam, ∑ G : Fam, ∑ a ∈ (tablero n t L).lineas F,
      ∑ b ∈ (tablero n t L).lineas G, f (F,a) (G,b)) =
    ∑ i ∈ soporte n L, ∑ j ∈ soporte n L, f i j := by
  rw [← suma n t L (fun i => ∑ j ∈ soporte n L, f i j)]
  refine sum_congr rfl fun F _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun a _ => suma n t L (f (F,a))

variable {n t J p : ℕ} {L R C D : Finset ℕ} {b b' K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

theorem fisica (Y : DatosRama n t J p b b' K r D L R C w) (F : Linea → ℂ) :
    let M := Balance.motor Y
    let d := fun i j => (dTorres (soporte n R) (soporte n C) t i j : ℂ)
    (t:ℂ) * ((-3/2:ℂ)*(∑ f : Fam, ∑ a ∈ M.T.lineas f, F (f,a) * d (f,a) (f,a)) +
       (1/2:ℂ)*(∑ f : Fam, ∑ g : Fam, ∑ a ∈ M.T.lineas f, ∑ c ∈ M.T.lineas g,
         d (f,a) (g,c) * (F (f,a) * d (g,c) (g,c) + F (g,c) * d (f,a) (f,a)))) =
    (-3/4:ℂ) * ∑ i ∈ soporte n R ∪ soporte n C, F i := by
  intro M d
  have h₁ := suma n t L (fun i => F i * d i i)
  have h₂ := sumaDos n t L (fun i j => d i j * (F i * d j j + F j * d i i))
  change (∑ f : Fam, ∑ a ∈ M.T.lineas f, F (f,a) * d (f,a) (f,a)) = _ at h₁
  change (∑ f : Fam, ∑ g : Fam, ∑ a ∈ M.T.lineas f, ∑ c ∈ M.T.lineas g,
         d (f,a) (g,c) * (F (f,a) * d (g,c) (g,c) + F (g,c) * d (f,a) (f,a))) = _ at h₂
  rw [h₁,h₂]
  exact ejes (restringe n Y.H.filas) (restringe n Y.H.cols) (separadas n Y.H.separa)
    (Nat.cast_pos.mpr Y.hs) (by rw [ReinasMetas.Exterior.cardinal,Y.H.nr])
    (by rw [ReinasMetas.Exterior.cardinal,Y.H.nc]) F

end
end ReinasRetorno.Axial
