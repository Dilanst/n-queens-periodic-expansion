import ReinasMomentos.Movimiento
namespace ReinasMomentos
open ReinasNewton ReinasOperador
open ReinasEstabilidad ReinasEquilibrio ReinasEnergia ReinasGanancia ReinasTaylor ReinasExistencia ReinasAnaliticas Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1900000
variable {n : ℕ}


variable {ι : ℕ → Type} {β : Type}

def extendida (s : Finset β) := (s.map (Function.Embedding.some)).cons none (by simp)
def extiende (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
    (z u : ∀ n, Indice n → ℝ) (n : ℕ) (a : ι n) : Option β → ℝ :=
  fun b => match b with
    | some j => z n (.inl (e n a j))
    | none => ∑ j ∈ s, u n (.inl (e n a j))

theorem extiendeProd (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : Caminos) (u : ∀ n, Indice n → ℝ) (n : ℕ) (a : ι n) :
    (∏ j ∈ extendida s, extiende s e (inicial Y) u n a j) =
      productoRed s e Y 0 n a * ∑ j ∈ s, u n (.inl (e n a j)) := by
  simp only [extendida,prod_cons,prod_map]
  rw [mul_comm]
  rfl

theorem extiendeLee (S : ∀ n, Finset (ι n)) (d : ℕ)
    (s : Finset β) (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : Caminos) (u : ∀ n, Indice n → ℝ) (n : ℕ) :
    normalizada S d (red (extendida s) w
      (extiende s e (inicial Y) (fun n i => (n:ℝ)^2 * u n i))) n =
      parFisico (carga S d s w e Y n) (u n) := by
  rw [observaCarga]
  simp only [normalizada,red,extiendeProd,← mul_sum]

theorem extiendeDos (S : ∀ n, Finset (ι n)) (d : ℕ)
    (s : Finset β) (w : ∀ n, ι n → ℝ) (e : ∀ n, ι n → β → Fin n × Fin n)
    (Y : Caminos) (X : ∀ n, Tabla n) (n : ℕ) (hn : 0 < n) :
    normalizada S d (red (extendida s) w
      (extiende s e (inicial (quieta X)) (campoReal X Y))) n =
      lecturaReal S d s w e Y X n := by
  rw [← show parFisico (carga S d s w e (quieta X) n) (pasoReal X Y n) =
      lecturaReal S d s w e Y X n from
    reciprocidad (gramAdjunta hn (quieta X) _) (gramAdjunta hn (quieta X) _)]
  exact extiendeLee S d s w e _ (pasoReal X Y) n

theorem cotaExtension (s : Finset β) (e : ∀ n, ι n → β → Fin n × Fin n)
    (z t u v : ∀ n, Indice n → ℝ) {B D : ℝ} (hB : 1 ≤ B) (hD : 0 ≤ D)
    (h : ∀ i, |z n i| ≤ B ∧ |t n i| ≤ B ∧ |z n i - t n i| ≤ D / (n:ℝ)^2 ∧
      |u n i| ≤ B ∧ |v n i| ≤ B ∧ |u n i - v n i| ≤ D / (n:ℝ)^2)
    (a : ι n) (j : Option β) :
    let x := extiende s e z u n a j
    let y := extiende s e t v n a j
    |x| ≤ (s.card + 1:ℝ)*B ∧ |y| ≤ (s.card + 1:ℝ)*B ∧
      |x-y| ≤ ((s.card + 1:ℝ)*D) / (n:ℝ)^2 := by
  have hbn : 0 ≤ B := by linarith
  have hdb : 0 ≤ D / (n:ℝ)^2 := by positivity
  have mult (b : ℝ) (hb : 0 ≤ b) : b ≤ (s.card + 1:ℝ)*b := by
    rw [add_mul,one_mul]
    exact le_add_of_nonneg_left (by positivity)
  have ac (g : β → ℝ) (b : ℝ) (hb : 0 ≤ b) (hg : ∀ j, |g j| ≤ b) :
      |∑ j ∈ s, g j| ≤ (s.card + 1:ℝ)*b := by
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun j _ => hg j)).trans ?_)
    rw [sum_const,nsmul_eq_mul,add_mul]
    exact le_add_of_nonneg_right (by positivity)
  dsimp only
  rw [mul_div_assoc]
  cases j with
  | none =>
    simp only [extiende, ← sum_sub_distrib]
    exact ⟨ac _ B hbn (fun j => (h _).2.2.2.1),
      ac _ B hbn (fun j => (h _).2.2.2.2.1), ac _ _ hdb (fun j => (h _).2.2.2.2.2)⟩
  | some j =>
    obtain ⟨h1,h2,h3,_⟩ := h (.inl (e n a j))
    exact ⟨h1.trans (mult _ hbn), h2.trans (mult _ hbn), h3.trans (mult _ hdb)⟩

end
end ReinasMomentos
