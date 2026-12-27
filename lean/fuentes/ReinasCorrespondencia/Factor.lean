import ReinasExtraccion
namespace ReinasCorrespondencia
open ReinasRecorte ReinasInserta ReinasOperador ReinasExtraccion
open Filter Topology Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 3000000

def estrella (X Y : ℕ → ℂ) (g : ℕ) := ∑ j ∈ range (g+1), X j * Y (g-j)

theorem conmuta (X Y : ℕ → ℂ) : estrella X Y = estrella Y X := by
  funext g
  unfold estrella
  rw [← sum_range_reflect (fun i => X i * Y (g-i)) (g+1)]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [Nat.add_sub_cancel,show g-(g-j)=j by omega,mul_comm]

theorem giraFactor (C X Y : ℕ → ℂ) (g : ℕ) :
    estrella C (estrella X Y) g = estrella Y (estrella C X) g := by
  rw [conmuta X Y]
  simp only [estrella,mul_sum]
  rw [gira g (fun i j => C i * (Y j * X (g-i-j)))]
  refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
  rw [Nat.sub_right_comm,mul_left_comm]

theorem cancelaFactor {C X Y : ℕ → ℂ} (hc : C 0 ≠ 0) {G : ℕ}
    (h : ∀ g ≤ G, estrella C X g = estrella C Y g) (g : ℕ) (hg : g ≤ G) :
    X g = Y g := by
  induction g using Nat.strong_induction_on with
  | h g ih =>
    have e := h g hg
    unfold estrella at e
    rw [sum_range_succ',sum_range_succ',Nat.sub_zero] at e
    have htail : (∑ j ∈ range g, C (j+1) * X (g-(j+1))) =
        ∑ j ∈ range g, C (j+1) * Y (g-(j+1)) := by
      refine sum_congr rfl fun j hj => ?_
      have := mem_range.mp hj
      rw [ih (g-(j+1)) (by omega) (by omega)]
    rw [htail] at e
    exact mul_left_cancel₀ hc (add_left_cancel e)

variable {T : ℕ → ℕ → ℝ} {b F : Serie2} {N G : ℕ}

def libreFactor (T : ℕ → ℕ → ℝ) (g : ℕ) : ℂ := T 0 g

def conContacto (T : ℕ → ℕ → ℝ) (b : Serie2) (k g : ℕ) : ℂ :=
  ∑ h ∈ range (k+1), (ReinasOperador.marca T h g:ℂ)*b k h

theorem identificaContacto
    (ht : ∀ h k, ReinasOperador.marca T (h+1) k = T h k)
    (b : Serie2) (k : ℕ) :
    conContacto T b k = estrella (libreFactor T) (brutaG b k) := by
  rw [conmuta]
  funext g
  simp only [estrella,brutaG,libreFactor,conContacto,marcaFormal T ht,
    Complex.ofReal_sum,Complex.ofReal_mul,sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

/-- La igualdad de coeficientes que se pide al desarrollo no normalizado.
    La serie libre no se sustituye por uno a grados positivos. -/
def IdentidadCruda (T : ℕ → ℕ → ℝ) (b F : Serie2) (N G : ℕ) : Prop :=
  ∀ a < N, ∀ g ≤ G, estrella (libreFactor T) (F a) g =
    conContacto T b (a+1) g +
      ∑ i ∈ range a, razon a i * estrella (F i) (conContacto T b (a-i)) g

theorem retiraLibre (ht0 : T 0 0 ≠ 0)
    (ht : ∀ h k, ReinasOperador.marca T (h+1) k = T h k)
    (hm : IdentidadCruda T b F N G) : Recurre b F N G := by
  intro a ha
  let P := fun g => brutaG b (a+1) g +
    ∑ i ∈ range a, razon a i * estrella (brutaG b (a-i)) (F i) g
  have eq (g : ℕ) (hg : g ≤ G) : estrella (libreFactor T) (F a) g =
      estrella (libreFactor T) P g := by
    rw [hm a ha g hg,identificaContacto ht]
    simp_rw [identificaContacto ht]
    let V := fun i => estrella (brutaG b (a-i)) (F i)
    have ed : estrella (libreFactor T) P g =
        estrella (libreFactor T) (brutaG b (a+1)) g +
        ∑ i ∈ range a, razon a i * estrella (libreFactor T) (V i) g := by
      change (∑ j ∈ range (g+1), libreFactor T j * (brutaG b (a+1) (g-j) +
        ∑ i ∈ range a, razon a i * V i (g-j))) = _
      simp only [mul_add,mul_sum,sum_add_distrib]
      congr 1
      rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      change _ = razon a i * (∑ j ∈ range (g+1), libreFactor T j * V i (g-j))
      rw [mul_sum]
      exact sum_congr rfl fun _ _ => by ring
    rw [ed]
    exact congrArg (_ + ·) (sum_congr rfl fun i _ =>
      congrArg (razon a i * ·) (giraFactor _ _ _ g).symm)
  intro g hg
  rw [cancelaFactor (show libreFactor T 0 ≠ 0 by simpa [libreFactor] using ht0) eq g hg]
  simp only [P,estrella,mul_sum,mul_assoc]

/-- Coeficientes de la ecuación multiplicativa N' = N·F'.
    El término de z^0 de N es la serie T₀ entera. -/
def DerivadaCruda (T : ℕ → ℕ → ℝ) (b F : Serie2) (N G : ℕ) : Prop :=
  ∀ a < N, ∀ g ≤ G, ((a:ℂ)+1) * conContacto T b (a+1) g =
    ((a:ℂ)+1) * estrella (libreFactor T) (F a) g +
    ∑ i ∈ range a, ((i:ℂ)+1) * estrella (F i) (conContacto T b (a-i)) g

theorem ecuacionDeRed (h : DerivadaCruda T b F N G) : IdentidadCruda T b F N G := by
  intro a ha g hg
  have hn : (a:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  apply mul_left_cancel₀ hn
  rw [mul_add,h a ha g hg,mul_sum,add_assoc]
  have hh : (∑ i ∈ range a, ((i:ℂ)+1) * estrella (F i) (conContacto T b (a-i)) g) +
      (∑ i ∈ range a, ((a:ℂ)+1) * (razon a i * estrella (F i) (conContacto T b (a-i)) g)) = 0 := by
    rw [← sum_add_distrib]
    apply sum_eq_zero
    intro i _
    unfold razon
    field_simp
    ring
  rw [hh,add_zero]

end
end ReinasCorrespondencia
