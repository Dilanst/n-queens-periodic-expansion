import ReinasFibras
namespace ReinasRamas.Pares
open Finset ReinasRecorte ReinasInserta ReinasExtraccion ReinasCorrespondencia
open ReinasFibras.Insercion
open scoped Classical
noncomputable section
set_option maxHeartbeats 2000000
variable {s : ℕ} {U : Atomos} {L R C : Finset ℕ} {u : Finset ℕ → ℂ}

/-- Proyección bilineal sin conjugación. Una derivada de margen nulo
    mata toda la suma, con los pesos de las líneas aún presentes. -/
def proyecta (U : Atomos) (L : Finset ℕ) (u : Finset ℕ → ℂ) (i : ℕ) :=
  ∑ a ∈ fibrasFila U L, if i ∈ a then u a else 0

def bilineal (U : Atomos) (L : Finset ℕ) (u v : Finset ℕ → ℂ) : ℂ :=
  ∑ a ∈ fibrasFila U L, ∑ e ∈ fibrasFila U L, ((a ∩ e).card:ℂ)*u a*v e

theorem contrae (U : Atomos) (L : Finset ℕ) (u v : Finset ℕ → ℂ) :
    bilineal U L u v = ∑ i ∈ L, proyecta U L u i * proyecta U L v i := by
  unfold bilineal proyecta
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [sum_comm (s:=L)]
  refine sum_congr rfl fun a ha => ?_
  rw [sum_comm (s:=L)]
  refine sum_congr rfl fun e _ => ?_
  have h : L.filter (fun i => i ∈ a ∩ e) = a ∩ e := by
    have ha' : a ⊆ L := (mem_filter.mp ha).2
    ext i
    simp only [mem_filter,mem_inter]
    exact ⟨fun p => p.2,fun p => ⟨ha' p.1,p⟩⟩
  symm
  calc
    _ = ∑ i ∈ L, if i ∈ a ∩ e then u a*v e else 0 := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hp : i ∈ a <;> by_cases hq : i ∈ e <;> simp [hp,hq]
    _ = _ := by rw [← sum_filter,h,sum_const,nsmul_eq_mul,mul_assoc]

def sobrante (U : Atomos) (L : Finset ℕ) (u : Finset ℕ → ℂ) :=
  ∑ a ∈ fibrasFila U L, ∑ e ∈ fibrasFila U L, (((a ∩ e).card-1:ℕ):ℂ)*u a*u e

def seleccion (R : Finset ℕ) (u : Finset ℕ → ℂ) (a : Finset ℕ) :=
  ((a ∩ R).card:ℂ)*u a

def cuadrado (U : Atomos) (L R : Finset ℕ) (u : Finset ℕ → ℂ) :=
  ∑ i ∈ L, proyecta U L (seleccion R u) i ^ 2

theorem porChoque (H : FondoAxial U L R C s)
    (hne : ∀ a ∈ fibrasFila U L, a.Nonempty)
    (u : Finset ℕ → ℂ) (F : ℕ → ℂ) :
    parOrdenado U L R u F =
      ∑ a ∈ fibrasFila U L, ∑ e ∈ fibrasFila U L, if 0 < (a ∩ e).card then
        u a*(F ((a ∩ R).card+(e ∩ R).card)*u e) else 0 := by
  unfold parOrdenado
  refine sum_congr rfl fun a ha => ?_
  have ht : vetos U L {a} = (fibrasFila U L).filter (fun e => 0 < (a ∩ e).card) := by
    ext e
    rw [mem_filter]
    by_cases he : e ∈ fibrasFila U L
    · rw [vetoEsChoque H (uno H ha) he,and_iff_right he]
      simp only [mem_singleton,exists_eq_left,Finset.not_disjoint_iff,card_pos,Finset.Nonempty,mem_inter]
      constructor
      · rintro (rfl|⟨i,h₁,h₂⟩)
        · obtain ⟨i,h⟩ := hne _ ha
          exact ⟨i,h,h⟩
        · exact ⟨i,h₂,h₁⟩
      · exact fun ⟨i,h₁,h₂⟩ => Or.inr ⟨i,h₂,h₁⟩
    · simp [vetos,he]
  rw [ht,mul_sum,sum_filter]

theorem localDos (a e : Finset ℕ) (u : Finset ℕ → ℂ)
    (ha : (a ∩ R).card ≤ 1) (he : (e ∩ R).card ≤ 1)
    (ha' : (a ∩ R).card = 0 → a.card = 1) (he' : (e ∩ R).card = 0 → e.card = 1) :
    let f := fun h => if 0 < (a ∩ e).card then
      u a * (indicador h ((a ∩ R).card + (e ∩ R).card) * u e) else 0
    let i : ℂ := ((a ∩ e).card:ℂ)
    let j : ℂ := (((a ∩ e).card-1:ℕ):ℂ)
    let v := seleccion R u
    f 2 = i*v a*v e - j*u a*u e ∧
    f 1 + 2*f 2 = i*v a*u e + i*u a*v e - 2*(j*u a*u e) := by
  have h₁ : (a ∩ e).card ≤ a.card := card_le_card inter_subset_left
  have h₂ : (a ∩ e).card ≤ e.card := card_le_card inter_subset_right
  dsimp only
  by_cases h : 0 < (a ∩ e).card
  · have hp : 1 ≤ (a ∩ e).card := h
    rcases (show (a ∩ R).card = 0 ∨ (a ∩ R).card = 1 by omega) with x|x
    · have q : (a ∩ e).card = 1 := by have := ha' x; omega
      rcases (show (e ∩ R).card = 0 ∨ (e ∩ R).card = 1 by omega) with y|y <;>
        norm_num [q,seleccion,indicador,x,y]
    rcases (show (e ∩ R).card = 0 ∨ (e ∩ R).card = 1 by omega) with y|y
    · have q : (a ∩ e).card = 1 := by have := he' y; omega
      norm_num [q,seleccion,indicador,x,y]
    · norm_num [h,seleccion,indicador,x,y,Nat.cast_sub hp]
      constructor <;> ring
  · have h0 : (a ∩ e).card = 0 := by omega
    simp [h0]

theorem conjunto (H : FondoAxial U L R C s)
    (hne : ∀ a ∈ fibrasFila U L, a.Nonempty)
    (hk : ∀ a ∈ fibrasFila U L, (a ∩ R).card ≤ 1)
    (ho : ∀ a ∈ fibrasFila U L, (a ∩ R).card = 0 → a.card = 1)
    (hm : ∀ i ∈ L, proyecta U L u i = 0) :
    parOrdenado U L R u (indicador 2) = cuadrado U L R u - sobrante U L u ∧
    parOrdenado U L R u (indicador 1) = -2 * cuadrado U L R u := by
  let v := seleccion R u
  have hq : cuadrado U L R u = bilineal U L v v := by
    rw [contrae];simp [cuadrado,v,sq]
  have hl : bilineal U L v u = 0 := by
    rw [contrae]
    exact sum_eq_zero fun i hi => by rw [hm i hi,mul_zero]
  have hr : bilineal U L u v = 0 := by
    rw [contrae]
    exact sum_eq_zero fun i hi => by rw [hm i hi,zero_mul]
  have h2 : parOrdenado U L R u (indicador 2) = cuadrado U L R u - sobrante U L u := by
    rw [porChoque H hne,hq]
    unfold bilineal sobrante
    simp only [← sum_sub_distrib]
    exact sum_congr rfl fun a ha => sum_congr rfl fun e he =>
      (localDos a e u (hk a ha) (hk e he) (ho a ha) (ho e he)).1
  have h1 : parOrdenado U L R u (indicador 1) + 2*parOrdenado U L R u (indicador 2) =
      bilineal U L v u + bilineal U L u v - 2*sobrante U L u := by
    rw [porChoque H hne,porChoque H hne]
    unfold bilineal sobrante
    simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
    exact sum_congr rfl fun a ha => sum_congr rfl fun e he =>
      (localDos a e u (hk a ha) (hk e he) (ho a ha) (ho e he)).2
  refine ⟨h2,?_⟩
  rw [hl,hr,h2] at h1
  linear_combination h1

end
end ReinasRamas.Pares

