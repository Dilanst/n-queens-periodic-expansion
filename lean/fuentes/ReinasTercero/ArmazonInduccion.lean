import ReinasTercero.ArmazonValor
import ReinasTercero.ArmazonLista

/-! # Armazones, 9: inducción en los enlaces pendientes

Una suma que cumple `ar_Inv` sólo ve la paridad. Sin enlaces pendientes es la ley de los desplazamientos
paralelos; cada enlace se cambia por su lista de hilos y un error O(1/n³). -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V]

/-- Un peso regular está acotado en su región desde un tamaño. -/
theorem ar_cotaPeso {R : Red V} {g : ℕ → (V → ℤ) → ℝ} (h : Regular R g) :
    ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n → ∀ x, R.dentro n x → |g n x| ≤ C := by
  obtain ⟨k,h⟩ := h
  obtain ⟨C,M,N,hC,h⟩ := h 0
  exact ⟨C,N,hC,fun n hn hp x hx => (h n hn hp x).1 hx⟩

/-- Sin enlaces pendientes. -/
theorem ar_base (hP : LeyParalelos) {R : Red V} {K : ℕ} {g : ℕ → (V → ℤ) → ℝ} {P : List (Raya V × Raya V)}
    {B : ℤ → ℤ → V → ℤ} (hI : ar_Inv R K g P B) : Pares 3 (R.suma K g) :=
  hP R K g hI.caja hI.noNulos hI.regular
    (fun C hC => (hI.una C (List.mem_append_left _ hC)).imp fun _ h => ⟨h.1,h.2.2⟩)
    (fun C hC => (hI.una C (List.mem_append_right _ hC)).imp fun _ h => ⟨h.1,h.2.2⟩)
    fun C hC C' hC' l => Or.inl ((hI.dos C hC C' hC' l).imp fun _ h => ⟨h.1,h.2.2⟩)

/-- El paso: si las sumas con un enlace menos sólo ven la paridad, ésta también. -/
theorem ar_unoMas (hM : LeyMasasRegular) (hH : LeyHilosFuerte) {R : Red V} {K : ℕ} {g : ℕ → (V → ℤ) → ℝ}
    {p : Raya V × Raya V} {P : List (Raya V × Raya V)} {B : ℤ → ℤ → V → ℤ} (hI : ar_Inv R K g (p::P) B)
    (ih : ∀ h : Hilo p.1.fam p.2.fam, ar_Buen h → Pares 3 ((ar_red R p h).suma (max K h.radio) fun n w =>
      ar_peso g p h n w * ar_prod n w (ar_pend h.Y P))) :
    Pares 3 (R.suma K fun n x => g n x * ar_prod n x (p::P)) := by
  obtain ⟨Λ,hΛ,C,N,hC,he⟩ := ar_lista hM hH p.1.fam p.2.fam
  obtain ⟨D,N₁,hD,hd⟩ := ar_cotaResto
  obtain ⟨G,N₂,hG,hg⟩ := ar_cotaPeso hI.regular
  let q (n : ℕ) (x : V → ℤ) (Λ : List (Hilo p.1.fam p.2.fam)) : ℝ :=
    (Λ.map fun h => h.valor n (co_val p.1.c x) (co_val p.2.c x)).sum
  -- los hilos, uno a uno
  have hilos (Λ : List (Hilo p.1.fam p.2.fam)) (hΛ : ∀ h ∈ Λ, ar_Buen h) :
      Pares 3 (R.suma K fun n x => g n x * q n x Λ * ar_prod n x P) := by
    induction Λ with
    | nil =>
      refine (paresCte 3 0).desde (N := 0) fun n _ => ?_
      simp only [q,List.map_nil,List.sum_nil,mul_zero,zero_mul]
      simp [Red.suma]
    | cons h Λ ihΛ =>
      have a := ih h (hΛ h List.mem_cons_self)
      have b := ihΛ fun k hk => hΛ k (List.mem_cons_of_mem _ hk)
      refine (a.mas b).desde (N := 1) fun n hn => ?_
      have k := ar_valorAnade hI (hΛ h List.mem_cons_self) hn fun n x => ar_prod n x P
      simp only [ar_prodPend]
      rw [k,← co_sumaMas]
      refine co_sumaIgual fun x _ => ?_
      simp only [q,List.map_cons,List.sum_cons]
      ring
  -- el error
  have resto : Pares 3 (R.suma K fun n x => g n x * (ar_resto n x p - q n x Λ) * ar_prod n x P) := by
    refine ErrorO.pares (ar_errorSuma (C := G*C*D^P.length) (N := max N (max N₁ N₂)) (by positivity)
      fun n hn hp x hx => ?_)
    have r := hI.rango n x hp hx
    have e1 := he n (by omega) hp _ (r p List.mem_cons_self).1 _ (r p List.mem_cons_self).2
    have e2 := ar_cotaProd hD P fun s hs =>
      hd n (by omega) hp s.1.fam s.2.fam _ (r s (List.mem_cons_of_mem _ hs)).1 _
        (r s (List.mem_cons_of_mem _ hs)).2
    have e3 := hg n (by omega) hp x hx
    have e1 : |ar_resto n x p - q n x Λ| ≤ C/(n:ℝ)^3 := e1
    rw [abs_mul,abs_mul]
    calc _ ≤ G * (C/(n:ℝ)^3) * D^P.length := by gcongr
      _ = _ := by ring
  refine ((hilos Λ hΛ).mas resto).desde (N := 0) fun n _ => ?_
  rw [← co_sumaMas]
  refine co_sumaIgual fun x _ => ?_
  simp only [ar_prod,List.map_cons,List.prod_cons]
  ring

/-- Una suma con enlaces pendientes que cumple las condiciones sólo ve la paridad. -/
theorem ar_pares (hP : LeyParalelos) (hM : LeyMasasRegular) (hH : LeyHilosFuerte) (k : ℕ) :
    ∀ {V : Type} [Fintype V] {R : Red V} {K : ℕ} {g : ℕ → (V → ℤ) → ℝ} {P : List (Raya V × Raya V)}
      {B : ℤ → ℤ → V → ℤ}, P.length = k → ar_Inv R K g P B →
      Pares 3 (R.suma K fun n x => g n x * ar_prod n x P) := by
  induction k with
  | zero =>
    intro V _ R K g P B hk hI
    rw [List.length_eq_zero_iff.mp hk] at hI ⊢
    simpa [ar_prod] using ar_base hP hI
  | succ k ih =>
    intro V _ R K g P B hk hI
    obtain ⟨p,P,rfl⟩ := List.exists_cons_of_length_eq_add_one hk
    refine ar_unoMas hM hH hI fun h hb => ih ?_ (ar_anade hI hb)
    rw [ar_pend,List.length_map]
    exact Nat.succ.inj hk

end
end ReinasTercero
