import ReinasTercero.ArmazonDosB

/-! # Armazones, 8: n veces el campo como cruce directo más una lista de hilos, y su tamaño -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-- Los cruces por una línea intermedia de la familia G′: un hilo, o ninguno si G′ es una de las dos. -/
def ar_medio (F G : Fam) (L : List (Cara Bool)) (G' : Fam) : List (Hilo F G) :=
  match cruza F G',cruza G G' with
  | some a,some b => [ar_hiloDos F G G' (fun e => if e then b else a) L]
  | _,_ => []

theorem ar_medioBuen {F G : Fam} {L : List (Cara Bool)} (hL : ∀ U ∈ L, U.c ≠ 0)
    (hT : Regular (redCasilla L) (tablaZ tablaRaiz)) (G' : Fam) : ∀ h ∈ ar_medio F G L G', ar_Buen h := by
  intro h hh
  unfold ar_medio at hh
  split at hh
  · next a b ha hb =>
    rw [List.mem_singleton.mp hh]
    refine ar_buenDos (fun e => ?_) hL hT
    cases e
    · exact ha
    · exact hb
  · cases hh

theorem ar_medioValor (F G : Fam) (L : List (Cara Bool)) (G' : Fam) {n : ℕ} (hn : 0 < n) (l m : ℤ) :
    ((ar_medio F G L G').map fun h => h.valor n l m).sum = -((1/(n:ℝ)) *
      ∑ v ∈ lineasFis n G', cruceM tablaRaiz n (F,l) (G',v) * cruceM tablaRaiz n (G',v) (G,m)) := by
  unfold ar_medio
  split
  · next a b ha hb =>
    rw [List.map_singleton,List.sum_singleton]
    refine ar_dosValor (fun e => ?_) hn l m
    cases e
    · exact ha
    · exact hb
  · next h =>
    have z (v : ℤ) : cruceM tablaRaiz n (F,l) (G',v) * cruceM tablaRaiz n (G',v) (G,m) = 0 := by
      by_cases a : F = G'
      · rw [a,co_cruceMisma,zero_mul]
      by_cases b : G = G'
      · rw [b,co_cruceMisma,mul_zero]
      obtain ⟨x,hx⟩ := Option.ne_none_iff_exists'.mp fun e => a (cruzaNada.mp e)
      obtain ⟨y,hy⟩ := Option.ne_none_iff_exists'.mp fun e => b (cruzaNada.mp e)
      exact (h x y hx hy).elim
    simp only [z,sum_const_zero,mul_zero,neg_zero,List.map_nil,List.sum_nil]

/-- La suma en todas las líneas, familia por familia. -/
theorem ar_sumaLineas (n : ℕ) (g : Fam × ℤ → ℝ) : ∑ p ∈ todasFis n, g p =
    ∑ v ∈ lineasFis n .R, g (.R,v) + ∑ v ∈ lineasFis n .C, g (.C,v) + ∑ v ∈ lineasFis n .D, g (.D,v) +
      ∑ v ∈ lineasFis n .A, g (.A,v) := by
  rw [← Finset.sum_coe_sort (todasFis n) g]
  refine (sumaLineas g).trans ?_
  have : (univ : Finset Fam) = {.R,.C,.D,.A} := by decide
  rw [this,sum_insert (by decide),sum_insert (by decide),sum_insert (by decide),sum_singleton]
  ring

/-- En las líneas del tablero, n veces el campo menos el cruce directo es una suma de hilos que se pueden
añadir, con error O(1/n³). -/
theorem ar_lista (hM : LeyMasasRegular) (hH : LeyHilosFuerte) (F G : Fam) :
    ∃ Λ : List (Hilo F G), (∀ h ∈ Λ, ar_Buen h) ∧ ∃ (C : ℝ) (N : ℕ), 0 ≤ C ∧ ∀ n ≥ N, 0 < n →
      ∀ l ∈ lineasFis n F, ∀ m ∈ lineasFis n G,
        |(n:ℝ) * campoFis n (fun i j => tablaRaiz n i j/n) (F,l) (G,m) - cruceM tablaRaiz n (F,l) (G,m) -
          (Λ.map fun h => h.valor n l m).sum| ≤ C/(n:ℝ)^3 := by
  obtain ⟨L,hL,hT⟩ := hM
  obtain ⟨Λ,hΛ,C,N,hC,h⟩ := hH F G
  refine ⟨Λ ++ (ar_medio F G L .R ++ ar_medio F G L .C ++ ar_medio F G L .D ++ ar_medio F G L .A),
    fun k hk => ?_,C,N,hC,fun n hn hp l hl m hm => ?_⟩
  · simp only [List.mem_append] at hk
    rcases hk with hk | ((hk | hk) | hk) | hk
    · exact ar_buenSuelto (hΛ k hk).1 (hΛ k hk).2.1 (hΛ k hk).2.2
    all_goals exact ar_medioBuen hL hT _ k hk
  · have a := h n hn hp l hl m hm
    refine le_trans (le_of_eq (congrArg _ ?_)) a
    rw [ar_sumaLineas n fun p => cruceM tablaRaiz n (F,l) p * cruceM tablaRaiz n p (G,m)]
    simp only [List.map_append,List.sum_append,ar_medioValor F G L _ hp l m]
    ring

/-- En las líneas del tablero, n veces el campo menos el cruce directo está acotado. -/
theorem ar_cotaResto : ∃ (D : ℝ) (N : ℕ), 0 ≤ D ∧ ∀ n ≥ N, 0 < n → ∀ F G, ∀ l ∈ lineasFis n F,
    ∀ m ∈ lineasFis n G, |(n:ℝ) * campoFis n (fun i j => tablaRaiz n i j/n) (F,l) (G,m) -
      cruceM tablaRaiz n (F,l) (G,m)| ≤ D := by
  obtain ⟨P,hP,_,hcerca⟩ := co_raizCerca
  obtain ⟨L,_,_,hL⟩ := co_inversa hP
  obtain ⟨C,N,hC,h⟩ := hL 0 tablaRaiz hcerca
  refine ⟨3*C+1,N,by positivity,fun n hn hp F G l hl m hm => ?_⟩
  have d := h n hn hp
  let a : LinFis n := ⟨(F,l),enTodas.mpr hl⟩
  let b : LinFis n := ⟨(G,m),enTodas.mpr hm⟩
  have h1 := co_campo hp d a b
  have h2 : |co_A hP L 0 tablaRaiz n a b| ≤ C := d.cotaA a b
  have h3 : |co_G tablaRaiz n a b| ≤ C := d.cotaG a b
  rw [co_GVale hp] at h3
  have s (F : Fam) : |signoAx F| ≤ 1 := by cases F <;> simp [signoAx]
  have h4 : |signoAx F * signoAx G| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (s F) (abs_nonneg _) (s G)
  rw [pow_zero,div_one] at h1
  change |(n:ℝ) * campoFis n (fun i j => tablaRaiz n i j/n) (F,l) (G,m) -
    (signoAx F * signoAx G/2 - co_A hP L 0 tablaRaiz n a b)| ≤ C at h1
  change |cruceM tablaRaiz n (F,l) (G,m) + signoAx F * signoAx G/2| ≤ C at h3
  rw [abs_le] at h1 h2 h3 h4 ⊢
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2]

end
end ReinasTercero
