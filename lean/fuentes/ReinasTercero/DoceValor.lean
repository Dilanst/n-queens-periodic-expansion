import ReinasTercero.DoceValorH
import ReinasEstabilidad.Fisica

/-! # La parte principal de las doce parejas: `ReduccionPrincipalDoce`. Demostrada.

En cada una de las dos regiones el producto de las cuatro masas, menos c (3 s/n)² con el c que iguala las dos
sumas en la esquina de contenido tres, sólo ve la paridad por la ley de los desplazamientos paralelos. La suma
de lo que se ha quitado es explícita y da −J/3 por χ₃/n². Con el factor −1/2 y dos esquinas queda J/3. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia ReinasEstabilidad
open ReinasConjunto (tablaRaiz)
noncomputable section
open scoped Classical

variable {T : ∀ n, Fin n → Fin n → ℝ} {w ε : ℤ} {τ : Bool} {a b : Fin 4 → ℤ} {L : List (Cara Bool)}
variable {P : Perfil}

/-- El orden de las dos caras no importa. -/
theorem dv_esquinaVuelta {V : Type} [Fintype V] {R : Red V} {K : ℕ} {g : ℕ → (V → ℤ) → ℝ} {F G : Cara V}
    (h : EsquinaChica R K g F G) : EsquinaChica R K g G F := by
  intro M
  obtain ⟨C,N,hC,h⟩ := h M
  refine ⟨C,N,hC,fun n hn hp u v hu hv => ?_⟩
  have e : (∑ x ∈ cajaT V K n, if R.dentro n x ∧ G.en n x = u ∧ F.en n x = v then g n x else 0) =
      ∑ x ∈ cajaT V K n, if R.dentro n x ∧ F.en n x = v ∧ G.en n x = u then g n x else 0 :=
    sum_congr rfl fun x _ => if_congr (and_congr_right fun _ => and_comm) rfl rfl
  rw [e]
  exact h n hn hp v u hv hu

/-- Una región: la suma de las cuatro masas ve la paridad y −J/3 por χ₃. -/
theorem dv_region (hP : LeyParalelos) (h : dv_Llena w a b) (hε : ε = 0 ∨ ε = 1) (hf : Fisico P)
    (hT : dv_Cerca T P) (hL : ∀ W ∈ L, W.c ≠ 0) (hR : Regular (redCasilla L) (tablaZ T)) : Pares 3 fun n =>
      (dv_red w ε τ a b L).suma 1 (dv_peso T τ a b) n + dv_J P w τ a b/3*chi n/(n:ℝ)^2 := by
  have hl : (0:ℝ) < 1-(w:ℝ)/3 := by rcases h.ancho with rfl | rfl <;> norm_num
  have hε0 : 0 ≤ ε := by omega
  let c : ℝ := dv_J P w τ a b/(1-(w:ℝ)/3)
  have hc : c*(1-(w:ℝ)/3) = dv_J P w τ a b := div_mul_cancel₀ _ hl.ne'
  have q := dv_esquinaChica (T := T) (τ := τ) (L := L) h hε hf hT hc
  have p1 := dv_paralelos hP h hε0 hL ((dv_pesoRegular h hε0 hR).co_menos (dv_cuadRegular h hε0 c)) q
    (dv_esquinaVuelta q)
  have p2 := dv_sumaCuad (τ := τ) (L := L) h hε c
  rw [hc] at p2
  refine (p1.mas p2).desde (N := 0) fun n _ => ?_
  have e := co_sumaMas (R := dv_red w ε τ a b L) (K := 1) (n := n)
    (f := fun n x => dv_peso T τ a b n x - dv_cuad c n x) (g := dv_cuad c)
  simp only [sub_add_cancel] at e
  rw [← add_assoc,← e]

/-- La tabla de la raíz está a O(1/n²) de cualquier perfil físico y normal: sólo hay uno. -/
theorem dv_raiz (hf : Fisico P) (hN : Normal P) : dv_Cerca tablaRaiz P := by
  obtain ⟨Q,hQ,hQN,A,N,hA,h⟩ := co_raizCerca
  obtain ⟨u1,u2,u3,u4⟩ := perfilUnico hQ hQN hf hN
  refine ⟨A,N,hA,fun n hn hp i j => ?_⟩
  have hx : (0:ℝ) < n := by exact_mod_cast hp
  have m (i : Fin n) : ReinasEnergia.medio i ∈ Set.Icc (0:ℝ) 1 := by
    have h1 : (i:ℝ)+1 ≤ n := by exact_mod_cast i.isLt
    unfold ReinasEnergia.medio
    exact ⟨by positivity,by rw [div_le_one hx]; linarith⟩
  have e : ReinasEnergia.peso P i j = ReinasEnergia.peso Q i j := by
    have h1 := m i
    have h2 := m j
    unfold ReinasEnergia.peso
    rw [u1 h1,u2 h2,u3 ⟨by linarith [h1.1,h2.2],by linarith [h1.2,h2.1]⟩,
      u4 ⟨by linarith [h1.1,h2.1],by linarith [h1.2,h2.2]⟩]
  rw [e]
  exact h n hn hp i j

/-- La parte principal de cada una de las doce parejas ve la paridad y su aporte por χ₃. -/
theorem reduccionPrincipalDoce : ReduccionPrincipalDoce := by
  intro hP hM hS P hf hN i
  obtain ⟨L,hL,hR⟩ := hM
  have hT := dv_raiz hf hN
  obtain ⟨j1,j2⟩ := dv_JVale (hS P hf hN) i
  have r1 := dv_region (τ := dv_t i) hP (dv_llena i) (Or.inl rfl) hf hT hL hR
  have r2 := dv_region (τ := dv_t i) hP (dv_llena i).vuelta (Or.inr rfl) hf hT hL hR
  rw [j1] at r1
  rw [j2] at r2
  refine ((r1.mas r2).escala (-1/2)).desde (N := 0) fun n _ => ?_
  rw [dv_principal L]
  ring

end
end ReinasTercero
#print axioms ReinasTercero.reduccionPrincipalDoce
