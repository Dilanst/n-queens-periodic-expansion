import ReinasTercero.Diagramas3J

/-! # Los diagramas como armazones, 11: los extremos de los enlaces -/
namespace ReinasTercero
open Finset ReinasCoste ReinasCoste.Diagrama ReinasMalla
noncomputable section
open scoped Classical
set_option linter.unusedSectionVars false

/-! ## 1. Todo es lineal en las cuatro coordenadas -/

theorem di_casillaLineal (φ : Forma) (k : ℕ) (u v : ℤ) (w w' : Fin 4 → ℤ) :
    φ.casilla k (fun i => u * w i + v * w' i) = (u * (φ.casilla k w).1 + v * (φ.casilla k w').1,
      u * (φ.casilla k w).2 + v * (φ.casilla k w').2) := by
  rcases φ with _ | _ | F | (_ | _) <;> rcases k with _ | _ | _ | _ | k <;> simp only [Forma.casilla] <;>
    refine Prod.ext ?_ ?_ <;> dsimp only <;> ring

theorem di_ejeLineal (φ : Forma) (k : ℕ) (F : Fam) (u v : ℤ) (w w' : Fin 4 → ℤ) :
    di_eje φ k F (fun i => u * w i + v * w' i) = u * di_eje φ k F w + v * di_eje φ k F w' := by
  unfold di_eje
  split_ifs
  · rfl
  · rw [di_casillaLineal]
    cases F <;> simp only [idx] <;> ring

theorem di_okLineal {φ : Forma} {w w' : Fin 4 → ℤ} (h : di_ok φ w) (h' : di_ok φ w') (u v : ℤ) :
    di_ok φ fun i => u * w i + v * w' i := by
  have key {a b : ℤ} (ha : a % 2 = 0) (hb : b % 2 = 0) : (u*a + v*b) % 2 = 0 :=
    Int.emod_eq_zero_of_dvd (dvd_add (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero ha) u)
      (Dvd.dvd.mul_left (Int.dvd_of_emod_eq_zero hb) v))
  refine ⟨fun k hk => ?_,fun hu => key (h.2 hu) (h'.2 hu)⟩
  rw [di_casillaLineal]
  have := key (h.1 k hk) (h'.1 k hk)
  dsimp only
  rw [← this]
  congr 1
  ring

variable {D : Diagrama} {φ : Forma} {ρ : Fin D.q → ℕ} {T : ∀ n, Fin n → Fin n → ℝ} {ma : List (Cara Bool)}

/-! ## 2. Los extremos se alcanzan -/

theorem di_alcanzaDe (h : di_DeForma D φ ρ) (hv : D.Valido) (h2 : φ.raices ≤ 2) {cand : List (Fin 4 → ℤ)}
    (hll : ∀ k < 2, ∀ l < 2, ∀ X Y, (φ = .una → k = 1 → l = 1 → X = Y) → di_llega φ cand k l X Y) :
    di_Alcanza (di_armazon (di_carta φ ρ) T ma) := by
  intro p
  obtain ⟨a,ha,b,hb,e,-⟩ := di_extremos (K := di_carta φ ρ) hv p
  change (di_enlace (di_carta φ ρ) p.1).1 = (di_enlace (di_carta φ ρ) p.1).2 ∨ ∀ u v, ∃ s, _ ∧ _ ∧
    co_val (di_enlace (di_carta φ ρ) p.1).1.c s = 2*u ∧ co_val (di_enlace (di_carta φ ρ) p.1).2.c s = 2*v
  rw [e]
  obtain ⟨k,hk,e1,u1,-⟩ := di_puertoRaiz h hv h2 ha
  obtain ⟨l,hl,e2,u2,-⟩ := di_puertoRaiz h hv h2 hb
  have hc : φ = .una → k = 1 → l = 1 →
      (di_raya (di_carta φ ρ) a).fam = (di_raya (di_carta φ ρ) b).fam := fun hu h1 h2 => by
    obtain ⟨m,hm⟩ := u1 hu h1
    obtain ⟨m',hm'⟩ := u2 hu h2
    rw [hm,hm',(h.una hu).elim m m']
  rcases hll k hk l hl _ _ hc with ⟨hf,hi⟩ | ⟨⟨w,-,w1,w2,w3⟩,w',-,w1',w2',w3'⟩
  · left
    have hcc : (di_raya (di_carta φ ρ) a).c = (di_raya (di_carta φ ρ) b).c :=
      funext fun v => by rw [e1.2,e2.2,hi]
    change (⟨_,_⟩ : Raya _) = ⟨_,_⟩
    exact Raya.mk.injEq _ _ _ _ ▸ ⟨hf,hcc⟩
  · right
    intro u v
    have ho := di_okLineal w3 w3' u v
    refine ⟨di_ext φ ρ fun i => u * w i + v * w' i,di_licito _,fun q => ?_,?_,?_⟩
    · obtain ⟨p1,k1,p2,k2,e',-⟩ := di_extremos (K := di_carta φ ρ) hv q
      change (di_enlace (di_carta φ ρ) q.1).1.par _ ∧ (di_enlace (di_carta φ ρ) q.1).2.par _
      rw [e']
      exact ⟨di_okPar h hv ho k1,di_okPar h hv ho k2⟩
    · rw [e1.1,di_ejeLineal,w1,w1']; ring
    · rw [e2.1,di_ejeLineal,w2,w2']; ring

/-- Los extremos de los enlaces de un diagrama de coste uno con sitios se alcanzan. -/
theorem di_alcanza (h : di_DeForma D φ ρ) (hv : D.Valido) (hk : (∃ t, φ = .cuatro t) → D.k = 0) :
    di_Alcanza (di_armazon (di_carta φ ρ) T ma) := by
  cases φ with
  | una =>
    refine di_alcanzaDe h hv (by decide) (cand := di_pasosUna) fun k hk l hl X Y hc => ?_
    interval_cases k <;> interval_cases l
    · exact di_llegaUna.1 X Y
    · exact (di_llegaUna.2 X Y).1
    · exact (di_llegaUna.2 Y X).2.1
    · rw [hc rfl rfl rfl]; exact (di_llegaUna.2 X Y).2.2
  | dos => exact di_alcanzaDe h hv (by decide) fun k hk l hl X Y _ => di_llegaDos k hk l hl X Y
  | linea F =>
    exact di_alcanzaDe h hv (by simp [Forma.raices]) fun k hk l hl X Y _ => di_llegaLinea F k hk l hl X Y
  | cuatro t =>
    have hn : di_campos D = ∅ := card_eq_zero.mp ((di_camposCuantos D).trans (hk ⟨t,rfl⟩))
    exact fun p => absurd p.2 (eq_empty_iff_forall_not_mem.mp hn p.1)

end
end ReinasTercero
