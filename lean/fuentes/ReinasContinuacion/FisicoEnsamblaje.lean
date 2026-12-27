import ReinasContinuacion.FisicoMeta
import ReinasFila.Suma

/-!
# Leyes inmediatas y ensamblajes

Pruebas de A2, A3, A4, A5f, B1, B8, H3f, B34 y H2f de `FisicoMeta`.

* Sin hipótesis: `tamanoFisico` (A2), `previsibleFisico` (A3), `centradoFisico` (A4),
  `cuartaFisica` (A5f) y `medidaFisica` (B1).
* Con leyes de otras piezas como hipótesis explícitas:
  * `baseFisicaCond` (B8), con `LeyInicioFisico` (B2, pieza 1);
  * `firmadasFisicasCond` (H3f), con `LeyMallaFisica` (A1, pieza 1);
  * `interiorFisicoCond` (B34), con `LeyFormulaFisica` (B4f, pieza 3);
  * `baseDesdeCamposCond` (H2f), con `LeyInicioFisico` y `LeyFormulaFisica`.
-/

namespace ReinasFila.Fisico
open Finset ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasDiscrepancia ReinasLeyHC2
open scoped Classical
noncomputable section
set_option maxHeartbeats 3000000

/-! ## Leyes inmediatas -/

/-- A2. Los dos números de intervalos son m+1 por definición. -/
theorem tamanoFisico : LeyTamanoFisico := fun _ _ => ⟨le_rfl, fun _ => le_rfl⟩

/-- A3. Las masas son función de las líneas vivas (`deMascara`). -/
theorem previsibleFisico : LeyPrevisibleFisico := by
  intro Λ m J n
  apply deMascara
  intro t _ π σ z h r k
  show masaBethe n (vivas π t z) _ = masaBethe n (vivas σ t z) _
  rw [h]

/-- A4. El peso de grado cero es nulo en las dos ramas de la guarda. -/
theorem centradoFisico : LeyCentradoFisico := by
  intro m n i
  show (margenFis m).w i 0 = 0
  unfold margenFis mezclaDe
  split_ifs <;> simp [pesoMargen]

/-- A5f. Sin vértices no hay factores: fuera del grado cuatro el coeficiente es nulo. -/
theorem cuartaFisica : LeyCuartaFisica := by
  intro m n u k hk
  show (cajaFis m ∅).w u k = 0
  unfold cajaFis mezclaDe
  split_ifs
  · unfold pesoCaja
    have h0 : ∀ y : Fin 4 → ℝ, coefMonomios 4 (factoresVertice ∅) (vacVertice y) k.val = 0 := by
      intro y
      unfold coefMonomios factoresVertice
      split_ifs with h4
      · have hpos : 0 < k.val - 4 := by omega
        rw [empty_product, powersetCard_eq_empty.mpr (by simpa using hpos), sum_empty]
      · rfl
    simp only [h0, MeasureTheory.integral_zero]
  · rfl

/-- B1. Por definición. -/
theorem medidaFisica : LeyMedidaFisica := fun _ _ _ _ => rfl

/-! ## Auxiliares -/

/-- La discrepancia total no es negativa. -/
theorem fe_totalNoNeg {n : ℕ} (D : DatosTC n) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    0 ≤ totalTC D π t z := by
  have hp : 0 ≤ pico (lineas n) (congelada D π t z) := le_max' _ 0 (mem_insert_self _ _)
  have hm : 0 ≤ marginal D π t z := by
    unfold marginal errorPart
    exact sum_nonneg fun _ _ => abs_nonneg _
  have hc : 0 ≤ ∑ T, parcela D π t z T := by
    refine sum_nonneg fun _ _ => ?_
    unfold parcela errorPart
    exact sum_nonneg fun _ _ => abs_nonneg _
  unfold totalTC comun
  linarith

/-- En t = 0 no hay filas reveladas: las líneas vivas son las de la raíz. -/
theorem fe_vivasCero {n : ℕ} (π : OrdenFila n) (z : Posicion n) : vivas π 0 z = raiz n := by
  have h : ∀ σ : OrdenFila n, filasRuta σ 0 = ∅ := fun σ => by simp [filasRuta]
  simp only [raiz, vivas, libres, h, biUnion_empty]

/-- El potencial parado es el de la máscara viva, también en t = 0, donde vale el origen. -/
theorem fe_pot (Λ : Lazos) (m J n : ℕ) (b ρ : ℝ) (π : OrdenFila n) (t : ℕ) (z : Posicion n) :
    pot (para (procesoFisico Λ m J n) b ρ) π (t,z) =
      potencialMascara Λ J n (vivas π t z) (n - t) := by
  show (if t = 0 then potencialMascara Λ J n (raiz n) n
    else potencialMascara Λ J n (vivas π t z) (n - t)) = _
  split_ifs with h
  · subst h
    rw [fe_vivasCero, Nat.sub_zero]
  · rfl

/-- La cota de deriva crece con A, porque la discrepancia no es negativa. -/
theorem fe_cotaMono {A₁ A T ε : ℝ} (k : ℕ) (hA : A₁ ≤ A) (hT : 0 ≤ T) :
    (k:ℝ) * (A₁ * T + ε) ≤ k * (A * T + ε) :=
  mul_le_mul_of_nonneg_left (add_le_add_right (mul_le_mul_of_nonneg_right hA hT) _)
    (Nat.cast_nonneg _)

theorem fe_cajasMono {n : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ A₁ A ε : ℝ} (hA : A₁ ≤ A)
    (h : DerivaCajas D X b ρ A₁ ε) : DerivaCajas D X b ρ A ε := by
  intro T hT s π t ht z hz hs hd
  exact (h T hT s π t ht z hz hs hd).trans (fe_cotaMono _ hA (fe_totalNoNeg D π t z))

theorem fe_lineasMono {n : ℕ} {D : DatosTC n} {X : Proceso n} {b ρ A₁ A ε : ℝ} (hA : A₁ ≤ A)
    (h : DerivaLineas D X b ρ A₁ ε) : DerivaLineas D X b ρ A ε := by
  intro j hj s π t ht z hz hs hd hv
  exact (h j hj s π t ht z hz hs hd hv).trans (fe_cotaMono _ hA (fe_totalNoNeg D π t z))

/-! ## Ensamblajes -/

/-- B8, con B2 como hipótesis. `D := Dfis m n`, `medida` por definición, `inicio` en (1, id) por
B2 y un umbral común en n. -/
theorem baseFisicaCond (h2 : LeyInicioFisico) : LeyBaseFisica := by
  intro Λ J m b ρ lam cara fuera σ η C d₀ E Lc M ι γ α U hb hb1 hρ hη hC hd₀ hE hL hM hι hγ hγ1 hα
    hI hP hLl hS
  obtain ⟨N₁, hI⟩ := hI
  obtain ⟨N₂, hP⟩ := hP
  obtain ⟨N₃, hLl⟩ := hLl
  obtain ⟨N₄, hS⟩ := hS
  obtain ⟨N₅, h2⟩ := h2 m ρ hρ
  refine ⟨hb, hb1, hρ, η, C, d₀, E, Lc, M, ι, γ, α, U, max (max N₁ N₂) (max N₃ (max N₄ N₅)),
    hη, hC, hd₀, hE, hL, hM, hι, hγ, hγ1, hα, fun n hn hn0 => ⟨Dfis m n, ?_⟩⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨⟨h₁, h₂⟩, h₃, h₄, h₅⟩ := hn
  exact { medida := rfl
          inicio := ⟨1, id, h2 n h₅ hn0⟩
          interior := hI n h₁ hn0
          paso := hP n h₂ hn0
          llegada := hLl n h₃ hn0
          salida := hS n h₄ hn0 }

/-- B34, con B4f como hipótesis. B3 da la reconstrucción; la cota de lazos y B4f dan `Formula`,
pues el potencial parado menos la acción es el potencial de la máscara menos `valor`. -/
theorem interiorFisicoCond (hF : LeyFormulaFisica) : LeyInteriorFisico := by
  intro Λ h3 h4
  obtain ⟨M, ι, γ, hM, hι, hγ, hγ1, h3⟩ := h3
  refine ⟨M, ι, γ, hM, hι, hγ, hγ1, fun J b hb hb1 => ?_⟩
  obtain ⟨ρ₃, hρ₃, h3⟩ := h3 b hb hb1
  obtain ⟨U, ρ₄, -, hρ₄, h4⟩ := h4 J b hb hb1
  refine ⟨U, min ρ₃ ρ₄, lt_min hρ₃ hρ₄, fun ρ hρ hρ₀ => ?_⟩
  obtain ⟨m₃, h3⟩ := h3 ρ hρ (hρ₀.trans (min_le_left _ _))
  obtain ⟨m₄, h4⟩ := h4 ρ hρ (hρ₀.trans (min_le_right _ _))
  refine ⟨max m₃ m₄, fun m hm => ?_⟩
  obtain ⟨N₃, h3⟩ := h3 m (le_of_max_le_left hm)
  obtain ⟨N₄, h4⟩ := h4 m (le_of_max_le_right hm)
  refine ⟨max N₃ N₄, fun n hn hn0 π t ht z hz hd =>
    ⟨h3 n (le_of_max_le_left hn) hn0 π t ht z hz hd, ?_⟩⟩
  rw [fe_pot]
  exact hF Λ J n (vivas π t z) (n - t) U (h4 n (le_of_max_le_right hn) hn0 π t ht z hz hd)

/-- H3f, con A1 como hipótesis. A := máximo de las dos constantes y
ε := ρ/(128·exp(2(5/b + 16A + 1))), de modo que 16ε·exp(…) = ρ/8 < ρ/4. -/
theorem firmadasFisicasCond (hA1 : LeyMallaFisica) : LeyFirmadasFisicas := by
  intro hc hl b hb hb1
  obtain ⟨A₁, ρ₁, hA₁, hρ₁, hc⟩ := hc b hb hb1
  obtain ⟨A₂, ρ₂, hA₂, hρ₂, hl⟩ := hl b hb hb1
  refine ⟨min ρ₁ ρ₂, lt_min hρ₁ hρ₂, fun ρ hρ hρ₀ => ?_⟩
  have hK : 0 < Real.exp (2 * (5/b + 16 * max A₁ A₂ + 1)) := Real.exp_pos _
  have he : 0 < ρ / (128 * Real.exp (2 * (5/b + 16 * max A₁ A₂ + 1))) := by positivity
  obtain ⟨m₁, hc⟩ := hc ρ hρ (hρ₀.trans (min_le_left _ _)) _ he
  obtain ⟨m₂, hl⟩ := hl ρ hρ (hρ₀.trans (min_le_right _ _)) _ he
  refine ⟨max m₁ m₂, fun m hm Λ J => ?_⟩
  obtain ⟨N₁, hc⟩ := hc m (le_of_max_le_left hm)
  obtain ⟨N₂, hl⟩ := hl m (le_of_max_le_right hm)
  refine ⟨max A₁ A₂, _, m + 1, max N₁ N₂, le_max_of_le_left hA₁, he.le, ?_, fun n hn hn0 => ?_⟩
  · have h : 16 * (ρ / (128 * Real.exp (2 * (5/b + 16 * max A₁ A₂ + 1)))) *
        Real.exp (2 * (5/b + 16 * max A₁ A₂ + 1)) = ρ / 8 := by
      field_simp
      ring
    rw [h]
    linarith
  · exact ⟨Dfis m n, longitudFis m, rfl, le_rfl, hA1 m n hn0, previsibleFisico Λ m J n,
      centradoFisico m n, cuartaFisica m n,
      fe_cajasMono (le_max_left _ _) (hc n (le_of_max_le_left hn) hn0 Λ J),
      fe_lineasMono (le_max_right _ _) (hl n (le_of_max_le_right hn) hn0 Λ J)⟩

/-- H2f, con B2 y B4f como hipótesis. M de B34 (la de B3); α₀(M) de B6; α := min α₀ ½;
b := α/8; ρ₀ := mínimo de los radios y de αb/2, así b + ρ/b ≤ 5α/8 < α; m₀ máximo; B8. -/
theorem baseDesdeCamposCond (h2 : LeyInicioFisico) (hF : LeyFormulaFisica) :
    LeyBaseDesdeCampos := by
  intro Λ lam cara fuera σ hlam hcara hfuera h3 h4 h5 h6 h7
  obtain ⟨M, ι, γ, hM, hι, hγ, hγ1, hI⟩ := interiorFisicoCond hF Λ h3 h4
  obtain ⟨α₀, hα₀, h6⟩ := h6 M hM
  obtain ⟨α, hα, hαα₀, hα2⟩ : ∃ α : ℝ, 0 < α ∧ α ≤ α₀ ∧ α ≤ 1/2 :=
    ⟨min α₀ (1/2), lt_min hα₀ (by norm_num), min_le_left _ _, min_le_right _ _⟩
  refine ⟨lam, cara, fuera, σ, hlam, hcara, hfuera, fun J hJ => ?_⟩
  have hb : 0 < α / 8 := by positivity
  have hb1 : α / 8 < 1 := by linarith
  refine ⟨α / 8, hb, hb1, ?_⟩
  obtain ⟨U, ρ₃, hρ₃, hI⟩ := hI J (α/8) hb hb1
  obtain ⟨ρ₅, hρ₅, h5⟩ := h5 J hJ (α/8) hb hb1
  obtain ⟨ρ₆, hρ₆, h6⟩ := h6 α hα hαα₀ J hJ (α/8) hb hb1
  obtain ⟨ρ₇, hρ₇, h7⟩ := h7 J (α/8) hb hb1
  have hαb : 0 < α * (α/8) / 2 := by positivity
  refine ⟨min (min ρ₃ ρ₅) (min ρ₆ (min ρ₇ (α * (α/8) / 2))),
    lt_min (lt_min hρ₃ hρ₅) (lt_min hρ₆ (lt_min hρ₇ hαb)), fun ρ hρ hρ₀ => ?_⟩
  simp only [le_min_iff] at hρ₀
  obtain ⟨⟨h₃, h₅⟩, h₆, h₇, hρα⟩ := hρ₀
  have hbα : α/8 + ρ/(α/8) < α := by
    have : ρ / (α/8) ≤ α/2 := by
      rw [div_le_iff₀ hb]
      linarith
    linarith
  obtain ⟨m₃, hI⟩ := hI ρ hρ h₃
  obtain ⟨m₅, h5⟩ := h5 ρ hρ h₅
  obtain ⟨m₆, h6⟩ := h6 ρ hρ h₆ hbα
  obtain ⟨m₇, h7⟩ := h7 ρ hρ h₇
  refine ⟨max (max m₃ m₅) (max m₆ m₇), fun m hm => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hm
  obtain ⟨Lc, η, hLc, hη, hP⟩ := h5 m hm.1.2
  obtain ⟨C, d₀, hC, hd₀, hLl⟩ := h6 m hm.2.1
  obtain ⟨E, hE, hS⟩ := h7 m hm.2.2
  exact baseFisicaCond h2 hb hb1 hρ hη hC hd₀ hE hLc hM hι hγ hγ1 hbα (hI m hm.1.1) hP hLl hS

end
end ReinasFila.Fisico
