import ReinasC2Restos.Terminal

/-! Artículo 6, A4. La escala se fija antes de escoger la matriz. Se
reduce una sola vez la proporción de filas activas y se usa el mismo
potencial en cada enlace de la trayectoria. -/
namespace ReinasC2Restos.Terminal
open ReinasC2Fisica.Cara
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2600000


open ReinasRamas.Llegada (Ramas Corta)
variable {n s : ℕ} {lam : ℝ}

def campos (a : Escala lam) (J p : ℕ) (R G : Fin s → Fin n)
    (A : Finset (Fin s × Fin s)) (Y : Finset (Fin s)) (P : Finset ℕ → ℝ) : Prop :=
  let U := ReinasC2Fisica.Cara.atomos R G A Y
  let w : Finset ℕ → ℝ := fun _ => 1
  ∀ D T, Alcance U w (lineas R G) (Y.image R) D T →
    (T = ∅ → Datos a J n (s-Y.card) U D (P D)) ∧
    (T ≠ ∅ → ∃ i ∈ Y, R i ∈ T ∧ ∃ W F,
      CampoLocal n J p a.c (base a) (comun a J) U D (R i).val W F ∧
      ∀ j, (i,j) ∈ A → cuatro (R i) (G j) ⊆ D →
        pesoMascara D W F (cuatro (R i) (G j)) 1 =
          ((Real.exp (P (D \ cuatro (R i) (G j)) - P D) : ℝ) : ℂ))

end
end ReinasC2Restos.Terminal

namespace ReinasC2Restos.Trayectoria
open ReinasC2Fisica
open ReinasC2Cierre.Mascaras
open Finset Metric ReinasFisica ReinasNexos ReinasEmpareja
open ReinasEstabilidad (OrdenFila Posicion)
open ReinasTrayecto (numerados Corto tramoD vivas atomos celda cuatroIgual)
open ReinasEnergia (idD idA)
open ReinasMascara (cuatro cardCuatro)
open ReinasC2Filas
open scoped Classical
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 2400

open ReinasInserta ReinasExtraccion
/-- Potencial del artículo 6, evaluado sólo en los ceros del margen físico. -/
def Construccion {n : ℕ} {lam : ℝ} (C σ α : ℝ) (a : ReinasFibras.Hoja.Escala lam)
    (J p : ℕ) (η : ℝ) (π : OrdenFila n) (t : ℕ) (q : Posicion n) (V : ℝ) : Prop :=
  ∃ W : ℝ, 0 ≤ W ∧ 4 + 24*W ≤ caja (ReinasFibras.Hoja.comun a J) ∧
    ∀ (R G : Fin (n-t) → Fin n), numerados π t q R G →
      ∀ (M : Fin (n-t) → Fin (n-t) → ℝ) (u v : Fin (n-t) → ℝ),
      Escala.Equilibrio (Precios.mascara π t q R G) C σ M u v →
      let c := ReinasEmpareja.Llegada.origen u v M
      let F := fisico R G (Precios.mascara π t q R G) M
      let r := 32*K C σ*(α*C)
      ∃ Q : (Fin (n-t) → ℂ) × Estado n (n-t) → ℂ,
      (∀ y ∈ ball (0:Fin (n-t) → ℂ) 8, ∀ x, ‖x‖ < r → F (y,x) = 0 →
        AnalyticAt ℂ Q (y,x)) ∧
      (∀ (Y : Finset (Fin (n-t))) (b : ℂ), ‖b‖ = 4 → ∀ x, ‖x‖ < r →
        F (rayo Y b,x) = 0 → ‖Q (rayo Y b,x)‖ ≤ W*((n-t:ℕ):ℝ)^2) ∧
      (∀ x, ‖x‖ < r → F (bandera univ,x) = 0 → V = c + (Q (bandera univ,x)).re) ∧
      (∀ Y : Finset (Fin (n-t)), (Y.card:ℝ) ≤ η*((n-t:ℕ):ℝ) →
        ∀ x, ‖x‖ < r → F (bandera Y,x) = 0 →
        ∃ T : Finset ℕ → ℝ, T (Cara.lineas R G) = c + (Q (bandera Y,x)).re ∧
          Terminal.campos a J p R G (Precios.mascara π t q R G) Y T)

end
end ReinasC2Restos.Trayectoria

namespace ReinasC2Restos
open ReinasC2Fisica
open ReinasC2Radios.Cubo
open ReinasUnion
open ReinasSaldo ReinasContraccion ReinasFisica
open ReinasNexos
open ReinasEmpareja ReinasNexos.Mezcla
open ReinasEmpareja.Llegada
open Finset Filter Metric ReinasInserta ReinasRecorte ReinasExtraccion
open ReinasCorrespondencia ReinasComponentes.Llegada ReinasComponentes ReinasUnica
open ReinasMetas.Hojas ReinasFirmada.Fases ReinasTasas
open ReinasOperador (gradoAux)
open ReinasDiscos.Ancla (Clase)
open ReinasFila ReinasFila.Fisico ReinasTrayecto ReinasMascara ReinasTramo
open ReinasConjunto ReinasDiscrepancia ReinasEstabilidad ReinasExistencia
open ReinasFibras.Hoja ReinasRamas.Capas
open ReinasRamas.Llegada (Activacion Ramas)
open scoped Classical
noncomputable section
set_option maxHeartbeats 5600000

def Llegada : Prop :=

  ∀ C σ : ℝ, 1 ≤ C → σ < 1 → ∃ α₀ : ℝ, 0 < α₀ ∧
    ∀ α, 0 < α → α ≤ α₀ →
    ∀ b : ℝ, 0 < b → b < 1 → ∃ (p : ℕ) (lam η R : ℝ),
      0 < lam ∧ 0 < η ∧ η ≤ 1 ∧ 1 < R ∧ R < 2 ∧ R^2 ≤ 4/3 ∧
      ∀ J : ℕ, 2 ≤ J → ∃ r : ℝ, 0 < r ∧ ∀ ρ, 0 < ρ → ρ ≤ r →
      b + ρ/b < α → ∃ m₀ : ℕ, ∀ m ≥ m₀, ∃ (a : ReinasFibras.Hoja.Escala lam) (d : ℕ),
      a.C = 2*C ∧ a.ρ = 1-(1-max σ 0)/2 ∧ 2*a.c ≤ b ∧
      ReinasDiscos.Ancla.techo a.C a.E a.ρ + 1 + a.W ≤ tope a J ∧
      2 ≤ a.R^d ∧ ∀ᶠ n : ℕ in atTop,
      0 < n → ∀ (π : OrdenFila n) z, ParcialLegal π (parada b n) z →
        (procesoFisico Λlazos m J n).desvio π (parada b n) z < ρ → Corto π (parada b n) z α →
        Trayectoria.Construccion C σ α a J p η π (parada b n) z (P J m b ρ π (parada b n) z)


theorem alAncla (h : ReinasC2Restos.Llegada) : ReinasC2Fisica.Llegada := by
  intro C σ hC hσ
  have hσ' : max σ 0 < 1 := max_lt hσ zero_lt_one
  obtain ⟨c,δ,hr⟩ := ReinasFisica.Newton.radios hC (sub_pos.mpr hσ')
  obtain ⟨α₀,h₀,hα₀⟩ := h C σ hC hσ
  refine ⟨α₀,h₀,?_⟩
  intro α hα ht b hb hbb
  obtain ⟨p,lam,η,R,hl,hη,he,hr₀,hr',hs,hj⟩ := hα₀ α hα ht b hb hbb
  refine ⟨p,lam,min η (c/2),R,hl,lt_min hη (half_pos hr.c0),
    (min_le_left _ _).trans he,hr₀,hr',hs,?_⟩
  intro J hJ
  obtain ⟨r,hrr,hρ⟩ := hj J hJ
  refine ⟨r,hrr,?_⟩
  intro ρ hp hpr ha
  obtain ⟨m₀,hm⟩ := hρ ρ hp hpr ha
  refine ⟨m₀,?_⟩
  intro m hmn
  obtain ⟨a,d,hac,har,hab,hK,had,hf⟩ := hm m hmn
  have hca : 0 ≤ a.C := by linarith
  refine ⟨a,d,hca,had,?_⟩
  filter_upwards [hf,Terminal.deCatalogo a J hK hca had] with n hn hterm
  intro hpos π z hz hd hc
  obtain ⟨W,hW,hbW,hq⟩ := hn hpos π z hz hd hc
  refine ⟨W,hW,hbW,?_⟩
  intro R' G hRG M u v hM
  obtain ⟨F,hA,hB,hV,hY⟩ := hq R' G hRG M u v hM
  refine ⟨F,hA,hB,hV,?_⟩
  intro Y hy x hx hF
  obtain ⟨T,hT,hD⟩ := hY Y (hy.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity))) x hx hF
  refine ⟨T,hT,?_⟩
  intro D S htS
  refine ⟨?_,(hD D S htS).2⟩
  intro hS
  subst S
  have hsize : (0:ℝ) < ((n-parada b n : ℕ):ℝ) := by exact_mod_cast hM.1.tam
  have hbN : b*(n:ℝ) ≤ ((n-parada b n : ℕ):ℝ) := by
    have hc' : ⌈b*(n:ℝ)⌉₊ ≤ n := Nat.ceil_le.mpr
      (by simpa using (mul_le_mul_of_nonneg_right hbb.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)))
    unfold parada
    rw [Nat.sub_sub_self hc']
    exact Nat.le_ceil _
  have hy' := hy.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hsize.le)
  have hsmall : (Y.card:ℝ) < c*((n-parada b n:ℕ):ℝ) := by
    linarith [mul_pos hr.c0 hsize]
  have hhalf : (Y.card:ℝ) ≤ ((n-parada b n:ℕ):ℝ)/2 := by
    linarith [mul_le_mul_of_nonneg_right hr.c1 hsize.le]
  have hle : a.c*n ≤ (((n-parada b n)-Y.card:ℕ):ℝ) := by
    have hc' : Y.card ≤ n-parada b n := by
      exact_mod_cast (show (Y.card:ℝ) ≤ ((n-parada b n:ℕ):ℝ) by linarith)
    rw [Nat.cast_sub hc']
    linarith [mul_le_mul_of_nonneg_right hab (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have hm' : ReinasNexos.Escala.Equilibrio
      (ReinasEmpareja.Precios.mascara π (parada b n) z R' G) C (max σ 0) M u v :=
    ⟨⟨hM.1.tam,hM.1.uno,hM.1.entrada,hM.1.operador.trans (le_max_left _ _)⟩,hM.2⟩
  exact hterm hRG.1 hRG.2.1 hm' hσ' hr hsmall hac har hle htS ( (hD D ∅ htS).1 rfl )

end
end ReinasC2Restos
