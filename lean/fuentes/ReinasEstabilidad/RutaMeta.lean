import ReinasEstabilidad.Base
import ReinasGanancia.Orden

namespace ReinasEstabilidad
open ReinasExistencia ReinasGanancia Finset
noncomputable section
open scoped Classical
variable {n : ℕ}

abbrev Posicion (n : ℕ) := Fin n → Fin n
abbrev OrdenFila (n : ℕ) := Equiv.Perm (Fin n)

def filasRuta (σ : OrdenFila n) (t : ℕ) :=
  univ.filter fun i => (σ.symm i).val < t

/-- Fuera de las filas visitadas la identidad es solo un relleno canónico. -/
def restringe (σ : OrdenFila n) (t : ℕ) (z : Posicion n) : Posicion n :=
  fun i => if i ∈ filasRuta σ t then z i else i

def leeRuta (σ : OrdenFila n) (t : ℕ) (x : OrdenFila n) := restringe σ t x

def ParcialLegal (σ : OrdenFila n) (t : ℕ) (z : Posicion n) : Prop :=
  restringe σ t z = z ∧
    ∀ i ∈ filasRuta σ t, ∀ j ∈ filasRuta σ t, i ≠ j →
      z i ≠ z j ∧ distancia i.val j.val ≠ distancia (z i).val (z j).val

def nivel (σ : OrdenFila n) (A : ℕ → Posicion n → Prop) (t : ℕ) :=
  univ.filter fun z => ParcialLegal σ t z ∧ A t z

/-- El filtro opcional puede conservar ramas sin terminaciones. -/
structure Admite (σ : OrdenFila n) (T : ℕ) (A : ℕ → Posicion n → Prop) : Prop where
  inicio : A 0 id
  cubre : ∀ t ≤ T, ∀ x, Legal x → A t (leeRuta σ t x)
  padre : ∀ t < T, ∀ z, ParcialLegal σ (t+1) z → A (t+1) z → A t (restringe σ t z)

def potencialRuta (p : ℝ) (P : ℕ → Posicion n → ℝ) (t : ℕ) (z : Posicion n) :=
  if t = 0 then p else P t z

structure Viable (σ : OrdenFila n) (T : ℕ) (A : ℕ → Posicion n → Prop)
    (p : ℝ) (P : ℕ → Posicion n → ℝ) : Prop where
  cubre : ∀ t ≤ T, ∀ x, Legal x → leeRuta σ t x ∈ nivel σ A t
  sube : ∀ t < T, ∀ z ∈ nivel σ A (t+1), restringe σ t z ∈ nivel σ A t
  origen : (∑ z ∈ nivel σ A 0, Real.exp (potencialRuta p P 0 z - p)) = 1

def rutaFilas {σ : OrdenFila n} {T : ℕ} {A : ℕ → Posicion n → Prop}
    {p : ℝ} {P : ℕ → Posicion n → ℝ} (h : Viable σ T A p P)
    (H : Posicion n → Prop) : Recorrido n where
  ι := Posicion n
  T := T
  s := nivel σ A
  padre := restringe σ
  π := leeRuta σ T
  p := p
  P := potencialRuta p P
  H := H
  cubre := h.cubre T le_rfl
  sube := h.sube
  origen := h.origen

def LeyRuta : Prop :=
  ∀ {n : ℕ} (σ : OrdenFila n) (T : ℕ), T ≤ n →
    Admite σ T (fun _ _ => True) ∧
    ∀ (A : ℕ → Posicion n → Prop), Admite σ T A →
    ∀ (p : ℝ) (P : ℕ → Posicion n → ℝ), ∃ h : Viable σ T A p P,
      (∀ t ≤ T, Q n = ∑ z ∈ nivel σ A t, terminan (filasRuta σ t) z) ∧
      (∀ t < T, ∀ z ∈ nivel σ A t, terminan (filasRuta σ t) z =
        ∑ v ∈ (nivel σ A (t+1)).filter (fun v => restringe σ t v = z),
          terminan (filasRuta σ (t+1)) v) ∧
      ∀ (H : Posicion n → Prop) (δ : ℝ),
        (∀ z ∈ nivel σ A T, H z →
          0 < terminan (filasRuta σ T) z ∧
          |Real.log (terminan (filasRuta σ T) z) - potencialRuta p P T z| ≤ δ) →
        PrefijosBuenos (rutaFilas h H) δ

def pesoOrden (n : ℕ) := (Fintype.card (OrdenFila n) : ℝ)⁻¹

def LeyUniforme : Prop :=
  ∀ {n : ℕ} (R : OrdenFila n → Recorrido n) (p : ℝ), (∀ σ, (R σ).p = p) →
    ∃ D : Ordenes n, D.p = p ∧
      OrdenMedia D = (∑ σ, excepcion (R σ)) / Fintype.card (OrdenFila n) ∧
      Q n = ∑ σ, pesoOrden n * (∑ i ∈ (R σ).s (R σ).T, masa (R σ).π i)

end
end ReinasEstabilidad
