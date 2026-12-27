import ReinasUnica.Separacion

namespace ReinasUnica
namespace Puertos
open Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 1800000

/- V incluye los vértices escalares sin puertos. El mapa v envía cada
puerto a su vértice y χ distingue los enlaces (p. ej. identidad y campo).
Las dos bocas de un retorno son distintas aunque estén en el mismo vértice.
La condición admisible puede leer las líneas en ambos extremos. -/
variable {V P χ : Type} [Fintype V] [DecidableEq V] [Inhabited χ]
  {v : P → V} {admisible : P → P → χ → Prop} {r : V} {S T : Finset V}
  {m n : P → P × χ}

/-- Fuera de S se fija el valor canónico para que el complemento
    de la restricción no introduzca elecciones ni multiplicidades. -/
abbrev Pareo (v : P → V) (admisible : P → P → χ → Prop) (S : Finset V) :=
  {m : P → P × χ //
    (∀ p, v p ∈ S → v (m p).1 ∈ S ∧ (m p).1 ≠ p ∧
      admisible p (m p).1 (m p).2 ∧ m (m p).1 = (p,(m p).2)) ∧
    (∀ p, v p ∉ S → m p = (p,default))}

def Estable (v : P → V) (m : P → P × χ) (S : Finset V) : Prop :=
  ∀ p, v p ∈ S → v (m p).1 ∈ S

/-- Menor conjunto estable por emparejamiento que contiene la raíz. -/
def alcance (v : P → V) (m : P → P × χ) (r : V) : Finset V :=
  univ.filter fun w => ∀ T : Finset V, r ∈ T → Estable v m T → w ∈ T

omit [Inhabited χ] in
theorem raizAlcance (v : P → V) (m : P → P × χ) (r : V) :
    r ∈ alcance v m r :=
  mem_filter.mpr ⟨mem_univ _,fun _ hr _ => hr⟩

omit [Inhabited χ] in
theorem alcanceMinimo (hr : r ∈ S) (hs : Estable v m S) :
    alcance v m r ⊆ S :=
  fun _ hw => (mem_filter.mp hw).2 S hr hs

omit [Inhabited χ] in
theorem alcanceEstable (v : P → V) (m : P → P × χ) (r : V) :
    Estable v m (alcance v m r) := by
  intro p hp
  exact mem_filter.mpr ⟨mem_univ _,fun T hr ht => ht p (alcanceMinimo hr ht hp)⟩

omit [Fintype V] [DecidableEq V] [Inhabited χ] in
theorem transfiereEstable (h : ∀ p, v p ∈ S → m p = n p)
    (ht : T ⊆ S) (he : Estable v m T) : Estable v n T := by
  intro p hp
  rw [← h p (ht hp)]
  exact he p hp

omit [Inhabited χ] in
theorem mismoAlcance (hr : r ∈ S) (hs : Estable v m S)
    (h : ∀ p, v p ∈ S → m p = n p) : alcance v m r = alcance v n r := by
  have hs' := transfiereEstable h (Subset.refl S) hs
  apply Subset.antisymm
  · exact alcanceMinimo (raizAlcance v n r)
      (transfiereEstable (fun p hp => (h p hp).symm) (alcanceMinimo hr hs')
        (alcanceEstable v n r))
  · exact alcanceMinimo (raizAlcance v m r)
      (transfiereEstable h (alcanceMinimo hr hs) (alcanceEstable v m r))

theorem estableComplemento (M : Pareo v admisible univ) (hs : Estable v M.val S) :
    Estable v M.val Sᶜ := by
  intro p hp
  apply mem_compl.mpr
  intro h
  have he := hs (M.val p).1 h
  rw [(M.property.1 p (mem_univ _)).2.2.2] at he
  exact mem_compl.mp hp he

def restringe (M : Pareo v admisible univ) (S : Finset V)
    (hs : Estable v M.val S) : Pareo v admisible S := by
  refine ⟨fun p => if v p ∈ S then M.val p else (p,default),?_,?_⟩
  · intro p hp
    simp only [if_pos hp,if_pos (hs p hp)]
    exact ⟨hs p hp,(M.property.1 p (mem_univ _)).2⟩
  · intro p hp
    exact if_neg hp

abbrev Pieza (v : P → V) (admisible : P → P → χ → Prop) (r : V) (S : Finset V) :=
  {A : Pareo v admisible S // alcance v A.val r = S}

abbrev Partes (v : P → V) (admisible : P → P → χ → Prop) (r : V) :=
  Σ S : Finset V, Pieza v admisible r S × Pareo v admisible Sᶜ

def junta (d : Partes v admisible r) : Pareo v admisible univ := by
  obtain ⟨S,A,B⟩ := d
  refine ⟨fun p => if v p ∈ S then A.val.val p else B.val p,?_,?_⟩
  · intro p _
    by_cases hp : v p ∈ S
    · have h := A.val.property.1 p hp
      simp only [if_pos hp,if_pos h.1]
      exact ⟨mem_univ _,h.2⟩
    · have h := B.property.1 p (mem_compl.mpr hp)
      simp only [if_neg hp,if_neg (mem_compl.mp h.1)]
      exact ⟨mem_univ _,h.2⟩
  · intro p hp
    exact (hp (mem_univ _)).elim

theorem dentro (A : Pieza v admisible r S) (B : Pareo v admisible Sᶜ)
    (p : P) (hp : v p ∈ S) : (junta ⟨S,A,B⟩).val p = A.val.val p :=
  if_pos hp

theorem fuera (A : Pieza v admisible r S) (B : Pareo v admisible Sᶜ)
    (p : P) (hp : v p ∉ S) : (junta ⟨S,A,B⟩).val p = B.val p :=
  if_neg hp

theorem recuperaConjunto (d : Partes v admisible r) :
    alcance v (junta d).val r = d.1 := by
  obtain ⟨S,A,B⟩ := d
  have hr : r ∈ S := A.property ▸ raizAlcance v A.val.val r
  have hs : Estable v A.val.val S := fun p hp => (A.val.property.1 p hp).1
  exact (mismoAlcance hr hs (fun p hp => (dentro A B p hp).symm)).symm.trans A.property

theorem juntaInyectiva : Function.Injective (junta (v:=v) (admisible:=admisible) (r:=r)) := by
  rintro ⟨S,A,B⟩ ⟨T,C,D⟩ h
  have hst : S = T := (recuperaConjunto ⟨S,A,B⟩).symm.trans
    ((congrArg (fun m => alcance v m.val r) h).trans (recuperaConjunto ⟨T,C,D⟩))
  subst T
  have h₁ : A = C := by
    apply Subtype.ext
    apply Subtype.ext
    funext p
    by_cases hp : v p ∈ S
    · rw [← dentro A B p hp,h,dentro C D p hp]
    · rw [A.val.property.2 p hp,C.val.property.2 p hp]
  have h₂ : B = D := by
    apply Subtype.ext
    funext p
    by_cases hp : v p ∈ S
    · have hc : v p ∉ Sᶜ := fun t => mem_compl.mp t hp
      rw [B.property.2 p hc,D.property.2 p hc]
    · rw [← fuera A B p hp,h,fuera C D p hp]
  rw [h₁,h₂]

theorem juntaSobreyectiva : Function.Surjective (junta (v:=v) (admisible:=admisible) (r:=r)) := by
  intro M
  let S := alcance v M.val r
  have hs := alcanceEstable v M.val r
  let A := restringe M S hs
  have ha : alcance v A.val r = S :=
    (mismoAlcance (raizAlcance v M.val r) hs
      (n:=A.val) (fun _ hp => (if_pos hp).symm)).symm
  let B := restringe M Sᶜ (estableComplemento M hs)
  refine ⟨⟨S,⟨A,ha⟩,B⟩,?_⟩
  apply Subtype.ext
  funext p
  by_cases hp : v p ∈ S
  · exact (dentro ⟨A,ha⟩ B p hp).trans (if_pos hp)
  · exact (fuera ⟨A,ha⟩ B p hp).trans (if_pos (mem_compl.mpr hp))

/-- Bijección efectiva en los puertos con colores, previa al recuento. -/
def recompone (v : P → V) (admisible : P → P → χ → Prop) (r : V) :
    Partes v admisible r ≃ Pareo v admisible univ :=
  Equiv.ofBijective junta ⟨juntaInyectiva,juntaSobreyectiva⟩

variable {a : ℕ}

/-- Un vértice puede consumir varios nombres de Taylor. Las etiquetas
    físicas (líneas, sitios) pueden repetirse libremente. -/
def nombres (f : Fin a → V) (S : Finset V) := univ.filter fun i => f i ∈ S

def porNombres (v : P → V) (admisible : P → P → χ → Prop) (r : V) (f : Fin a → V) :
    (Σ t : Finset (Fin a), {d : Partes v admisible r // nombres f d.1 = t}) ≃
      Pareo v admisible univ :=
  (Equiv.sigmaFiberEquiv (fun d : Partes v admisible r => nombres f d.1)).trans
    (recompone v admisible r)

variable {M : Type} [CommMonoid M]

/-- Cada factor puede leer el vértice y los compañeros y colores de
    todos sus puertos. Una arista se cobra en uno solo de sus extremos. -/
def pesoLocal (v : P → V) (φ : ∀ i : V, ({p // v p = i} → P × χ) → M)
    (S : Finset V) (m : P → P × χ) : M :=
  ∏ i ∈ S, φ i (fun p => m p.val)

theorem pesoJunta (φ : ∀ i : V, ({p // v p = i} → P × χ) → M)
    (S : Finset V) (A : Pieza v admisible r S) (B : Pareo v admisible Sᶜ) :
    pesoLocal v φ univ (junta ⟨S,A,B⟩).val =
      pesoLocal v φ S A.val.val * pesoLocal v φ Sᶜ B.val := by
  unfold pesoLocal
  rw [← prod_mul_prod_compl S]
  congr 1
  · refine prod_congr rfl fun i hi => congrArg (φ i) ?_
    funext p
    exact dentro A B p.val (p.property.symm ▸ hi)
  · refine prod_congr rfl fun i hi => congrArg (φ i) ?_
    funext p
    exact fuera A B p.val (p.property.symm ▸ mem_compl.mp hi)

end
end Puertos
end ReinasUnica
