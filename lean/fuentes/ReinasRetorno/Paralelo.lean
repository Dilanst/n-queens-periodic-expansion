import ReinasRetorno.Axial

/-! Los dos campos vestidos y el puente de torres. Se usa la suma de
paralelas ya normalizada. El cuadrado es bilineal incluso en una rama compleja. -/
namespace ReinasRetorno.Paralelo
open Finset ReinasExtraccion ReinasMetas.Exterior ReinasDiscos ReinasRamas
open ReinasCoste (Fam Tablero sumasFinitas)
open ReinasInserta ReinasRecorte ReinasCorrespondencia ReinasRefina
open ReinasFibras.Insercion ReinasNexos
open scoped Classical
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 2400

/-- Un emparejamiento fijo atestigua la presencia de cada par de familias
antes de sumar las líneas. También sirve si una familia está vacía. -/
theorem familias (T : Tablero) : Resta.familias T = univ := by
  refine eq_univ_of_forall ?_
  rintro ⟨F,G⟩
  let σ := Equiv.refl (Fin 3)
  have he : Paralelas.triple F G σ ∈ Resta.sinSitio T :=
    mem_filter.mpr ⟨((sumasFinitas 1 T).1.choose_spec.1 _).mpr
      ⟨Paralelas.valido F G σ,Paralelas.conexo F G σ,rfl,Paralelas.coste F G σ⟩,rfl⟩
  exact mem_image.mpr ⟨_,he,rfl⟩

def bloque (A B : Finset Linea) (H : Linea → Linea → ℂ) :=
  ∑ i ∈ A, ∑ j ∈ B, H i j ^ 2

variable {S A E : Finset Linea} {s : ℕ}

theorem fila (s : ℕ) (ha : A ⊆ S) (he : E ⊆ S) (hd : Disjoint A E)
    (H : Linea → Linea → ℂ) (c : ℂ) :
    (∑ i ∈ A, ∑ j ∈ S, (filaT A E s j : ℂ) * c * H i j ^ 2) =
      ((3/(4*(s:ℝ)):ℝ):ℂ) * (c * bloque A A H) +
      ((-(1/(4*(s:ℝ))):ℝ):ℂ) * (c * bloque A E H) := by
  simp only [bloque,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [mul_assoc,filaT,apply_ite Complex.ofReal,Complex.ofReal_zero]
  simpa only [mul_sum] using ReinasEmpareja.Cuadrado.separa ha he hd
    (fun j => c * H i j ^ 2) ((3/(4*(s:ℝ)):ℝ):ℂ) ((-(1/(4*(s:ℝ))):ℝ):ℂ)

theorem ejes (ha : A ⊆ S) (he : E ⊆ S) (hd : Disjoint A E) (hs : 0 < s)
    (H : Linea → Linea → ℂ) (hH : ∀ i j, H i j = H j i) (c : ℂ) :
    (s:ℂ) * (∑ i ∈ S, ∑ j ∈ S, (dTorres A E s i j : ℂ) * c * H i j ^ 2) =
      c * ((3/4:ℂ) * (bloque A A H + bloque E E H) - (1/2:ℂ) * bloque A E H) := by
  have hu : A ∪ E ⊆ S := union_subset ha he
  have h₁ (i) (hi : i ∈ A) : dTorres A E s i = filaT A E s := by
    funext j
    simp [dTorres,hi]
  have h₂ (i) (hi : i ∈ E) : dTorres A E s i = filaT E A s := by
    funext j
    simp [dTorres,hi,disjoint_left.mp hd.symm hi]
  have hz (i) (hi : i ∉ A ∪ E) (j) : dTorres A E s i j = 0 := by
    simp only [mem_union,not_or] at hi
    simp [dTorres,hi.1,hi.2]
  have hsym : bloque E A H = bloque A E H := by
    unfold bloque
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [hH j i]
  rw [← sum_subset hu (fun i _ h => by simp [hz i h]),sum_union hd]
  have hf (P : Finset Linea) (f : Linea → ℝ) (h : ∀ i ∈ P, dTorres A E s i = f) :
      (∑ i ∈ P, ∑ j ∈ S, (dTorres A E s i j : ℂ) * c * H i j ^ 2) =
        ∑ i ∈ P, ∑ j ∈ S, (f j : ℂ) * c * H i j ^ 2 :=
    sum_congr rfl fun i hi => by rw [h i hi]
  rw [hf A _ h₁,hf E _ h₂,fila s ha he hd H c,fila s he ha hd.symm H c,hsym]
  have hn : (s:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  push_cast
  field_simp
  ring

variable {n J p : ℕ} {L R C D : Finset ℕ} {b B K r : ℝ}
    {w : Finset ℕ → ℂ → ℂ}

def campo (Y : DatosRama n s J p b B K r D L R C w) :=
  ReinasEmpareja.Cuadrado.H n (catalogo n D) L (viva L Y.x)

def peso (Y : DatosRama n s J p b B K r D L R C w) :=
  let A := soporte n R
  let E := soporte n C
  let H := campo Y
  ((2*r:ℝ):ℂ)^2 * ((3/4:ℂ) * (bloque A A H + bloque E E H) - (1/2:ℂ) * bloque A E H)

theorem lineas (Y : DatosRama n s J p b B K r D L R C w) :
    Resta.lineas Y = ∑ i ∈ soporte n L, ∑ j ∈ soporte n L,
      (dTorres (soporte n R) (soporte n C) s i j : ℂ) * ((2*r:ℝ):ℂ)^2 * campo Y i j ^ 2 := by
  dsimp only [Resta.lineas]
  rw [familias,Fintype.sum_prod_type]
  exact ReinasRetorno.Axial.sumaDos n s L (fun i j =>
    (dTorres (soporte n R) (soporte n C) s i j : ℂ) * ((2*r:ℝ):ℂ)^2 * campo Y i j ^ 2)

theorem fisica (Y : DatosRama n s J p b B K r D L R C w) :
    (s:ℂ) * Resta.lineas Y = peso Y := by
  rw [lineas]
  exact ejes (restringe n Y.H.filas) (restringe n Y.H.cols) (separadas n Y.H.separa)
    Y.hs (campo Y) (ReinasEmpareja.Cuadrado.simetria n (catalogo n D) L (viva L Y.x))
    (((2*r:ℝ):ℂ)^2)

/-- Un átomo tiene como máximo un eje de cada familia. En la diagonal
la columna del Gram ya se construyó con entrada cero. -/
theorem misma (Y : DatosRama n s J p b B K r D L R C w) (P : Finset ℕ)
    (hp : ∀ a ∈ fibrasFila (catalogo n D) L, (a ∩ P).card ≤ 1) :
    bloque (soporte n P) (soporte n P) (campo Y) = 0 := by
  refine sum_eq_zero fun i hi => sum_eq_zero fun j hj => ?_
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
  obtain ⟨l,hl,rfl⟩ := mem_image.mp hj
  have hg (a) (ha : a ∈ fibrasFila (catalogo n D) L) :
      columnasGram (columna n) (viva L Y.x) (nombre n k) (nombre n l) a =
        (fun _ : ℂ => (0:ℂ)) := by
    funext t
    by_cases e : l = k
    · subst l
      simp [columnasGram]
    by_cases h : k ∈ a
    · have hn : l ∉ a := fun h' => e (ReinasEmpareja.Axial.unica (hp a ha)
        (mem_inter.mpr ⟨h,hk⟩) (mem_inter.mpr ⟨h',hl⟩))
      simp [columnasGram,ReinasMetas.Exterior.leeColumna,hn]
    · simp [columnasGram,ReinasMetas.Exterior.leeColumna,h]
  have hzero : campo Y (nombre n k) (nombre n l) = 0 := by
    unfold campo ReinasEmpareja.Cuadrado.H
    refine sum_eq_zero fun a ha => ?_
    rw [hg a ha]
    exact (hasDerivAt_const _ _).deriv
  rw [hzero]
  norm_num

def cruce (Y : DatosRama n s J p b B K r D L R C w) :=
  -(((2*r:ℝ):ℂ)^2) / 2 * bloque (soporte n R) (soporte n C) (campo Y)

theorem reducida (Y : DatosRama n s J p b B K r D L R C w) :
    (s:ℂ) * Resta.lineas Y = cruce Y := by
  have hr := misma Y R (fun a ha => (Y.H.ejes a ha).2)
  have hc := misma Y C (fun a ha => (Y.H.ejes a ha).1 ▸ (Y.H.ejes a ha).2)
  rw [fisica]
  dsimp only [peso,cruce]
  rw [hr,hc]
  ring

end
end ReinasRetorno.Paralelo
