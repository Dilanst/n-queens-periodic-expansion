import ReinasLlegadaSeis.PotencialComunA
import ReinasLlegadaSeis.ControlLlegada

/-!
# Potencial común · Parte B. Lectura de la máscara por líneas

Los átomos del catálogo extendido se numeran con el tipo del margen (torre, reina y vacante) y las líneas, con
filas, columnas y oblicuas. En esos nombres el margen de `ReinasC2Cierre.Mascaras` es la suma de masas por
línea, y su derivada es el operador de Gram corregido. De ahí salen el determinante no nulo y las filas
de la inversa.
-/

namespace ReinasLlegadaSeis
open Finset Metric ReinasInserta ReinasExtraccion ReinasCorrespondencia
open ReinasC2Cierre ReinasFisica
open ReinasMascara (cuatro cardCuatro)
open ReinasTrayecto (memAtomo atomos filasOriginales colOriginal cuatroIgual)
open ReinasEnergia (idD idA)
open ReinasC2Fisica
open ReinasRefina (ejesF ejesC)
open ReinasDoble.Equilibrio (lee signo gauge jacobiano gramAxial filasC accion sumaL anulaMargen longitud
  masaSigno signoUno entrada)
open scoped Classical
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 2600

variable {n s : ℕ} {R G : Fin s → Fin n} {A : Finset (Fin s × Fin s)} {M : Fin s → Fin s → ℝ}

/-- Átomo de cada tipo: torre, reina o vacante. -/
def pcAtomo (R G : Fin s → Fin n) : Mascaras.Tipo n s → Finset ℕ
  | .inl (.inl e) => {(R e.1).val,n+(G e.2).val}
  | .inl (.inr e) => cuatro (R e.1) (G e.2)
  | .inr k => {Mascaras.nombre k}

/-- Líneas de la cara: filas, columnas y oblicuas. -/
abbrev PcLinea (n s : ℕ) := (Fin s ⊕ Fin s) ⊕ Mascaras.Ob n

def pcNombre (R G : Fin s → Fin n) : PcLinea n s → ℕ
  | .inl (.inl i) => (R i).val
  | .inl (.inr j) => n+(G j).val
  | .inr k => Mascaras.nombre k

def pcCoord (x : Mascaras.Estado n s) : PcLinea n s → ℂ
  | .inl (.inl i) => x.1.1 i
  | .inl (.inr j) => x.1.2 j
  | .inr k => x.2 k

def pcEstado (R G : Fin s → Fin n) (v : ℕ → ℂ) : Mascaras.Estado n s :=
  ((fun i => v (R i),fun j => v (n+(G j).val)),fun k => v (Mascaras.nombre k))

theorem pcCoordEstado (v : ℕ → ℂ) (l : PcLinea n s) : pcCoord (pcEstado R G v) l = v (pcNombre R G l) := by
  rcases l with (i|j)|k <;> rfl

theorem pcOblicua (k : Mascaras.Ob n) : 2*n ≤ Mascaras.nombre k ∧ Mascaras.nombre k < 6*n := by
  cases k <;> simp only [Mascaras.nombre] <;> omega

theorem pcNombreInj (hR : Function.Injective R) (hG : Function.Injective G) :
    Function.Injective (pcNombre R G) := by
  rintro ((i|i)|k) ((j|j)|l) h <;> simp only [pcNombre] at h
  · rw [hR (Fin.ext h)]
  · have := (R i).isLt; omega
  · have := (R i).isLt; have := (pcOblicua l).1; omega
  · have := (R j).isLt; omega
  · rw [hG (Fin.ext (Nat.add_left_cancel h))]
  · have := (pcOblicua l).1; have := (G i).isLt; omega
  · have := (R j).isLt; have := (pcOblicua k).1; omega
  · have := (pcOblicua k).1; have := (G j).isLt; omega
  · congr 1
    rcases k with k|k <;> rcases l with l|l <;> simp only [Mascaras.nombre] at h
    · exact congrArg _ (Fin.ext (by omega))
    · omega
    · omega
    · exact congrArg _ (Fin.ext (by omega))

theorem pcLineas : Cara.lineas R G = univ.image (pcNombre R G) := by
  ext k
  rw [Cara.ejes,mem_image]
  constructor
  · rintro (⟨i,rfl⟩|⟨j,rfl⟩|h)
    · exact ⟨.inl (.inl i),mem_univ _,rfl⟩
    · exact ⟨.inl (.inr j),mem_univ _,rfl⟩
    · have h' := mem_Ico.mp h
      by_cases hk : k < 4*n
      · exact ⟨.inr (.inl ⟨k-2*n,by omega⟩),mem_univ _,by simp only [pcNombre,Mascaras.nombre]; omega⟩
      · exact ⟨.inr (.inr ⟨k-4*n,by omega⟩),mem_univ _,by simp only [pcNombre,Mascaras.nombre]; omega⟩
  · rintro ⟨(i|j)|k,_,rfl⟩
    · exact .inl ⟨i,rfl⟩
    · exact .inr (.inl ⟨j,rfl⟩)
    · exact .inr (.inr (mem_Ico.mpr (pcOblicua k)))

theorem pcEnLinea (l : PcLinea n s) : pcNombre R G l ∈ Cara.lineas R G := by
  rw [pcLineas]
  exact mem_image_of_mem _ (mem_univ l)

theorem pcSumaLineas {β : Type} [AddCommMonoid β] (hR : Function.Injective R) (hG : Function.Injective G)
    (f : ℕ → β) : ∑ i ∈ Cara.lineas R G, f i = ∑ l, f (pcNombre R G l) := by
  rw [pcLineas,sum_image fun a _ b _ h => pcNombreInj hR hG h]

theorem pcCuentaLineas (hR : Function.Injective R) (hG : Function.Injective G) :
    (Cara.lineas R G).card = 2*s + 4*n := by
  rw [pcLineas,card_image_of_injective _ (pcNombreInj hR hG),card_univ]
  simp only [Fintype.card_sum,Fintype.card_fin]
  ring

theorem pcAtomoInj (hR : Function.Injective R) (hG : Function.Injective G) :
    Function.Injective (pcAtomo R G) := by
  have h2 (e : Fin s × Fin s) : ({(R e.1).val,n+(G e.2).val} : Finset ℕ).card ≤ 2 := card_le_two
  have hne (e : Fin s × Fin s) (k : Mascaras.Ob n) :
      ({(R e.1).val,n+(G e.2).val} : Finset ℕ) ≠ {Mascaras.nombre k} := by
    intro h
    have h' : (R e.1).val ∈ ({Mascaras.nombre k} : Finset ℕ) := by rw [← h]; simp
    have := (R e.1).isLt
    have := (pcOblicua k).1
    rw [mem_singleton] at h'
    omega
  rintro ((e|e)|k) ((f|f)|l) h <;> simp only [pcAtomo] at h
  · have h1 : (R e.1).val ∈ ({(R f.1).val,n+(G f.2).val} : Finset ℕ) := by rw [← h]; simp
    have h2 : n+(G e.2).val ∈ ({(R f.1).val,n+(G f.2).val} : Finset ℕ) := by rw [← h]; simp
    simp only [mem_insert,mem_singleton] at h1 h2
    have := (R e.1).isLt
    have := (R f.1).isLt
    have h3 : e.1 = f.1 := hR (Fin.ext (by omega))
    have h4 : e.2 = f.2 := hG (Fin.ext (by omega))
    rw [Prod.ext h3 h4]
  · have := h2 e
    rw [h,cardCuatro] at this
    omega
  · exact (hne e l h).elim
  · have := h2 f
    rw [← h,cardCuatro] at this
    omega
  · obtain ⟨h3,h4⟩ := cuatroIgual h
    rw [Prod.ext (hR h3) (hG h4)]
  · have := cardCuatro (R e.1) (G e.2)
    rw [h,card_singleton] at this
    omega
  · exact (hne f k h.symm).elim
  · have := cardCuatro (R f.1) (G f.2)
    rw [← h,card_singleton] at this
    omega
  · have h' : pcNombre R G (.inr k) = pcNombre R G (.inr l) := singleton_injective h
    have := pcNombreInj hR hG h'
    rw [Sum.inr.inj this]

theorem pcFibras : fibrasFila (catalogoCara R G) (Cara.lineas R G) = univ.image (pcAtomo R G) := by
  have hfil (i : Fin n) (h : i.val ∈ Cara.lineas R G) : ∃ a, R a = i := by
    rcases (Cara.ejes _).mp h with ⟨a,h⟩|⟨j,h⟩|h
    · exact ⟨a,Fin.ext h⟩
    · have := i.isLt; omega
    · have := (mem_Ico.mp h).1; have := i.isLt; omega
  have hcol (i : Fin n) (h : n+i.val ∈ Cara.lineas R G) : ∃ a, G a = i := by
    rcases (Cara.ejes _).mp h with ⟨a,h⟩|⟨j,h⟩|h
    · have := (R a).isLt; omega
    · exact ⟨j,Fin.ext (Nat.add_left_cancel h)⟩
    · have := (mem_Ico.mp h).1; have := i.isLt; omega
  ext a
  rw [fibrasFila,mem_filter,catalogoCara,enCatalogo,memAtomo,mem_image]
  constructor
  · rintro ⟨⟨h,⟨i,j,rfl⟩|⟨k,hk,hk',rfl⟩⟩|⟨u,hu,v,hv,rfl⟩,hL⟩
    · obtain ⟨u,rfl⟩ := hfil i (h ((filasOriginales i j i).mpr rfl))
      obtain ⟨v,rfl⟩ := hcol j (h ((colOriginal (R u) j j).mpr rfl))
      exact ⟨.inl (.inr (u,v)),mem_univ _,rfl⟩
    · have hk2 := h (mem_singleton_self k)
      rw [pcLineas,mem_image] at hk2
      obtain ⟨(i|j)|l,_,hl⟩ := hk2
      · simp only [pcNombre] at hl
        have := (R i).isLt
        omega
      · simp only [pcNombre] at hl
        have := (G j).isLt
        omega
      · exact ⟨.inr l,mem_univ _,congrArg (fun x : ℕ => ({x} : Finset ℕ)) hl⟩
    · obtain ⟨hu1,hu2⟩ := enFilas.mp hu
      obtain ⟨hv1,hv2,hv3⟩ := enColumnas.mp hv
      obtain ⟨a,ha⟩ := hfil ⟨u,hu2⟩ hu1
      have hv' : n+(⟨v-n,by omega⟩ : Fin n).val = v := by change n+(v-n) = v; omega
      obtain ⟨b,hb⟩ := hcol ⟨v-n,by omega⟩ (by rw [hv']; exact hv1)
      refine ⟨.inl (.inl (a,b)),mem_univ _,?_⟩
      simp only [pcAtomo,ha,hb]
      rw [hv']
  · rintro ⟨(e|e)|k,_,rfl⟩
    · have h1 := pcEnLinea (R:=R) (G:=G) (.inl (.inl e.1))
      have h2 := pcEnLinea (R:=R) (G:=G) (.inl (.inr e.2))
      refine ⟨.inr ⟨_,enFilas.mpr ⟨h1,(R e.1).isLt⟩,_,enColumnas.mpr ⟨h2,?_,?_⟩,rfl⟩,?_⟩
      · simp only [pcNombre]; omega
      · simp only [pcNombre]; have := (G e.2).isLt; omega
      · exact insert_subset h1 (singleton_subset_iff.mpr h2)
    · have h : cuatro (R e.1) (G e.2) ⊆ Cara.lineas R G := by
        have := Cara.situada (R:=R) (G:=G) (Y:=univ) e.1 e.2
        rwa [Cara.celda,if_pos (mem_univ _)] at this
      exact ⟨.inl ⟨h,.inl ⟨_,_,rfl⟩⟩,h⟩
    · have h := pcEnLinea (R:=R) (G:=G) (.inr k)
      exact ⟨.inl ⟨singleton_subset_iff.mpr h,.inr ⟨_,(pcOblicua k).1,(pcOblicua k).2,rfl⟩⟩,
        singleton_subset_iff.mpr h⟩

theorem pcSuma {β : Type} [AddCommMonoid β] (hR : Function.Injective R) (hG : Function.Injective G)
    (f : Finset ℕ → β) : ∑ a ∈ fibrasFila (catalogoCara R G) (Cara.lineas R G), f a =
      ∑ t, f (pcAtomo R G t) := by
  rw [pcFibras,sum_image fun a _ b _ h => pcAtomoInj hR hG h]

theorem pcSumaRama {β : Type} [AddCommMonoid β] (hR : Function.Injective R) (hG : Function.Injective G)
    (f : Finset ℕ → β) (i : ℕ) : ∑ a ∈ ramaFila (catalogoCara R G) (Cara.lineas R G) i, f a =
      ∑ t, if i ∈ pcAtomo R G t then f (pcAtomo R G t) else 0 := by
  rw [ramaFila,sum_filter,pcSuma hR hG]

theorem pcSumaCuatro {β : Type} [AddCommMonoid β] (f : ℕ → β) (i j : Fin n) : ∑ k ∈ cuatro i j, f k =
    f i.val + f (n+j.val) + (f (2*n+(idD i j).val) + f (4*n+(idA i j).val)) := by
  have h1 := i.isLt
  have h2 := j.isLt
  have h3 := (idD i j).isLt
  rw [cuatro,sum_insert,sum_insert,sum_insert,sum_singleton,add_assoc]
  all_goals simp only [mem_insert,mem_singleton]; omega

/-- Suma de una función de línea en un átomo. -/
theorem pcLee {β : Type} [AddCommMonoid β] (f : ℕ → β) (t : Mascaras.Tipo n s) : ∑ i ∈ pcAtomo R G t, f i =
    match t with
      | .inl (.inl e) => f (R e.1) + f (n+(G e.2).val)
      | .inl (.inr e) => f (R e.1) + f (n+(G e.2).val) +
          (f (2*n+(idD (R e.1) (G e.2)).val) + f (4*n+(idA (R e.1) (G e.2)).val))
      | .inr k => f (Mascaras.nombre k) := by
  rcases t with (e|e)|k
  · have := (R e.1).isLt
    exact sum_pair (by omega)
  · exact pcSumaCuatro f _ _
  · exact sum_singleton _ _

theorem pcLeeEstado (v : ℕ → ℂ) (t : Mascaras.Tipo n s) :
    lee v (pcAtomo R G t) = Mascaras.lineas R G t (pcEstado R G v) := by
  change ∑ i ∈ pcAtomo R G t, v i = _
  rw [pcLee]
  rcases t with (e|e)|k <;> rfl

end
end ReinasLlegadaSeis
