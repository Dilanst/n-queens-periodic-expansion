import ReinasLeyHC2.InicialFibraMeta
namespace ReinasLeyHC2
open ReinasDiscrepancia ReinasTrayecto ReinasPaso ReinasMascara ReinasEstabilidad
  ReinasExistencia ReinasEnergia Finset
noncomputable section
open scoped Classical
set_option maxHeartbeats 2200000
variable {n p : ℕ}
open ArticuloA.Historias ArticuloA.Trayectoria.E2

theorem indiceInicialHC2 : LeyIndiceInicial := by
  intro n e
  have hc := e.2.isLt
  constructor
  · change n + e.1.val - e.2.val = e.1.val + (n-1-e.2.val) + 1
    omega
  · rfl

theorem lineaEnPieza (a : Bool) (j : ArticuloA.Historias.Indice n) (e : ArticuloA.Cell n) :
    lineaHC2 a j ∈ piezaHC2 e ↔ lines e (verticeOblicuo a) = j.val := by
  have hr := e.1.isLt
  have hc := e.2.isLt
  have hj := j.isLt
  change j.val < 2*n-1 at hj
  cases a <;>
    simp [lineaHC2,piezaHC2,cuatro,idD,idA,verticeOblicuo,lines] <;> omega

/-- Una pieza se reconoce por su fila y su columna, sin dar peso a unarios.
Se preservan incluso los ceros introducidos al recortar la fibra. -/
theorem fibraInicialHC2 : LeyFibraHC2 := by
  intro n hn a j π t z w
  let V := vivas π t z
  let f := fun e : Fibra n a j => piezaHC2 e.val
  let B := univ.filter fun e : Fibra n a j => f e ⊆ V
  have he : tramoD π t z (lineaHC2 a j) = B.image f := by
    ext S
    rw [tramoD,mem_filter,mem_image]
    constructor
    · rintro ⟨hS,hc,hj⟩
      obtain ⟨hv,hs⟩ := memAtomo.mp hS
      rcases hs with ⟨i,k,rfl⟩ | ⟨l,_,_,rfl⟩
      · let e : Fibra n a j := ⟨(i,k),(lineaEnPieza a j (i,k)).mp hj⟩
        exact ⟨e,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
      · simp at hc
    · rintro ⟨e,he,rfl⟩
      exact ⟨(ReinasTrayecto.celda e.val.1 e.val.2).mpr (mem_filter.mp he).2,
        cardCuatro e.val.1 e.val.2,(lineaEnPieza a j e.val).mpr e.property⟩
  have hi : Set.InjOn f ↑B := by
    intro e _ b _ h
    obtain ⟨h₁,h₂⟩ := cuatroIgual h
    exact Subtype.ext (Prod.ext h₁ h₂)
  rw [he,sum_image hi]
  unfold B
  rw [sum_filter]
  exact suma_fibra_fisica hn a j (fun e => if piezaHC2 e ⊆ V then w (piezaHC2 e) else 0)
end
end ReinasLeyHC2
