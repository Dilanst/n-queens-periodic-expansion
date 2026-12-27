import ReinasTercero.Regular

/-! # Leer las columnas en una hoja fija da también la lectura en `nodoL`, con la paridad fija. -/
namespace ReinasTercero
open Finset ReinasCoste ReinasMalla ReinasTaylor ReinasGanancia ReinasOperador ReinasL2
noncomputable section
open scoped Classical

theorem hojaPar {F : Fam} {e v : ℤ} (h : Oblicua F → (2:ℤ) ∣ v+e) : hojaL F v = hojaL F e := by
  cases F with
  | R => rfl
  | C => rfl
  | D =>
    have := h (Or.inl rfl)
    simp only [hojaL]; congr 1; exact propext ⟨fun a => by omega,fun a => by omega⟩
  | A =>
    have := h (Or.inr rfl)
    simp only [hojaL]; congr 1; exact propext ⟨fun a => by omega,fun a => by omega⟩

/-- La forma anterior de la ley, con la paridad fija y la hoja de cada etiqueta. -/
theorem columnasNodo (h : LeyPerfilRegular) {P : Perfil} (hp : Fisico P) {S : ℕ} (hS : 3 ≤ S) (F : Fam) (e : ℤ) :
    ∃ mallas, (∀ W ∈ mallas, W.c ≠ 0) ∧ Regular (redLineaPar F e mallas) fun n (x : Unit → ℤ) =>
      ((operador hp)^(S+1)) (columnas P (nodoL n (F,x ()))) := by
  obtain ⟨L,hL,hr⟩ := (h hp).2 S hS F e
  refine ⟨L,hL,?_⟩
  have uno (y : Unit → ℤ) : lleva (fun _ _ : Unit => (1:ℤ)) y = y := by
    funext v; simp [lleva]
  have tr (W : Cara Unit) : W.trae (fun _ _ : Unit => (1:ℤ)) = W := by
    cases W; simp [Cara.trae]
  have a := hr.trae (R' := redLineaPar F e L) (fun _ _ => 1)
    (fun n y hy => by rw [uno]; exact ⟨hy.1,by simp [redLinea]⟩) (fun s _ => by simp [Red.licito,redLinea])
    (fun W hW => by rw [tr]; exact hW) (fun W hW => by rw [tr]; exact hW)
  have b : Regular ⟨rangoCaras F (),if Oblicua F then [(fun _ => 1,e)] else [],[],[]⟩ fun n (x : Unit → ℤ) =>
      ((operador hp)^(S+1)) (columnas P (nodoL n (F,x ()))) -
      ((operador hp)^(S+1)) (columnas P (hojaL F e,(nodoL n (F,x ())).2)) := by
    refine regularError (C := 0) (N := 0) le_rfl fun n _ hn x hx => ?_
    have : hojaL F (x ()) = hojaL F e := hojaPar fun ho => by
      have := hx.2 (fun _ => 1,e) (by simp [ho])
      simpa using this
    simp [nodoL,this]
  have c := Regular.mas a b
  simpa [redLineaPar,uno] using c

end
end ReinasTercero
#print axioms ReinasTercero.columnasNodo
