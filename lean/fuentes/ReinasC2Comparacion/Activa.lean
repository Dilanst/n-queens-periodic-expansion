import ReinasC2Soportes

/-! Artículo 6, ecuación del potencial. A cada casilla permitida le
corresponde un índice fijo. Sólo cambian las dos incidencias oblicuas
de las casillas no activadas. Las vacantes permanecen. -/
namespace ReinasC2Comparacion.Activa
open Finset Filter ReinasEstabilidad ReinasExistencia ReinasPaso ReinasMascara
open ReinasTrayecto ReinasFila ReinasFila.Fisico ReinasConjunto
open ReinasEmpareja
open ReinasEmpareja.Local (Sitio)
open ReinasInserta (diferenciaActiva invierteActiva)
open ReinasC2Soportes
open scoped Classical
noncomputable section
set_option maxHeartbeats 5500000
set_option maxRecDepth 3600

variable {n s t : ℕ} {L : Finset ℕ}
abbrev Soporte := Finset (Finset ℕ)
abbrev Matriz (n : ℕ) (L : Finset ℕ) := Ind n L → Finset (Fin L.card)

def todos (n : ℕ) (L : Finset ℕ) : Soporte :=
  (atomos n L).filter fun S => S.card = 4

def matriz (n : ℕ) (L : Finset ℕ) (X : Soporte) : Matriz n L :=
  fun a =>
    let S := enumera (atomos n L) a
    if S.card = 4 ∧ S ∉ X then
      (inc n L a).filter fun j => enumera L j < 2*n
    else inc n L a

theorem total (n : ℕ) (L : Finset ℕ) : matriz n L (todos n L) = inc n L := by
  funext a
  have ha : enumera (atomos n L) a ∈ atomos n L :=
    ((atomos n L).equivFin.symm a).property
  exact if_neg (fun h => h.2 (mem_filter.mpr ⟨ha,h.1⟩))

theorem mantiene (n : ℕ) (L : Finset ℕ) (X : Soporte) (a : Ind n L) (j : Fin L.card)
    (h : enumera L j < 2*n ∨ (enumera (atomos n L) a).card ≠ 4 ∨
      enumera (atomos n L) a ∈ X) : j ∈ matriz n L X a ↔ j ∈ inc n L a := by
  unfold matriz
  dsimp only
  split_ifs with he
  · have hp := h.resolve_right (not_or.mpr ⟨not_not.mpr he.1,he.2⟩)
    simp only [mem_filter,hp,and_true]
  · rfl

def condicion (I : Matriz n L) (q : Ind n L → ℝ) : Prop :=
  (∀ a, 0 < q a) ∧ equilibrioEn I univ q univ ∧
    ∃ w : Fin L.card → ℝ, ∀ a, q a = Real.exp (ReinasMascara.lectura I w a)

def toma {ι : Type} (F : (ι → ℝ) → Prop) : ι → ℝ :=
  if h : ∃ q, F q then h.choose else fun _ => 0

def punto (I : Matriz n L) := toma (condicion (n:=n) (L:=L) I)

theorem canonico (n : ℕ) (L : Finset ℕ) :
    punto (n:=n) (L:=L) (inc n L) = puntoEscala n L 0 := by
  have he : condicion (n:=n) (L:=L) (inc n L) = EsPunto n L 0 := by
    funext q
    apply propext
    constructor
    · rintro ⟨hp,hq,w,hw⟩
      exact ⟨hp,hq,fun _ _ => by norm_num, w, fun a => by simpa using hw a⟩
    · rintro ⟨hp,hq,_,w,hw⟩
      exact ⟨hp,hq,w,fun a => by simpa using hw a⟩
  unfold punto
  rw [he]
  rfl

def W (I : Matriz n L) (q : Ind n L → ℝ) : Matrix (Fin L.card) (Fin L.card) ℝ :=
  Matrix.of fun i j => corregida I q (polar n L) i j

theorem puenteW (n : ℕ) (L : Finset ℕ) (q : Ind n L → ℝ) :
    W (n:=n) (L:=L) (inc n L) q = matrizW n L (pesoAtomos n L q) := by
  have e : (fun a => pesoAtomos n L q (enumera (atomos n L) a)) = q :=
    funext (fp_pesoEnumera n L q)
  unfold matrizW
  rw [e]
  rfl

def campo (I : Matriz n L) (q : Ind n L → ℝ) (l l' : ReinasCoste.Fam × ℤ) : ℝ :=
  let K := 1 - (W (n:=n) (L:=L) I q)⁻¹ + matrizPi n L
  ∑ a : Fin L.card, ∑ b : Fin L.card,
    if lineaDe n (enumera L a) = l ∧ lineaDe n (enumera L b) = l' then K a b else 0

def tablero (X : Soporte) (I : Matriz n L) (q : Ind n L → ℝ) : ReinasCoste.Tablero where
  n := n
  lineas := lineasDe n L
  x := fun i j => if cuatro i j ∈ X ∧ cuatro i j ⊆ L then pesoAtomos n L q (cuatro i j) else 0
  d := campo (n:=n) (L:=L) I q
  s := (filasLibres n L : ℝ)

theorem fondo (n : ℕ) (L : Finset ℕ) (q : Ind n L → ℝ) (i j : Fin n) :
    (tablero (n:=n) (L:=L) ∅ (matriz n L ∅) q).x i j = 0 := by
  simp [tablero]

theorem completo (n : ℕ) (L : Finset ℕ) (q : Ind n L → ℝ) :
    tablero (n:=n) (L:=L) (todos n L) (inc n L) q = residualLazos n L (pesoAtomos n L q) := by
  have he : (fun i j : Fin n => if cuatro i j ∈ todos n L ∧ cuatro i j ⊆ L then
      pesoAtomos n L q (cuatro i j) else 0) =
      (fun i j : Fin n => if cuatro i j ⊆ L then pesoAtomos n L q (cuatro i j) else 0) := by
    funext i j
    simp only [todos,mem_filter,cardCuatro i j,ReinasTrayecto.celda,and_true,and_self]
  unfold tablero campo
  rw [he,puenteW]
  rfl

def valor (n s : ℕ) (L : Finset ℕ) (X : Soporte) : ℝ :=
  let I := matriz n L X
  let q := punto (n:=n) (L:=L) I
  elegida I univ univ + baseTorres s -
    Real.log ((W (n:=n) (L:=L) I q).det / 2) / 2 - (3/2)*casillasDos I q +
    ∑ i : Fin 2, (ReinasCoste.B (i.val+1) (tablero (n:=n) (L:=L) X I q) -
      ReinasCoste.B (i.val+1) (torresLazos s))

theorem extremo (n s : ℕ) (L : Finset ℕ) :
    valor n s L (todos n L) = potencialMascara Λlazos 2 n L s := by
  unfold valor
  rw [total]
  dsimp only
  rw [canonico, completo]
  rfl

def predictor (n s : ℕ) (L : Finset ℕ) (R G : Fin s → Fin n) (Y : Finset (Sitio s)) :=
  valor n s L (Y.image fun i => cuatro (R i.1) (G i.2))

theorem fisico {π : OrdenFila n} {z : Posicion n} {R G : Fin (n-t) → Fin n}
    (h : numerados π t z R G) (m : ℕ) (b ρ : ℝ) :
    predictor n (n-t) (vivas π t z) R G (Precios.mascara π t z R G) =
      ReinasTasas.P 2 m b ρ π t z := by
  unfold predictor
  rw [Precios.imagen h,ReinasTasas.P,fe_pot]
  exact extremo n (n-t) _

end
end ReinasC2Comparacion.Activa
